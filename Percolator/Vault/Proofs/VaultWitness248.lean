import Percolator.Vault.Proofs.VaultCpi
import Percolator.Vault.Proofs.VaultExitFwd
import Percolator.Vault.Abi.Vault
import Percolator.Verify.PromiseVaultPayFwd
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd

/-!
# Percolator.Vault.Proofs.VaultWitness248

Concrete outer-existential (`∃`) real-CPI witnesses for Half 2a (`PercolatorVault` Ops 2, 3, 9)
and complete closure of GitHub Issue `#248`:
- `WithdrawVaultFullBurnPayPosNV`: full-burn (`burn = shares`, `pay = 500_000 > 0`) on REAL
  `PercolatorVault.dispatch` + REAL `Core.dispatch` + REAL `token2022CpiHandler` + real PDAs,
- `WithdrawVaultFullBurnPayZeroNV`: full-burn (`burn = shares`, `pay = 0`, ZERO CPI),
- `WithdrawVaultPartialPayZeroNV`: partial-burn (`0 < burn < shares`, `pay = 0`, ZERO CPI),
- `MaturedQueuedExitFlatNV`: `delay > 0` Op 5 -> slot advance -> matured `Or.inr` Op 3 (`pay > 0`),
- `DelayedExitOpenLegWithRefreshNV`: 4-step `#248(a)/(b)` crown jewel composing REAL Op 5 @ slot 32
  on an open-leg vault -> slot 42 + oracle -> REAL Core `Op 10 RefreshLeg` -> REAL Op 3 matured
  `Or.inr` with live expo `-8` pinned Pyth V2 feed (`pay = 105_000`),
- Plus all 6 paired NV witnesses for Ops 2, 3, 9.
-/
namespace Percolator.Vault.Proofs.Witness248

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.HandlerContract.StrictInput
open Percolator Percolator.PercolatorVault Percolator.Core Percolator.Vault.Audit
open Percolator.Vault.CrossAudit Percolator.Vault.Abi
open Percolator.Vault.Proofs.Cpi
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseCoreDebitFwd
open Percolator.Verify.PromiseInsBufWithdrawFwd (Registered)
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseCoreCranksFwd
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.PromiseCoreKernelFootprints
open scoped LeanSVM.Verify.Query

/-! ### 1. Bridge Lemmas (`WithdrawSettled` / `WithdrawFull*` -> Audit Effects) -/

theorem readVault_eq_vaultOf_totalShares (c : Chain) (k : Pubkey) :
    (readVault (c.acctOrEmpty k).data).totalShares = (vaultOf c k).totalShares := rfl

theorem readReceipt_eq_recOf_shares (c : Chain) (k : Pubkey) :
    (readReceipt (c.acctOrEmpty k).data).shares = (recOf c k).shares := rfl

theorem readSplAmount_eq_splAmount (c : Chain) (k : Pubkey) :
    readSplAmount (c.acctOrEmpty k).data = (c.acctOrEmpty k).splAmount := rfl

private theorem localContract_apply_lamports (k1 k2 k : Pubkey)
    {α β : Type} (ev : Except UInt64 (α × β × Contract.Words × Contract.Words))
    (db : HandlerContract.AccountDb) :
    ((Query.CpiUpdate2.localContract k1 k2 ev).apply db k).lamports = (db k).lamports := by
  cases ev with
  | error e => rfl
  | ok p =>
    rcases p with ⟨v, b, fs1, fs2⟩
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    have hW (k0 : Pubkey) (fs : Contract.Words) (d : HandlerContract.AccountDb) :
        ((Contract.words k0 fs).apply d k).lamports = (d k).lamports := by
      induction fs generalizing d with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [Contract.words, Contract.apply]
        rw [ih]
        split
        · rfl
        · rfl
    rw [hW, hW]

private theorem localContract_apply_other (k1 k2 k : Pubkey)
    {α β : Type} (ev : Except UInt64 (α × β × Contract.Words × Contract.Words))
    (db : HandlerContract.AccountDb) (h1 : k ≠ k1) (h2 : k ≠ k2) :
    (Query.CpiUpdate2.localContract k1 k2 ev).apply db k = db k := by
  cases ev with
  | error e => rfl
  | ok p =>
    rcases p with ⟨v, b, fs1, fs2⟩
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    have hW (k0 : Pubkey) (hNe : k ≠ k0) (fs : Contract.Words) (d : HandlerContract.AccountDb) :
        (Contract.words k0 fs).apply d k = d k := by
      induction fs generalizing d with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [Contract.words, Contract.apply]
        rw [ih]
        exact ite_eq_right hNe
    rw [hW k2 h2, hW k1 h1]

theorem withdrawPayEffects_of_settled
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {runtime : VerifyCpiHandler} {linked : List (List UInt8)} {pay : UInt64}
    {vault receipt owner destTok dex pfl dexVault : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault)
    (hK1 : (wm[1]'(by omega)).key = receipt)
    (hK3 : (wm[3]'(by omega)).key = destTok)
    (hK4 : (wm[4]'(by omega)).key = dex)
    (hK5 : (wm[5]'(by omega)).key = pfl)
    (hK8 : (wm[8]'(by omega)).key = dexVault)
    (hNeVR : vault ≠ receipt)
    (hNeRD : receipt ≠ destTok) (hNeRDex : receipt ≠ dex)
    (hNeRP : receipt ≠ pfl) (hNeRDV : receipt ≠ dexVault)
    (hNeOV : owner ≠ vault) (hNeOR : owner ≠ receipt)
    (hNeOD : owner ≠ destTok) (hNeODex : owner ≠ dex)
    (hNeOP : owner ≠ pfl) (hNeODV : owner ≠ dexVault)
    (hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hWrR : metaIsWritable wm receipt = true)
    (hFunded : LedgerFunds c)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (hBurnNe : ixReq ix ≠ 0)
    (hPartial : ixReq ix ≠ (readReceipt (c.acctOrEmpty receipt).data).shares)
    (hSet : WithdrawSettled c wm sg ix pid hLenM runtime linked pay) :
    vaultFullOk c pid wm sg ix runtime linked = true ∧
    WithdrawPayEffects c (runVaultFull c pid wm sg ix runtime linked)
      vault receipt owner destTok dex pfl dexVault (ixReq ix) pay false := by
  have hEvEx := ExitFwd.withdrawLocal_eval_of_settled hK1 hK3 hK4 hK5 hK8
    hNeRD hNeRDex hNeRP hNeRDV hRecLive hWrR hBurnNe hSet
  obtain ⟨hSucc, hAccts, hTotSh, hTotPend, hRecSh, hRecPend, _, _, hDexCap, _, hDexBal, _, hPflCap, _,
    hDvAmt, _, hDstAmt, _, _, _, _⟩ := hSet
  have hOther (k : Pubkey) (hV : k ≠ vault) (hR : k ≠ receipt) (hD : k ≠ destTok)
      (hDex : k ≠ dex) (hP : k ≠ pfl) (hDV : k ≠ dexVault) :
      (runVaultFull c pid wm sg ix runtime linked).accts k = c.accts k := by
    have hCk : (runVaultFull c pid wm sg ix runtime linked).accts k =
        (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c k :=
      congrFun hAccts k
    rw [hCk]
    unfold Contract.commit
    by_cases hW : metaIsWritable wm k = true
    · simp only [hW, ↓reduceIte]
      have hAppEq : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty k =
          c.acctOrEmpty k := by
        dsimp only [vaultWithdrawFull, coreCollatContract, Contract.splTransfer, Contract.words,
          Contract.apply]
        rw [hK3, hK4, hK5, hK8]
        simp only [hDex, hP, hDV, hD, ↓reduceIte]
        exact localContract_apply_other _ _ k _ _
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hV)
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hR)
      rw [hAppEq]
      cases hLk : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      | some a =>
        have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
        have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
        unfold Chain.acctOrEmpty
        rw [hLk]
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
    · simp only [hW, Bool.false_eq_true, ↓reduceIte]
  have hAppR : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply
        c.acctOrEmpty receipt := by
    dsimp only [vaultWithdrawFull, coreCollatContract, Contract.splTransfer, Contract.words,
      Contract.apply]
    rw [hK3, hK4, hK5, hK8]
    simp only [hNeRDex, hNeRP, hNeRDV, hNeRD, ↓reduceIte]
  have hPostR : (runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply
        c.acctOrEmpty receipt := by
    have hCommit : (runVaultFull c pid wm sg ix runtime linked).accts receipt =
        (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c receipt :=
      congrFun hAccts receipt
    have hAppLam : ((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt).lamports =
        (c.acctOrEmpty receipt).lamports := hAppR ▸ localContract_apply_lamports ..
    unfold Chain.acctOrEmpty
    rw [hCommit]
    unfold Contract.commit
    have hF : (((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt).lamports == 0) =
        false := Bool.eq_false_iff.mpr fun h => hRecLive (hAppLam ▸ beq_iff_eq.mp h)
    simp only [hWrR, ↓reduceIte, hF, Bool.false_eq_true]
    exact hAppR
  have hRLam : ((runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt).lamports =
      (c.acctOrEmpty receipt).lamports := hPostR ▸ localContract_apply_lamports ..
  obtain ⟨_, _, hRReq, hRUnl, hRCap⟩ := ExitFwd.withdrawLocal_queue_effects_of_eval hK0 hK1 hNeVR hVSz hRSz hEvEx
  refine ⟨hSucc, ?_⟩
  unfold WithdrawPayEffects
  dsimp only
  rw [hK0] at hTotSh hTotPend
  rw [hK1] at hTotPend hRecSh hRecPend
  rw [hK4] at hDexCap hDexBal
  rw [hK5] at hPflCap
  rw [hK8] at hDvAmt
  rw [hK3] at hDstAmt
  exact ⟨hTotSh, hTotPend,
    ⟨hRecSh, hRecPend,
     by
       change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
       rw [hPostR]
       exact hRReq,
     by
       change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
       rw [hPostR]
       exact hRUnl,
     by
       change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
       rw [hPostR]
       exact hRCap hPartial,
     hRLam, hOther owner hNeOV hNeOR hNeOD hNeODex hNeOP hNeODV⟩,
    hDexCap, hDexBal, hPflCap, hDvAmt, hDstAmt,
    fun k hV hR _ hD hDex hP hDV => hOther k hV hR hD hDex hP hDV⟩

private theorem withdrawPayEffects_of_fullSettled
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {runtime : VerifyCpiHandler} {linked : List (List UInt8)} {pay : UInt64}
    {vault receipt owner destTok dex pfl dexVault : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault)
    (hK1 : (wm[1]'(by omega)).key = receipt)
    (hK2 : (wm[2]'(by omega)).key = owner)
    (hK3 : (wm[3]'(by omega)).key = destTok)
    (hK4 : (wm[4]'(by omega)).key = dex)
    (hK5 : (wm[5]'(by omega)).key = pfl)
    (hK8 : (wm[8]'(by omega)).key = dexVault)
    (hFunded : LedgerFunds c)
    (hSet : WithdrawFullSettled c wm sg ix pid hLenM runtime linked pay) :
    vaultFullOk c pid wm sg ix runtime linked = true ∧
    WithdrawPayEffects c (runVaultFull c pid wm sg ix runtime linked)
      vault receipt owner destTok dex pfl dexVault (ixReq ix) pay true := by
  obtain ⟨hSucc, hAccts, hTotSh, hTotPend, hRecNone, _, _, hOwnLam, _, hDexCap, _, hDexBal, _, hPflCap, _,
    hDvAmt, _, hDstAmt, _, _, _, _⟩ := hSet
  refine ⟨hSucc, ?_⟩
  unfold WithdrawPayEffects
  dsimp only
  rw [hK0] at hTotSh hTotPend
  rw [hK1] at hTotPend hRecNone hOwnLam
  rw [hK2] at hOwnLam
  rw [hK4] at hDexCap hDexBal
  rw [hK5] at hPflCap
  rw [hK8] at hDvAmt
  rw [hK3] at hDstAmt
  refine ⟨hTotSh, hTotPend, ⟨hRecNone, hOwnLam⟩, hDexCap, hDexBal, hPflCap, hDvAmt, hDstAmt,
    fun k hV hR hO hD hDex hP hDV => ?_⟩
  have hCk : (runVaultFull c pid wm sg ix runtime linked).accts k =
      (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c k :=
    congrFun hAccts k
  rw [hCk]
  unfold Contract.commit
  by_cases hW : metaIsWritable wm k = true
  · simp only [hW, ↓reduceIte]
    have hAppEq : (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).apply c.acctOrEmpty k =
        c.acctOrEmpty k := by
      have hCore (db : HandlerContract.AccountDb) :
          (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key
            (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[3]'(by omega)).key
            db pay).apply db k = db k := by
        dsimp only [coreCollatContract, Contract.splTransfer, Contract.words, Contract.apply]
        rw [hK3, hK4, hK5, hK8]
        simp only [hDex, hP, hDV, hD, ↓reduceIte]
      have hClose (db : HandlerContract.AccountDb) :
          (pvCloseReceiptContract (wm[1]'(by omega)).key (wm[2]'(by omega)).key
            (c.acctOrEmpty (wm[1]'(by omega)).key).lamports).apply db k = db k := by
        dsimp only [pvCloseReceiptContract, Contract.apply]
        rw [hK1, hK2]
        simp only [hR, hO, ↓reduceIte]
      let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
      let pre := vaultWithdrawFullZero c wm sg ix pid hLen
      change (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[3]'(by omega)).key
        (pre.apply c.acctOrEmpty) pay).apply (pre.apply c.acctOrEmpty) k = c.acctOrEmpty k
      rw [hCore]
      change (pvCloseReceiptContract (wm[1]'(by omega)).key (wm[2]'(by omega)).key
        (c.acctOrEmpty (wm[1]'(by omega)).key).lamports).apply
        ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) k = c.acctOrEmpty k
      rw [hClose]
      exact localContract_apply_other _ _ k _ _
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hV)
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hR)
    rw [hAppEq]
    cases hLk : c.accts k with
    | none =>
      unfold Chain.acctOrEmpty
      rw [hLk]
      rfl
    | some a =>
      have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
      have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [hLk]
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]

private theorem withdrawZeroEffects_of_fullZero
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hLen : 11 ≤ wm.length}
    {vault receipt owner : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault)
    (hK1 : (wm[1]'(by omega)).key = receipt)
    (hK2 : (wm[2]'(by omega)).key = owner)
    (hFunded : LedgerFunds c)
    (hSet : WithdrawFullZeroSettled c wm sg ix pid hLen) :
    vaultOk c pid wm sg ix = true ∧
    WithdrawZeroEffects c (runVault c pid wm sg ix) vault receipt owner (ixReq ix) true := by
  obtain ⟨hSucc, hAccts, hTotSh, hTotPend, hRecNone, _, _, hOwnLam, _, _, _⟩ := hSet
  refine ⟨hSucc, ?_⟩
  unfold WithdrawZeroEffects
  dsimp only
  rw [hK0] at hTotSh hTotPend
  rw [hK1] at hTotPend hRecNone hOwnLam
  rw [hK2] at hOwnLam
  refine ⟨hTotSh, hTotPend, ⟨hRecNone, hOwnLam⟩, fun k hV hR hO => ?_⟩
  have hCk := congrFun hAccts k
  rw [hCk]
  unfold Contract.commit
  by_cases hW : metaIsWritable wm k = true
  · simp only [hW, ↓reduceIte]
    have hAppEq : (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty k = c.acctOrEmpty k := by
      dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [hK1, hK2]
      simp only [hR, hO, ↓reduceIte]
      exact localContract_apply_other _ _ k _ _
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hV)
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hR)
    rw [hAppEq]
    cases hLk : c.accts k with
    | none =>
      unfold Chain.acctOrEmpty
      rw [hLk]
      rfl
    | some a =>
      have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
      have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [hLk]
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]

private theorem withdrawCompute_fields {a : WithdrawRead} {slot : UInt64} {b : WithdrawPlan}
    (hC : (withdrawCompute a slot).eval = .ok b) :
    b.newTotSh = a.totSh - a.burnSh ∧ b.newRecSh = a.curSh - a.burnSh ∧
    (a.freeCap = 0 → a.lockedMm = 0 → a.delay = 0 → b.payout = 0) := by
  unfold withdrawCompute withdrawComputeSpec at hC
  simp only [Scalar.bind, Scalar.pure, Scalar.add, Scalar.sub, Scalar.require,
    Scalar.mulDiv, Pure.pure, Bind.bind, Except.bind] at hC
  split at hC
  · cases hC
  · rename_i v10 h10
    split at hC
    · cases hC
    · split at hC
      · cases hC
      · split at hC
        · cases hC
        · split at hC
          · cases hC
          · split at hC
            · cases hC
            · rename_i v5 h5
              split at hC
              · cases hC
              · rename_i v4 h4
                split at hC
                · cases hC
                · split at hC
                  · cases hC
                  · split at hC
                    · cases hC
                    · split at hC
                      · cases hC
                      · cases hC
                        refine ⟨rfl, rfl, fun hF hL hD => ?_⟩
                        simp only [mkWithdrawPlan, hD]
                        have hCap0 : v5 = 0 := by
                          rw [hF, hL] at h5
                          split at h5
                          · exact (Except.ok.inj h5).symm
                          · cases h5
                        have hPay0 : v4 = 0 := by
                          rw [hCap0] at h4
                          split at h4
                          · have hEq := (Except.ok.inj h4).symm
                            simpa using hEq
                          · cases h4
                        rw [hPay0]
                        have hNotPos : ¬ ((0 : UInt64) > 0) := by decide
                        rw [ite_eq_right (fun h => absurd h hNotPos)]

private theorem withdrawQuery_basic {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hLen : 11 ≤ wm.length} {v : WithdrawRead}
    (hQ : withdrawQuery.eval (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) = .ok v) :
    v.burnSh = ixReq ix ∧
    v.totSh = (vaultOf c (wm[0]'(by omega)).key).totalShares ∧
    v.delay = (vaultOf c (wm[0]'(by omega)).key).delay ∧
    v.curSh = (recOf c (wm[1]'(by omega)).key).shares ∧
    v.freeCap = (pflOf c (wm[5]'(by omega)).key).capital ∧
    v.lockedMm = (pflOf c (wm[5]'(by omega)).key).totalLockedMm := by
  svm_query_ok [withdrawQuery, pvCheckTokenProg] at hQ
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, hV⟩ := hQ
  subst hV
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem withdrawZeroEffects_of_zeroRefines
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {vault receipt owner : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault)
    (hK1 : (wm[1]'(by omega)).key = receipt)
    (hNeVR : vault ≠ receipt)
    (hNeOV : owner ≠ vault) (hNeOR : owner ≠ receipt)
    (hWrV : metaIsWritable wm vault = true)
    (hWrR : metaIsWritable wm receipt = true)
    (hVLive : (c.acctOrEmpty vault).lamports ≠ 0)
    (hRLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (hFunded : LedgerFunds c)
    (hPartial : ixReq ix ≠ (readReceipt (c.acctOrEmpty receipt).data).shares)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hRef : ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
      c.slot).Outcome (fun _ _ => False) ⟨pid, wm, sg⟩ c
      (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wm sg ix pid)))
      (executeChainTxn c pid PercolatorVault.dispatch wm sg ix).accts) :
    vaultOk c pid wm sg ix = true ∧
    WithdrawZeroEffects c (runVault c pid wm sg ix) vault receipt owner (ixReq ix) false := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hSucc : Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wm sg ix pid)) = true :=
    hRef.1.mpr en
  have hAccts : (runVault c pid wm sg ix).accts =
      (vaultWithdrawLocal c wm sg ix pid hLen).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  have hCommitK (k : Pubkey) (hNe0 : k ≠ vault) (hNe1 : k ≠ receipt) :
      (runVault c pid wm sg ix).accts k = c.accts k := by
    rw [congrFun hAccts k]
    unfold Contract.commit
    by_cases hW : metaIsWritable wm k = true
    · simp only [hW, ↓reduceIte]
      have hAppEq : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k = c.acctOrEmpty k :=
        localContract_apply_other _ _ k _ _
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hNe0)
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hNe1)
      rw [hAppEq]
      cases hLk : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      | some a =>
        have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
        have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
        unfold Chain.acctOrEmpty
        rw [hLk]
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
    · simp only [hW, Bool.false_eq_true, ↓reduceIte]
  have hPostV : (runVault c pid wm sg ix).acctOrEmpty vault =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault := by
    have hLamV : ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault).lamports =
        (c.acctOrEmpty vault).lamports := localContract_apply_lamports ..
    have hF : (((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault).lamports == 0) = false :=
      Bool.eq_false_iff.mpr fun h => hVLive (hLamV ▸ beq_iff_eq.mp h)
    unfold Chain.acctOrEmpty
    rw [congrFun hAccts vault]
    unfold Contract.commit
    simp only [hWrV, ↓reduceIte, hF, Bool.false_eq_true]
    rfl
  have hPostR : (runVault c pid wm sg ix).acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt := by
    have hLamR : ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt).lamports =
        (c.acctOrEmpty receipt).lamports := localContract_apply_lamports ..
    have hF : (((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt).lamports == 0) = false :=
      Bool.eq_false_iff.mpr fun h => hRLive (hLamR ▸ beq_iff_eq.mp h)
    unfold Chain.acctOrEmpty
    rw [congrFun hAccts receipt]
    unfold Contract.commit
    simp only [hWrR, ↓reduceIte, hF, Bool.false_eq_true]
    rfl
  have hEvEx : ∃ v res fs1 fs2,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs1, fs2) := by
    cases hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot with
    | error e =>
      exfalso
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel at en
      rw [hEv] at en
      dsimp only [Query.CpiUpdate2.localContract, Contract.Enabled] at en
      cases en
    | ok p =>
      rcases p with ⟨v, res, fs1, fs2⟩
      exact ⟨v, res, fs1, fs2, rfl⟩
  obtain ⟨v, res, fs1, fs2, hEv⟩ := hEvEx
  have hEv' := (Query.CpiUpdate2.eval_ok (withdrawAction (UInt64.ofNat wm.length))
    (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot v res fs1 fs2).mp hEv
  have hQ := withdrawQuery_basic hEv'.2.1
  have hC := withdrawCompute_fields hEv'.2.2.1
  have hFs1 : fs1 = [(PvOff.totalPendingShares, res.newVaultPend), (PvOff.totalShares, res.newTotSh)] :=
    hEv'.2.2.2.1.symm
  have hFs2 : fs2 = [(PvRecOff.cumShareSlots, res.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, res.newRecSh), (PvRecOff.minShares, res.newMin),
      (PvRecOff.pendingWithdrawShares, res.newRecPend), (PvRecOff.withdrawRequestSlot, res.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, res.newUnlock), (PvRecOff.exitCapPayout, res.newExitCap)] :=
    hEv'.2.2.2.2.symm
  obtain ⟨hVPend, hRPend, hRReq, hRUnl, hRCap⟩ :=
    ExitFwd.withdrawLocal_queue_effects hK0 hK1 hNeVR hVSz hRSz en
  refine ⟨hSucc, ?_⟩
  unfold WithdrawZeroEffects
  dsimp only
  refine ⟨?_,
    by
      change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
      rw [hPostV]
      exact hVPend,
    ⟨?_,
     by
      change byteArrayReadU64 _ PvRecOff.pendingWithdrawShares.toNat = _
      rw [hPostR]
      exact hRPend,
     by
      change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
      rw [hPostR]
      exact hRReq,
     by
      change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
      rw [hPostR]
      exact hRUnl,
     by
      change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
      rw [hPostR]
      exact hRCap hPartial,
     hCommitK owner hNeOV hNeOR⟩, fun k hV hR _ => hCommitK k hV hR⟩
  · change byteArrayReadU64 ((runVault c pid wm sg ix).acctOrEmpty vault).data PvOff.totalShares.toNat =
      (vaultOf c vault).totalShares - ixReq ix
    rw [hPostV]
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv]
    have hIn0 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
        (withdrawAction (UInt64.ofNat wm.length)).first = vault := hK0
    have hIn1 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
        (withdrawAction (UInt64.ofNat wm.length)).second = receipt := hK1
    rw [hIn0, hIn1, hFs1, hFs2]
    dsimp only [Query.CpiUpdate2.localContract]
    have hSkip : (Contract.words receipt
        [(PvRecOff.cumShareSlots, res.newCum), (PvRecOff.lastAccrualSlot, c.slot),
         (PvRecOff.shares, res.newRecSh), (PvRecOff.minShares, res.newMin),
         (PvRecOff.pendingWithdrawShares, res.newRecPend), (PvRecOff.withdrawRequestSlot, res.newReqSlot),
         (PvRecOff.withdrawUnlockSlot, res.newUnlock), (PvRecOff.exitCapPayout, res.newExitCap)]).apply
        ((Contract.words vault [(PvOff.totalPendingShares, res.newVaultPend),
          (PvOff.totalShares, res.newTotSh)]).apply c.acctOrEmpty) vault =
        (Contract.words vault [(PvOff.totalPendingShares, res.newVaultPend),
          (PvOff.totalShares, res.newTotSh)]).apply c.acctOrEmpty vault := by
      dsimp only [Contract.words, Contract.apply]
      simp only [hNeVR, ↓reduceIte]
    dsimp only [Contract.apply]
    rw [hSkip]
    dsimp only [Contract.words, Contract.apply]
    simp only [↓reduceIte]
    have hSzPatch (ba : ByteArray) (off : Nat) (w : UInt64) :
        (patch ba off (u64ToLeBytes w)).size = ba.size := patch_size ..
    rw [Contract.byteArrayReadU64_patch_u64 (by
      rw [hSzPatch, hVSz]
      decide)]
    rw [hK0] at hQ
    rw [hC.1, hQ.1, hQ.2.1]
  · change byteArrayReadU64 ((runVault c pid wm sg ix).acctOrEmpty receipt).data PvRecOff.shares.toNat =
      (recOf c receipt).shares - ixReq ix
    rw [hPostR]
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv]
    have hIn0 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
        (withdrawAction (UInt64.ofNat wm.length)).first = vault := hK0
    have hIn1 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
        (withdrawAction (UInt64.ofNat wm.length)).second = receipt := hK1
    rw [hIn0, hIn1, hFs1, hFs2]
    dsimp only [Query.CpiUpdate2.localContract]
    have hSkipV : (Contract.words vault [(PvOff.totalPendingShares, res.newVaultPend),
        (PvOff.totalShares, res.newTotSh)]).apply c.acctOrEmpty receipt =
        c.acctOrEmpty receipt := by
      dsimp only [Contract.words, Contract.apply]
      simp only [hNeVR.symm, ↓reduceIte]
    have hRecW (db : HandlerContract.AccountDb) :
        ((Contract.words receipt
          [(PvRecOff.cumShareSlots, res.newCum), (PvRecOff.lastAccrualSlot, c.slot),
           (PvRecOff.shares, res.newRecSh), (PvRecOff.minShares, res.newMin),
           (PvRecOff.pendingWithdrawShares, res.newRecPend), (PvRecOff.withdrawRequestSlot, res.newReqSlot),
           (PvRecOff.withdrawUnlockSlot, res.newUnlock), (PvRecOff.exitCapPayout, res.newExitCap)]).apply
          db receipt).data =
        patch (patch (patch (patch (patch (patch (patch (patch (db receipt).data
          PvRecOff.cumShareSlots.toNat (u64ToLeBytes res.newCum))
          PvRecOff.lastAccrualSlot.toNat (u64ToLeBytes c.slot))
          PvRecOff.shares.toNat (u64ToLeBytes res.newRecSh))
          PvRecOff.minShares.toNat (u64ToLeBytes res.newMin))
          PvRecOff.pendingWithdrawShares.toNat (u64ToLeBytes res.newRecPend))
          PvRecOff.withdrawRequestSlot.toNat (u64ToLeBytes res.newReqSlot))
          PvRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes res.newUnlock))
          PvRecOff.exitCapPayout.toNat (u64ToLeBytes res.newExitCap) := by
      dsimp only [Contract.words, Contract.apply]
      simp only [↓reduceIte]
    dsimp only [Contract.apply]
    have hSzPatch (ba : ByteArray) (off : Nat) (w : UInt64) :
        (patch ba off (u64ToLeBytes w)).size = ba.size := patch_size ..
    have hFitR (off : UInt64) (h : off.toNat + 8 ≤ PvRecOff.size.toNat) (ba : ByteArray)
        (hB : ba.size = PvRecOff.size.toNat) : off.toNat + 8 ≤ ba.size := by
      rw [hB]
      exact h
    rw [hRecW, hSkipV]
    iterate 5 rw [LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzPatch, hRSz])) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hRSz]))]
    rw [hK1] at hQ
    rw [hC.2.1, hQ.1, hQ.2.2.2.1]

private theorem serializeTx_with_default (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    { serializeTx c ms sg ix pid with cpiHandler := defaultCpiHandler } =
      serializeTx c ms sg ix pid := rfl

theorem step_ok_of_succeeded {m : SvmStep Unit} (h : Contract.succeeded m = true) :
    ∃ post, m = .ok () post := by
  cases m with
  | ok u t => exact ⟨t, rfl⟩
  | err _ _ => cases h

/-! ### 2. Shared Symbolic Fixture Primitives & Real Off-Curve PDAs -/

def wPk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

def putLeBytes (off : Nat) (bs : List UInt8) (k : Nat) : Option UInt8 :=
  if h : off ≤ k ∧ k < off + bs.length then some (bs[k - off]'(by omega)) else none

def pkToLeBytes (p : Pubkey) : List UInt8 :=
  u64ToLeBytes p.w0 ++ u64ToLeBytes p.w1 ++ u64ToLeBytes p.w2 ++ u64ToLeBytes p.w3

def putFieldList : List (Nat × List UInt8) → Nat → UInt8
  | [], _ => 0
  | (off, bs) :: rest, k =>
    match putLeBytes off bs k with
    | some x => x
    | none => putFieldList rest k

def mkBytes (n : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin n => putFieldList fs i.val)

theorem mkBytes_size (n : Nat) (fs : List (Nat × List UInt8)) :
    (mkBytes n fs).size = n := Array.size_ofFn

private theorem byteArrayRead_ofFn {n : Nat} (f : Fin n → UInt8) (k : Nat) (hk : k < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) k = f ⟨k, hk⟩ := by
  unfold byteArrayRead
  simp only [ByteArray.size, Array.size_ofFn, hk, ↓reduceDIte]
  exact Array.getElem_ofFn (h := by
    rw [Array.size_ofFn]
    exact hk)

theorem mkBytes_read (n : Nat) (fs : List (Nat × List UInt8)) (k : Nat) (hk : k < n) :
    byteArrayRead (mkBytes n fs) k = putFieldList fs k :=
  byteArrayRead_ofFn (fun i : Fin n => putFieldList fs i.val) k hk

def putU32 (fs : List (Nat × List UInt8)) (off : Nat) : UInt32 :=
  (putFieldList fs off).toUInt32 ||| ((putFieldList fs (off + 1)).toUInt32 <<< 8) |||
  ((putFieldList fs (off + 2)).toUInt32 <<< 16) ||| ((putFieldList fs (off + 3)).toUInt32 <<< 24)

def putU64 (fs : List (Nat × List UInt8)) (off : Nat) : UInt64 :=
  (putU32 fs off).toUInt64 ||| ((putU32 fs (off + 4)).toUInt64 <<< 32)

def putPk (fs : List (Nat × List UInt8)) (off : Nat) : Pubkey :=
  ⟨putU64 fs off, putU64 fs (off + 8), putU64 fs (off + 16), putU64 fs (off + 24)⟩

theorem mkBytes_readU32 {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h4 : off + 4 ≤ n)
    (v : UInt32) (hEq : putU32 fs off = v) :
    byteArrayReadU32 (mkBytes n fs) off = v := by
  unfold byteArrayReadU32
  rw [mkBytes_read n fs off (by omega), mkBytes_read n fs (off + 1) (by omega),
    mkBytes_read n fs (off + 2) (by omega), mkBytes_read n fs (off + 3) (by omega)]
  exact hEq

theorem mkBytes_readU64 {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h8 : off + 8 ≤ n)
    (v : UInt64) (hEq : putU64 fs off = v) :
    byteArrayReadU64 (mkBytes n fs) off = v := by
  unfold byteArrayReadU64
  rw [mkBytes_readU32 off (by omega) _ rfl, mkBytes_readU32 (off + 4) (by omega) _ rfl]
  exact hEq

theorem mkBytes_readPubkey {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h32 : off + 32 ≤ n)
    (pk : Pubkey) (hEq : putPk fs off = pk) :
    byteArrayReadPubkey (mkBytes n fs) off = pk := by
  unfold byteArrayReadPubkey
  rw [mkBytes_readU64 off (by omega) _ rfl, mkBytes_readU64 (off + 8) (by omega) _ rfl,
    mkBytes_readU64 (off + 16) (by omega) _ rfl, mkBytes_readU64 (off + 24) (by omega) _ rfl]
  exact hEq

theorem mkBytes_slice_readU64 {n base len : Nat} {fs : List (Nat × List UInt8)}
    (hFit : base + len ≤ n) (off : Nat) (h8 : off + 8 ≤ len) (v : UInt64)
    (hEq : putU64 fs (base + off) = v) :
    byteArrayReadU64 (sliceBytes (mkBytes n fs) base len) off = v := by
  unfold byteArrayReadU64 byteArrayReadU32
  rw [byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    mkBytes_read n fs (base + off) (by omega), mkBytes_read n fs (base + (off + 1)) (by omega),
    mkBytes_read n fs (base + (off + 2)) (by omega), mkBytes_read n fs (base + (off + 3)) (by omega),
    mkBytes_read n fs (base + (off + 4)) (by omega), mkBytes_read n fs (base + (off + 4 + 1)) (by omega),
    mkBytes_read n fs (base + (off + 4 + 2)) (by omega), mkBytes_read n fs (base + (off + 4 + 3)) (by omega)]
  unfold putU64 putU32 at hEq
  simpa only [Nat.add_assoc] using hEq

theorem mkBytes_slice_readPubkey {n base len : Nat} {fs : List (Nat × List UInt8)}
    (hFit : base + len ≤ n) (off : Nat) (h32 : off + 32 ≤ len) (pk : Pubkey)
    (hEq : putPk fs (base + off) = pk) :
    byteArrayReadPubkey (sliceBytes (mkBytes n fs) base len) off = pk := by
  unfold byteArrayReadPubkey
  rw [mkBytes_slice_readU64 hFit off (by omega) (putU64 fs (base + off)) rfl,
    mkBytes_slice_readU64 hFit (off + 8) (by omega) (putU64 fs (base + off + 8)) (by rw [Nat.add_assoc]),
    mkBytes_slice_readU64 hFit (off + 16) (by omega) (putU64 fs (base + off + 16)) (by rw [Nat.add_assoc]),
    mkBytes_slice_readU64 hFit (off + 24) (by omega) (putU64 fs (base + off + 24)) (by rw [Nat.add_assoc])]
  exact hEq

def acctLookup : List ChainAcct → Pubkey → Option ChainAcct
  | [], _ => none
  | a :: rest, k => if k == a.key then some a else acctLookup rest k

theorem acctLookup_key (l : List ChainAcct) (k : Pubkey) (a : ChainAcct)
    (h : acctLookup l k = some a) : a.key = k := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    unfold acctLookup at h
    by_cases hEq : (k == hd.key) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact (beq_iff_eq.mp hEq).symm
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

theorem acctLookup_mem (l : List ChainAcct) (k : Pubkey) (a : ChainAcct)
    (h : acctLookup l k = some a) : a ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    unfold acctLookup at h
    by_cases hEq : (k == hd.key) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact List.mem_cons_self
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem totalAccsBytes_le_of_bound (specs : List SerializedAccSpec) (B : Nat)
    (hB : ∀ sp ∈ specs, sp.dataLen.toNat ≤ B) (hBLt : B + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    totalAccsBytes specs ≤ specs.length * (B + ABI.accStrideRoundAdd.toNat) := by
  unfold totalAccsBytes
  induction specs with
  | nil => simp [accOffsetNat]
  | cons hd tl ih =>
    have hHd := hB hd List.mem_cons_self
    have hTl := ih fun s hs => hB s (List.mem_cons_of_mem _ hs)
    have hStep : hd.stride.toNat ≤ B + ABI.accStrideRoundAdd.toNat := by
      unfold SerializedAccSpec.stride
      split
      · have h8 : (8 : UInt64).toNat = 8 := rfl
        have hR : 8 ≤ ABI.accStrideRoundAdd.toNat := by decide
        omega
      · have hSum : (hd.dataLen + ABI.accStrideRoundAdd).toNat = hd.dataLen.toNat + ABI.accStrideRoundAdd.toNat :=
          u64_add_toNat_noWrap (by omega)
        have hAnd : ((hd.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
            (hd.dataLen + ABI.accStrideRoundAdd).toNat := by
          have := UInt64.toNat_and (hd.dataLen + ABI.accStrideRoundAdd) ABI.align8Mask
          rw [this]
          exact Nat.and_le_left
        omega
    simp only [accOffsetNat, List.length_cons, Nat.succ_mul]
    omega

private theorem txAccSpecs_dup_dataLen (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    {j : Nat} (hj : j < (txAccSpecs c wm sg).length)
    (hDup : ((txAccSpecs c wm sg)[j]'hj).isDup = true) :
    ((txAccSpecs c wm sg)[j]'hj).dataLen = 0 := by
  have hjW : j < wm.length := by rwa [txAccSpecs_length] at hj
  suffices ∀ (ms : List TxAccMeta) (seen : List Pubkey) (k : Nat) (hk : k < ms.length),
      ((txAccSpecsAux c wm sg seen ms)[k]'(txAccSpecsAux_length .. ▸ hk)).isDup = true →
      ((txAccSpecsAux c wm sg seen ms)[k]'(txAccSpecsAux_length .. ▸ hk)).dataLen = 0 from
    this wm [] j hjW hDup
  intro ms
  induction ms with
  | nil =>
    intro _ _ hk
    cases hk
  | cons hd tl ih =>
    intro seen k hk hD
    cases k with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero] at hD ⊢
      cases hF : findKeyIdx hd.key seen.reverse with
      | none =>
        simp only [hF] at hD
        cases hD
      | some _ => rfl
    | succ k' => exact ih (hd.key :: seen) k' (Nat.lt_of_succ_lt_succ hk) hD

theorem agaveTxBounds_of_le (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hLen : wm.length ≤ 14) (hIx : ix.size ≤ 64)
    (hSzLe : ∀ m0 ∈ wm, (c.acctOrEmpty m0.key).data.size ≤ 1856) :
    AgaveTxBounds c wm sg ix := by
  have hSpecLen (sp : SerializedAccSpec) (hsp : sp ∈ txAccSpecs c wm sg) : sp.dataLen.toNat ≤ 1856 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsp
    have hjW : j < wm.length := by rwa [txAccSpecs_length] at hj
    by_cases hDup : ((txAccSpecs c wm sg)[j]'hj).isDup = true
    · rw [txAccSpecs_dup_dataLen c wm sg hj hDup]
      decide
    · have hNd : ((txAccSpecs c wm sg)[j]'hj).isDup = false := Bool.eq_false_iff.mpr hDup
      have hDl := (txAccSpecs_nonDup_fields c wm sg hjW hNd).2.2.2.2.2.2
      have hSz := hSzLe (wm[j]'hjW) (List.getElem_mem hjW)
      rw [hDl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hSz
  refine ⟨by omega, fun m0 hm => ?_, ?_⟩
  · have h1 := hSzLe m0 hm
    have h2 : ABI.accStrideRoundAdd.toNat < 11000 := by decide
    omega
  · have hTot := totalAccsBytes_le_of_bound (txAccSpecs c wm sg) 1856 hSpecLen (by decide)
    have hSpL : (txAccSpecs c wm sg).length = wm.length := txAccSpecs_length c wm sg
    rw [hSpL] at hTot
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hAdd : ABI.accStrideRoundAdd.toNat < 11000 := by decide
    have hMul : wm.length * (1856 + ABI.accStrideRoundAdd.toNat) ≤ 14 * (1856 + 11000) :=
      Nat.mul_le_mul hLen (by omega)
    omega

def wAuthPk : Pubkey :=
  ⟨15530436944578430407, 13213077761322454134, 16862809459527612190, 1103073942868958046⟩

def wDexVaultPk : Pubkey :=
  ⟨12177950655056350502, 11715915066336320568, 364354367678362883, 4905295036266836184⟩

theorem wAuthPk_valid :
    pdaDerive (pda3SeedsBytes TAG_PV_AUTH (wPk 30) 255) (pubkeyToBytes (wPk 100)) =
      pubkeyToBytes wAuthPk ∧ ConcreteIsOffCurvePda wAuthPk :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

theorem wDexVaultPk_valid :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (wPk 4) 254) (pubkeyToBytes (wPk 10)) =
      pubkeyToBytes wDexVaultPk ∧ ConcreteIsOffCurvePda wDexVaultPk :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

abbrev wPid : Pubkey := wPk 100
abbrev wCorePid : Pubkey := wPk 10
abbrev wVaultPk : Pubkey := wPk 30
abbrev wRecPk : Pubkey := wPk 1
abbrev wOwnPk : Pubkey := wPk 2
abbrev wDestPk : Pubkey := wPk 3
abbrev wDexPk : Pubkey := wPk 4
abbrev wPflPk : Pubkey := wPk 5
abbrev wMintPk : Pubkey := wPk 7
abbrev wMktPk : Pubkey := wPk 11
abbrev wAmmPk : Pubkey := wPk 12
abbrev wFeedPk : Pubkey := wPk 13
abbrev wMatcherPk : Pubkey := wPk 20
abbrev wFeedProgPk : Pubkey := wPk 21
abbrev wFeedIdPk : Pubkey := wPk 22
abbrev wCallerPk : Pubkey := wPid

abbrev wReg : ProgramRegistry := fun k => if k == wCorePid then some Core.dispatch else none
abbrev wFb : VerifyCpiFullHandler := fun mem inv => (defaultCpiHandler mem inv, none)
abbrev wStack : List Pubkey := []
abbrev wLinked : List (List UInt8) := [pubkeyToBytes wCorePid]
abbrev wRuntime : VerifyCpiHandler := linkedCore wReg 1 wFb (wCallerPk :: wStack) wLinked

theorem wCfg : Registered wCorePid wReg wFb wCallerPk wStack :=
  { dispatch := by simp [wReg]
    not22 := by decide
    covered := fun k hk => by
      have hNe : (k == wCorePid) = false := beq_false_of_ne fun he => hk (he ▸ List.mem_cons_self)
      simp only [wReg, hNe, Bool.false_eq_true, ↓reduceIte]
    token := by decide
    system := by decide
    policy := defaultCpiHandler_satisfies_cpiPolicyAgave _ }

def wPolicy : AgavePolicy :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

theorem wPolicy_signed (sg : List Pubkey) : wPolicy.Signed sg :=
  fun _ _ => ⟨trivial, id⟩

theorem poly_cpi_settled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot))
    (pay : UInt64) (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hKeep : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM wStack wLinked pay)
    (cfg : Registered (wm[10]'(by omega)).key wReg wFb wCallerPk wStack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ wLinked)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawSettled c wm sg ix pid hLenM wRuntime wLinked pay :=
  withdrawVault_cpi_settled (m := m) S hLenM tag
    (vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe hDelayOk)
    posPay hPayEq hKeep funded ledger cfg member clkReady hPidTok

private theorem poly_full_cpi_settled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot))
    (pay : UInt64) (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM wStack wLinked pay)
    (cfg : Registered (wm[10]'(by omega)).key wReg wFb wCallerPk wStack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ wLinked)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawFullSettled c wm sg ix pid hLenM wRuntime wLinked pay :=
  withdrawVault_full_cpi_settled (m := m) S hLenM tag
    (vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe hDelayOk)
    posPay hPayEq hFull hLamFit funded ledger cfg member clkReady hPidTok

private theorem poly_full_zero_settled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot))
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hPay0 : vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix = 0)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (funded : LedgerFunds c)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawFullZeroSettled c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) :=
  withdrawVault_full_zero_settled (m := m) S hLenM tag
    (vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe hDelayOk)
    hFull hPay0 hLamFit funded clkReady hPidTok

private theorem poly_partial_zero_effects (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot))
    {vault receipt owner : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault) (hK1 : (wm[1]'(by omega)).key = receipt)
    (hNeVR : vault ≠ receipt) (hNeOV : owner ≠ vault) (hNeOR : owner ≠ receipt)
    (hWrV : metaIsWritable wm vault = true) (hWrR : metaIsWritable wm receipt = true)
    (hVLive : (c.acctOrEmpty vault).lamports ≠ 0) (hRLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (funded : LedgerFunds c) (clkReady : VaultClockReady c wm m hLenM)
    (partialZero : ∀ v res fs1 fs2,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs1, fs2) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    vaultOk c pid wm sg ix = true ∧
    WithdrawZeroEffects c (runVault c pid wm sg ix) vault receipt owner (ixReq ix) false :=
  have hEn := vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe hDelayOk
  have hPart : ixReq ix ≠ (readReceipt (c.acctOrEmpty receipt).data).shares := by
    intro hEq
    have hEvEx : ∃ p, (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok p := by
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel at hEn
      cases hE : (withdrawAction (UInt64.ofNat wm.length)).eval
          (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
          c.slot with
      | error e =>
        rw [hE] at hEn
        cases hEn
      | ok p => exact ⟨p, rfl⟩
    obtain ⟨⟨v, res, fs1, fs2⟩, hEv⟩ := hEvEx
    have hEv' := (Query.CpiUpdate2.eval_ok _ _ _ _ _ _ _).mp hEv
    have hQ := withdrawQuery_basic hEv'.2.1
    have hC := withdrawCompute_fields hEv'.2.2.1
    have hZ : res.newRecSh = 0 := by
      rw [hC.2.1, hQ.1, hQ.2.2.2.1, hK1]
      change (readReceipt (c.acctOrEmpty receipt).data).shares - ixReq ix = 0
      rw [hEq]
      exact UInt64.sub_self _
    exact (partialZero v res fs1 fs2 hEv).1 hZ
  withdrawZeroEffects_of_zeroRefines (hLenM := hLenM) hK0 hK1 hNeVR hNeOV hNeOR hWrV hWrR
    hVLive hRLive hVSz hRSz funded hPart hEn
    (withdrawVault_zero_refines (m := m) S hLenM tag clkReady partialZero)

/-! ### 3. Flat Vault Fixtures & `#248(b)` Witnesses (Full-Burn `pay>0`/`pay=0`, Partial `pay=0`, Matured Flat) -/

def u32Le (v : UInt32) : List UInt8 := LeanSVM.Verify.u32ToLeBytes v

def mkVaultFields (delay : UInt64) : List (Nat × List UInt8) :=
  [(PvOff.magic.toNat, u32Le MAGIC_PVAULT), (PvOff.percProg.toNat, pkToLeBytes wCorePid),
   (PvOff.dex.toNat, pkToLeBytes wDexPk), (PvOff.vaultPortfolio.toNat, pkToLeBytes wPflPk),
   (PvOff.totalShares.toNat, u64ToLeBytes 1000000), (PvOff.allowedMatcherProg.toNat, pkToLeBytes wMatcherPk),
   (PvOff.withdrawDelaySlots.toNat, u64ToLeBytes delay), (PvOff.pdaBump.toNat, [255])]

def wRecFields : List (Nat × List UInt8) :=
  [(PvRecOff.magic.toNat, u32Le MAGIC_PVREC), (PvRecOff.vault.toNat, pkToLeBytes wVaultPk),
   (PvRecOff.owner.toNat, pkToLeBytes wOwnPk), (PvRecOff.shares.toNat, u64ToLeBytes 500000)]

def wDexFields : List (Nat × List UInt8) :=
  [(Dex.magicOff.toNat, u32Le MAGIC_DEX), (Dex.vaultBumpOff.toNat, [254]), (Dex.decimalsOff.toNat, [6]),
   (Dex.quoteMintOff.toNat, pkToLeBytes wMintPk), (Dex.vaultPdaOff.toNat, pkToLeBytes wDexVaultPk),
   (Dex.vaultBalanceOff.toNat, u64ToLeBytes 1000000), (Dex.totalCapitalOff.toNat, u64ToLeBytes 1000000)]

def mkFlatPflFields (cap : UInt64) : List (Nat × List UInt8) :=
  [(PortfolioHeader.magicOff.toNat, u32Le MAGIC_PORTFOLIO),
   (PortfolioHeader.dexOff.toNat, pkToLeBytes wDexPk),
   (PortfolioHeader.ownerOff.toNat, pkToLeBytes wAuthPk),
   (PortfolioHeader.capitalOff.toNat, u64ToLeBytes cap)]

def wMintFields : List (Nat × List UInt8) := [(44, [6]), (45, [1])]

def wDexVaultFields : List (Nat × List UInt8) :=
  [(0, pkToLeBytes wMintPk), (32, pkToLeBytes wDexVaultPk), (64, u64ToLeBytes 1000000), (108, [1])]

def wDestFields : List (Nat × List UInt8) :=
  [(0, pkToLeBytes wMintPk), (32, pkToLeBytes wOwnPk), (108, [1])]

abbrev mkVaultA (delay : UInt64) : ChainAcct :=
  { key := wVaultPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvOff.size.toNat (mkVaultFields delay), executable := false }

abbrev wRecA : ChainAcct :=
  { key := wRecPk, owner := wPid, lamports := 1000000,
    data := mkBytes PvRecOff.size.toNat wRecFields, executable := false }

abbrev wOwnA : ChainAcct :=
  { key := wOwnPk, owner := ⟨0, 0, 0, 0⟩, lamports := 500000,
    data := ByteArray.empty, executable := false }

abbrev wDestA : ChainAcct :=
  { key := wDestPk, owner := splTokenProgId, lamports := 1000000,
    data := mkBytes 165 wDestFields, executable := false }

abbrev wDexA : ChainAcct :=
  { key := wDexPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes Dex.size.toNat wDexFields, executable := false }

abbrev mkFlatPflA (cap : UInt64) : ChainAcct :=
  { key := wPflPk, owner := wCorePid, lamports := 1000000,
    data := mkBytes PflOff.size.toNat (mkFlatPflFields cap), executable := false }

abbrev wMintA : ChainAcct :=
  { key := wMintPk, owner := splTokenProgId, lamports := 1000000,
    data := mkBytes 82 wMintFields, executable := false }

abbrev wDexVaultA : ChainAcct :=
  { key := wDexVaultPk, owner := splTokenProgId, lamports := 1000000,
    data := mkBytes 165 wDexVaultFields, executable := false }

def mkFlatAccts (cap delay : UInt64) : List ChainAcct :=
  [mkVaultA delay, wRecA, wOwnA, wDestA, wDexA, mkFlatPflA cap, wMintA, wDexVaultA]

def mkFlatChain (cap delay slot : UInt64) : Chain :=
  { accts := acctLookup (mkFlatAccts cap delay)
    slot := slot
    unixTimestamp := 1000
    keysConsistent := fun k a ha => acctLookup_key (mkFlatAccts cap delay) k a ha }

def wFlatMetas : List TxAccMeta :=
  withdrawVaultMetas wVaultPk wRecPk wOwnPk wDestPk wDexPk wPflPk wAuthPk wMintPk wDexVaultPk
    splTokenProgId wCorePid

abbrev wSg : List Pubkey := [wOwnPk]

theorem flat_A0 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wVaultPk = mkVaultA delay := rfl
theorem flat_A1 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wRecPk = wRecA := rfl
theorem flat_A2 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wOwnPk = wOwnA := rfl
theorem flat_A3 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wDestPk = wDestA := rfl
theorem flat_A4 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wDexPk = wDexA := rfl
theorem flat_A5 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wPflPk = mkFlatPflA cap := rfl
theorem flat_A6 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wAuthPk = emptyChainAcct wAuthPk := rfl
theorem flat_A7 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wMintPk = wMintA := rfl
theorem flat_A8 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wDexVaultPk = wDexVaultA := rfl
theorem flat_A9 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId := rfl
theorem flat_A10 (cap delay slot : UInt64) :
    (mkFlatChain cap delay slot).acctOrEmpty wCorePid = emptyChainAcct wCorePid := rfl

theorem wDexRead :
    let D := Dex.readBytes wDexA.data
    D.magic = MAGIC_DEX ∧ D.vaultBump = 254 ∧ D.decimals = 6 ∧
    D.quoteMint = wMintPk ∧ D.vaultPda = wDexVaultPk ∧
    D.vaultBalance = 1000000 ∧ D.totalCapital = 1000000 := by
  dsimp only [Dex.readBytes]
  refine ⟨mkBytes_readU32 0 (by decide) MAGIC_DEX (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey _ (by decide) wMintPk (by decide),
    mkBytes_readPubkey _ (by decide) wDexVaultPk (by decide),
    mkBytes_readU64 _ (by decide) 1000000 (by decide),
    mkBytes_readU64 _ (by decide) 1000000 (by decide)⟩

theorem wSplTransfer {pay : UInt64} (hLe : pay.toNat ≤ 1000000) :
    SplTransferFacts wDexVaultA wMintA wDestA wMintPk wDexVaultPk pay
      (Dex.readBytes wDexA.data).decimals := by
  rw [wDexRead.2.2.1]
  refine ⟨rfl, rfl, rfl, mkBytes_size .., mkBytes_size .., mkBytes_size ..,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      unfold ChainAcct.splState
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      unfold ChainAcct.splState
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey 0 (by decide) _ (by decide),
    mkBytes_readPubkey 0 (by decide) _ (by decide),
    mkBytes_readU32 109 (by decide) 0 (by decide),
    mkBytes_readU32 109 (by decide) 0 (by decide),
    mkBytes_readPubkey 32 (by decide) _ (by decide),
    Or.inl (by
      unfold ChainAcct.splDelegateOpt
      rw [mkBytes_readU32 72 (by decide) 0 (by decide)]
      decide),
    by
      unfold ChainAcct.splAmount
      rw [mkBytes_readU64 64 (by decide) 1000000 (by decide)]
      exact hLe,
    by
      unfold ChainAcct.splAmount
      rw [mkBytes_readU64 64 (by decide) 0 (by decide)]
      change 0 + pay.toNat < 2 ^ 64
      omega,
    rfl, rfl⟩

theorem wRecRead :
    let R := PvRec.readBytes wRecA.data
    R.magic = MAGIC_PVREC ∧ R.vault = wVaultPk ∧ R.owner = wOwnPk ∧ R.shares = 500000 ∧
    R.lastDeposit = 0 ∧ R.pending = 0 ∧ R.unlock = 0 ∧ R.exitCap = 0 := by
  dsimp only [PvRec.readBytes]
  exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PVREC (by decide),
    mkBytes_readPubkey _ (by decide) wVaultPk (by decide),
    mkBytes_readPubkey _ (by decide) wOwnPk (by decide),
    mkBytes_readU64 _ (by decide) 500000 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide),
    mkBytes_readU64 _ (by decide) 0 (by decide)⟩

theorem mkVaultRead (delay : UInt64) (hDelay : delay = 0 ∨ delay = 10) :
    let V := PvVault.readBytes (mkVaultA delay).data
    V.magic = MAGIC_PVAULT ∧ V.percProg = wCorePid ∧ V.portfolio = wPflPk ∧
    V.totalShares = 1000000 ∧ V.delay = delay ∧ V.totalPending = 0 ∧
    byteArrayReadPubkey (mkVaultA delay).data PvOff.dex.toNat = wDexPk ∧
    byteArrayReadPubkey (mkVaultA delay).data PvOff.allowedMatcherProg.toNat = wMatcherPk ∧
    byteArrayRead (mkVaultA delay).data PvOff.pdaBump.toNat = 255 ∧
    byteArrayReadU64 (mkVaultA delay).data PvOff.lockupSlots.toNat = 0 := by
  rcases hDelay with rfl | rfl
  · dsimp only [PvVault.readBytes]
    exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PVAULT (by decide),
      mkBytes_readPubkey _ (by decide) wCorePid (by decide),
      mkBytes_readPubkey _ (by decide) wPflPk (by decide),
      mkBytes_readU64 _ (by decide) 1000000 (by decide),
      mkBytes_readU64 _ (by decide) 0 (by decide),
      mkBytes_readU64 _ (by decide) 0 (by decide),
      mkBytes_readPubkey _ (by decide) wDexPk (by decide),
      mkBytes_readPubkey _ (by decide) wMatcherPk (by decide),
      by
        rw [mkBytes_read _ _ _ (by decide)]
        decide,
      mkBytes_readU64 _ (by decide) 0 (by decide)⟩
  · dsimp only [PvVault.readBytes]
    exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PVAULT (by decide),
      mkBytes_readPubkey _ (by decide) wCorePid (by decide),
      mkBytes_readPubkey _ (by decide) wPflPk (by decide),
      mkBytes_readU64 _ (by decide) 1000000 (by decide),
      mkBytes_readU64 _ (by decide) 10 (by decide),
      mkBytes_readU64 _ (by decide) 0 (by decide),
      mkBytes_readPubkey _ (by decide) wDexPk (by decide),
      mkBytes_readPubkey _ (by decide) wMatcherPk (by decide),
      by
        rw [mkBytes_read _ _ _ (by decide)]
        decide,
      mkBytes_readU64 _ (by decide) 0 (by decide)⟩

theorem mkFlatPflRead (cap : UInt64) (hCap : cap = 1000000 ∨ cap = 0) :
    let P := PortfolioHeader.readBytes (mkFlatPflA cap).data
    P.magic = MAGIC_PORTFOLIO ∧ P.totalLockedMm = 0 ∧ P.dex = wDexPk ∧
    P.owner = wAuthPk ∧ P.capital = cap ∧ P.totalIm = 0 := by
  rcases hCap with rfl | rfl
  · dsimp only [PortfolioHeader.readBytes]
    exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PORTFOLIO (by decide),
      mkBytes_readU64 16 (by decide) 0 (by decide),
      mkBytes_readPubkey 24 (by decide) wDexPk (by decide),
      mkBytes_readPubkey 56 (by decide) wAuthPk (by decide),
      mkBytes_readU64 88 (by decide) 1000000 (by decide),
      mkBytes_readU64 104 (by decide) 0 (by decide)⟩
  · dsimp only [PortfolioHeader.readBytes]
    exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PORTFOLIO (by decide),
      mkBytes_readU64 16 (by decide) 0 (by decide),
      mkBytes_readPubkey 24 (by decide) wDexPk (by decide),
      mkBytes_readPubkey 56 (by decide) wAuthPk (by decide),
      mkBytes_readU64 88 (by decide) 0 (by decide),
      mkBytes_readU64 104 (by decide) 0 (by decide)⟩

theorem mkFlatPfl_idle (cap : UInt64) (hCap : cap = 1000000 ∨ cap = 0) :
    ∀ i < 8, (TypedChainComposition.legOf (mkFlatPflA cap) i).active = 0 := by
  intro i hi
  change (Leg.readBytes (sliceBytes (mkFlatPflA cap).data (portfolioLayout.slotOffNat i) Leg.size.toNat)).active = 0
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by
    change 144 + i * 104 + 0 < 976
    omega)]
  rcases hCap with rfl | rfl
  · have hZ : ∀ x : Fin 8, putFieldList (mkFlatPflFields 1000000) (144 + x.val * 104 + 0) = 0 := by decide
    exact hZ ⟨i, hi⟩
  · have hZ : ∀ x : Fin 8, putFieldList (mkFlatPflFields 0) (144 + x.val * 104 + 0) = 0 := by decide
    exact hZ ⟨i, hi⟩

theorem mkFlatPfl_idleByte (cap : UInt64) (hCap : cap = 1000000 ∨ cap = 0) :
    ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (mkFlatPflA cap).data (legActive i.val).toNat = 0 := by
  intro i
  have hOff : (legActive i.val).toNat = 144 + i.val * 104 + 0 := by
    have hF : ∀ x : Fin MAX_LEGS.toNat, (legActive x.val).toNat = 144 + x.val * 104 + 0 := by decide
    exact hF i
  rw [hOff, mkBytes_read _ _ _ (by
    have := i.isLt
    change i.val < 8 at this
    change 144 + i.val * 104 + 0 < 976
    omega)]
  rcases hCap with rfl | rfl
  · have hZ : ∀ x : Fin MAX_LEGS.toNat, putFieldList (mkFlatPflFields 1000000) (144 + x.val * 104 + 0) = 0 := by
      decide
    exact hZ i
  · have hZ : ∀ x : Fin MAX_LEGS.toNat, putFieldList (mkFlatPflFields 0) (144 + x.val * 104 + 0) = 0 := by
      decide
    exact hZ i

theorem flat_funded (cap delay slot : UInt64) : LedgerFunds (mkFlatChain cap delay slot) := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := acctLookup_mem (mkFlatAccts cap delay) k a ha
    simp only [mkFlatAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1000000 : UInt64) ≠ 0
      decide
    · decide
    · decide
    · decide
    · decide
    · change (1000000 : UInt64) ≠ 0
      decide
    · decide
    · decide
  · exfalso
    have hm := acctLookup_mem (mkFlatAccts cap delay) k a ha
    simp only [mkFlatAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hSz165 := hNat.2.1
    have hNatNz := hNat.2.2
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd hSz165 (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))

theorem flat_prefix (cap delay slot : UInt64) (ix : ByteArray) (hIx : ix.size ≤ 64)
    (sg : List Pubkey := wSg) :
    Prefix 11 (mkFlatChain cap delay slot) wFlatMetas sg ix wPid := by
  refine ⟨agaveTxBounds_of_le _ _ _ _ (by decide) hIx fun m0 hm => ?_, by decide⟩
  simp only [wFlatMetas, withdrawVaultMetas, List.map_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [flat_A0, mkBytes_size]
    decide
  · rw [flat_A1, mkBytes_size]
    decide
  · rw [flat_A2]
    decide
  · rw [flat_A3, mkBytes_size]
    decide
  · rw [flat_A4, mkBytes_size]
    decide
  · rw [flat_A5, mkBytes_size]
    decide
  · rw [flat_A6]
    decide
  · rw [flat_A7, mkBytes_size]
    decide
  · rw [flat_A8, mkBytes_size]
    decide
  · rw [flat_A9]
    decide
  · rw [flat_A10]
    decide

theorem flat_K0 : (wFlatMetas[0]'(by decide)).key = wVaultPk := rfl
theorem flat_K1 : (wFlatMetas[1]'(by decide)).key = wRecPk := rfl
theorem flat_K2 : (wFlatMetas[2]'(by decide)).key = wOwnPk := rfl
theorem flat_K3 : (wFlatMetas[3]'(by decide)).key = wDestPk := rfl
theorem flat_K4 : (wFlatMetas[4]'(by decide)).key = wDexPk := rfl
theorem flat_K5 : (wFlatMetas[5]'(by decide)).key = wPflPk := rfl
theorem flat_K6 : (wFlatMetas[6]'(by decide)).key = wAuthPk := rfl
theorem flat_K7 : (wFlatMetas[7]'(by decide)).key = wMintPk := rfl
theorem flat_K8 : (wFlatMetas[8]'(by decide)).key = wDexVaultPk := rfl
theorem flat_K9 : (wFlatMetas[9]'(by decide)).key = splTokenProgId := rfl
theorem flat_K10 : (wFlatMetas[10]'(by decide)).key = wCorePid := rfl

theorem withdrawVaultIx_size (burn : UInt64) : (withdrawVaultIx burn).size = 9 := rfl

theorem withdrawVaultIx_tag (burn : UInt64) : byteArrayRead (withdrawVaultIx burn) 0 = 3 := rfl

theorem withdrawVaultIx_req (burn : UInt64) (hB : burn = 500000 ∨ burn = 100000) :
    ixReq (withdrawVaultIx burn) = burn := by
  rcases hB with rfl | rfl
  all_goals decide

theorem flat_lenM : 11 + 0 ≤ wFlatMetas.length := by decide

theorem flat_base (cap : UInt64) (hCap : cap = 1000000 ∨ cap = 0)
    (burn : UInt64) (hB : burn = 500000 ∨ burn = 100000) :
    VaultWithdrawBase (mkFlatChain cap 0 42) wFlatMetas wSg (withdrawVaultIx burn) wPid
      (Nat.le_trans (Nat.le_add_right 11 0) flat_lenM) := by
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hR := wRecRead
  have hP := mkFlatPflRead cap hCap
  have hReq := withdrawVaultIx_req burn hB
  exact
    { ixLen := by
        rw [withdrawVaultIx_size]
        decide
      signed := List.mem_cons_self
      wrVault := by
        rw [flat_K0]
        decide
      wrRec := by
        rw [flat_K1]
        decide
      wrOwner := by
        rw [flat_K2]
        decide
      vaultOwner := rfl
      vaultSize := mkBytes_size ..
      vaultMagic := hV.1
      vaultPerc := hV.2.1
      vaultDex := hV.2.2.2.2.2.2.1
      vaultPfl := hV.2.2.1
      tokProg := Or.inl rfl
      recOwner := rfl
      recSize := mkBytes_size ..
      recMagic := hR.1
      recVault := hR.2.1
      recHolder := hR.2.2.1
      lockupFit := by
        rw [flat_K0, flat_K1, recOf, flat_A0, flat_A1, hR.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2]
        decide
      lockupDone := by
        rw [flat_K0, flat_K1, recOf, flat_A0, flat_A1, hR.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2]
        change (0 : UInt64) + 0 ≤ 42
        decide
      pflOwner := rfl
      pflSize := mkBytes_size ..
      pflMagic := hP.1
      sameSlotOk := Or.inl hP.2.2.2.2.2
      burnPos := by
        rw [hReq]
        rcases hB with rfl | rfl
        all_goals decide
      pendCover := by
        rw [flat_K0, flat_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.2.2.1, hR.2.2.2.2.2.1, hReq]
        rcases hB with rfl | rfl
        all_goals decide
      totCover := by
        rw [flat_K0, flat_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.1, hR.2.2.2.1]
        decide
      deadKeep := by
        rw [flat_K0, vaultOf, flat_A0, hV.2.2.2.1, hReq]
        rcases hB with rfl | rfl
        all_goals decide
      capFit := by
        rw [flat_K5, pflOf, flat_A5, hP.2.2.2.2.1, hP.2.1]
        rcases hCap with rfl | rfl
        all_goals decide
      liveFit := by
        rw [flat_K0, flat_K5, vaultOf, pflOf, flat_A0, flat_A5, hV.2.2.2.1, hP.2.2.2.2.1, hP.2.1, hReq]
        rcases hCap with rfl | rfl
        · rcases hB with rfl | rfl
          all_goals decide
        · rcases hB with rfl | rfl
          all_goals decide
      capQuotFit := by
        dsimp only
        rw [flat_K0, flat_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.2.1,
          hR.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hReq]
        rcases hB with rfl | rfl
        all_goals decide }

theorem withdrawVaultIx_le64 (burn : UInt64) : (withdrawVaultIx burn).size ≤ 64 := by
  rw [withdrawVaultIx_size]
  decide

theorem withdrawVaultIx_pos (burn : UInt64) : 0 < (withdrawVaultIx burn).size := by
  rw [withdrawVaultIx_size]
  decide

/-- **#248(b) Full-Burn Positive-Payout Settlement (`burn = shares = 500_000`, `pay = 500_000`)**
    directly on REAL `PercolatorVault.dispatch` + REAL `Core.dispatch` + REAL `token2022CpiHandler`
    + REAL SHA-256/Ed25519 off-curve PDAs! -/
theorem withdrawVaultFullBurnPayPosNV_proved : WithdrawVaultFullBurnPayPosNV := by
  have hPref : Prefix 11 (mkFlatChain 1000000 0 42) wFlatMetas wSg (withdrawVaultIx 500000) wPid :=
    flat_prefix 1000000 0 42 (withdrawVaultIx 500000) (withdrawVaultIx_le64 500000)
  have hBase := flat_base 1000000 (Or.inl rfl) 500000 (Or.inl rfl)
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hR := wRecRead
  have hP := mkFlatPflRead 1000000 (Or.inl rfl)
  have hReq : ixReq (withdrawVaultIx 500000) = 500000 := withdrawVaultIx_req 500000 (Or.inl rfl)
  have hPayEq : (500000 : UInt64) =
      vaultWithdrawPayout (mkFlatChain 1000000 0 42) wVaultPk wRecPk wPflPk (withdrawVaultIx 500000) := by
    unfold vaultWithdrawPayout
    rw [vaultOf, recOf, pflOf, flat_A0, flat_A1, flat_A5, hReq,
      hV.2.2.2.1, hV.2.2.2.2.1, hR.2.2.2.1, hP.2.2.2.2.1, hP.2.1]
    decide
  have hLedger : VaultCoreLedger (m := 0) hPref flat_lenM wStack wLinked 500000 :=
    { noReentry := List.not_mem_nil
      directToken := by decide
      tokenProg := rfl
      wrDest := by
        rw [flat_K3]
        decide
      wrDex := by
        rw [flat_K4]
        decide
      wrPfl := by
        rw [flat_K5]
        decide
      wrDexVault := by
        rw [flat_K8]
        decide
      authMax := by
        rw [flat_K6, flat_A6]
        decide
      tokenMax := by
        rw [flat_K9, flat_A9]
        decide
      trailMax := fun k => Fin.elim0 k
      authPda := by
        rw [flat_K0, flat_K6, flat_A0, hV.2.2.2.2.2.2.2.2.1]
        exact wAuthPk_valid.1
      authCurve := by
        rw [flat_K6]
        exact wAuthPk_valid.2
      dexOwner := rfl
      dexNonExec := rfl
      dexSize := mkBytes_size ..
      dexMagic := wDexRead.1
      dexMint := wDexRead.2.2.2.1
      dexVault := wDexRead.2.2.2.2.1
      dexTotalCap := by
        rw [flat_K4, flat_A4, wDexRead.2.2.2.2.2.2]
        decide
      dexBalance := by
        rw [flat_K4, flat_A4, wDexRead.2.2.2.2.2.1]
        decide
      pflNonExec := rfl
      pflDex := hP.2.2.1
      pflOwner := hP.2.2.2.1
      pflCapital := by
        rw [flat_K5, flat_A5, hP.2.2.2.2.1]
        decide
      pflExitGate := Or.inl hP.2.2.2.2.2
      destOwner := mkBytes_readPubkey 32 (by decide) _ (by decide)
      transfer := wSplTransfer (by decide)
      vaultPda := by
        rw [flat_K4, flat_K10, flat_K8, flat_A4, wDexRead.2.1]
        exact wDexVaultPk_valid.1
      vaultCurve := by
        rw [flat_K8]
        exact wDexVaultPk_valid.2
      mktCountEq := by
        rw [flat_K5, flat_A5, hP.2.2.2.2.2]
        decide
      mktLimit := by decide
      collatFresh := collatFresh_of_open flat_lenM
        (by
          rw [flat_K5, flat_A5]
          exact mkBytes_size ..)
        (fun i hi hAct _ => by
          rw [flat_K5, flat_A5] at hAct
          exact absurd (mkFlatPfl_idle 1000000 (Or.inl rfl) i hi) hAct) }
  have hClk : VaultClockReady (mkFlatChain 1000000 0 42) wFlatMetas 0 flat_lenM :=
    VaultClockReady.of_idle flat_lenM
      (by
        rw [flat_K5, flat_A5]
        exact hP.2.2.2.2.2)
      (by
        rw [flat_K5, flat_A5, hP.2.2.2.2.1, hP.2.1]
        decide)
      (fun i => by
        rw [flat_K5, flat_A5]
        exact mkFlatPfl_idleByte 1000000 (Or.inl rfl) i)
  have hFull := poly_full_cpi_settled (mkFlatChain 1000000 0 42) wFlatMetas wSg
    (withdrawVaultIx 500000) wPid 0 flat_lenM hPref (withdrawVaultIx_tag 500000) hBase
    (by
      rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]
      decide)
    (Or.inl (by
      rw [flat_K0, vaultOf, flat_A0]
      exact hV.2.2.2.2.1))
    500000 (by decide) hPayEq
    (by
      rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1])
    (by
      rw [flat_K1, flat_K2, flat_A1, flat_A2]
      decide)
    (flat_funded 1000000 0 42) hLedger wCfg List.mem_cons_self hClk (by decide)
  obtain ⟨hOk, hEff⟩ := withdrawPayEffects_of_fullSettled rfl rfl rfl rfl rfl rfl rfl
    (flat_funded 1000000 0 42) hFull
  rw [hReq] at hEff
  exact ⟨mkFlatChain 1000000 0 42, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk,
    wPflPk, wAuthPk, wMintPk, wDexVaultPk, splTokenProgId, 500000, 500000,
    hR.2.2.2.1.symm, by decide, by decide, by decide, hOk, hEff⟩

theorem flat_localSetup (cap delay slot : UInt64) (ix : ByteArray) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (sg : List Pubkey) :
    LocalTxSetup (mkFlatChain cap delay slot) wFlatMetas sg ix wPid := by
  refine ⟨fun m0 hm => ?_, by decide, hIx, by decide⟩
  simp only [wFlatMetas, withdrawVaultMetas, List.map_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [flat_A0, mkBytes_size]
    decide
  · rw [flat_A1, mkBytes_size]
    decide
  · rw [flat_A2]
    decide
  · rw [flat_A3, mkBytes_size]
    decide
  · rw [flat_A4, mkBytes_size]
    decide
  · rw [flat_A5, mkBytes_size]
    decide
  · rw [flat_A6]
    decide
  · rw [flat_A7, mkBytes_size]
    decide
  · rw [flat_A8, mkBytes_size]
    decide
  · rw [flat_A9]
    decide
  · rw [flat_A10]
    decide

private theorem flatZero_cpiTrace_empty (burn : UInt64) {post : SvmState}
    (hPass : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTx (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx burn) wPid) = .ok () post) :
    post.cpiTrace = [] := by
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hP := mkFlatPflRead 0 (Or.inr rfl)
  have hSetup := flat_localSetup 0 0 42 (withdrawVaultIx burn) (by
    rw [withdrawVaultIx_size]
    decide) wSg
  exact withdrawZero_cpiTrace_empty hSetup (by decide) (withdrawVaultIx_pos burn)
    (withdrawVaultIx_tag burn) hPass (fun a b hQEv hCEv => by
      have hQ := withdrawQuery_basic hQEv
      have hC := withdrawCompute_fields hCEv
      exact hC.2.2
        (by
          rw [hQ.2.2.2.2.1, flat_K5, pflOf, flat_A5]
          exact hP.2.2.2.2.1)
        (by
          rw [hQ.2.2.2.2.2, flat_K5, pflOf, flat_A5]
          exact hP.2.1)
        (by
          rw [hQ.2.2.1, flat_K0, vaultOf, flat_A0]
          exact hV.2.2.2.2.1))

/-- **#248(b) Full-Burn Zero-Payout Settlement (`burn = shares = 500_000`, `pay = 0`, ZERO CPI!)**
    directly on REAL `PercolatorVault.dispatch`: closes & reaps `receipt`, refunds 1M lamports to
    `owner`, debits `vault.totalShares`, performs zero CPI (`post.cpiTrace = []`), and leaves
    all other accounts bit-for-bit untouched. -/
theorem withdrawVaultFullBurnPayZeroNV_proved : WithdrawVaultFullBurnPayZeroNV := by
  have hPref : Prefix 11 (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx 500000) wPid :=
    flat_prefix 0 0 42 (withdrawVaultIx 500000) (withdrawVaultIx_le64 500000)
  have hBase := flat_base 0 (Or.inr rfl) 500000 (Or.inl rfl)
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hR := wRecRead
  have hP := mkFlatPflRead 0 (Or.inr rfl)
  have hReq : ixReq (withdrawVaultIx 500000) = 500000 := withdrawVaultIx_req 500000 (Or.inl rfl)
  have hPay0 : vaultWithdrawPayout (mkFlatChain 0 0 42) wVaultPk wRecPk wPflPk (withdrawVaultIx 500000) = 0 := by
    unfold vaultWithdrawPayout
    rw [vaultOf, recOf, pflOf, flat_A0, flat_A1, flat_A5, hReq,
      hV.2.2.2.1, hV.2.2.2.2.1, hR.2.2.2.1, hP.2.2.2.2.1, hP.2.1]
    decide
  have hClk : VaultClockReady (mkFlatChain 0 0 42) wFlatMetas 0 flat_lenM :=
    VaultClockReady.of_idle flat_lenM
      (by
        rw [flat_K5, flat_A5]
        exact hP.2.2.2.2.2)
      (by
        rw [flat_K5, flat_A5, hP.2.2.2.2.1, hP.2.1]
        decide)
      (fun i => by
        rw [flat_K5, flat_A5]
        exact mkFlatPfl_idleByte 0 (Or.inr rfl) i)
  have hFull0 := poly_full_zero_settled (mkFlatChain 0 0 42) wFlatMetas wSg
    (withdrawVaultIx 500000) wPid 0 flat_lenM hPref (withdrawVaultIx_tag 500000) hBase
    (by
      rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]
      decide)
    (Or.inl (by
      rw [flat_K0, vaultOf, flat_A0]
      exact hV.2.2.2.2.1))
    (by rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]) hPay0
    (by
      rw [flat_K1, flat_K2, flat_A1, flat_A2]
      decide)
    (flat_funded 0 0 42) hClk (by decide)
  obtain ⟨hOk, hEff⟩ := withdrawZeroEffects_of_fullZero rfl rfl rfl (flat_funded 0 0 42) hFull0
  rw [hReq] at hEff
  obtain ⟨post, hPass⟩ := step_ok_of_succeeded hOk
  exact ⟨mkFlatChain 0 0 42, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk,
    wAuthPk, wMintPk, wDexVaultPk, splTokenProgId, 500000, post, hR.2.2.2.1.symm, by decide,
    by decide, hPass, flatZero_cpiTrace_empty 500000 hPass, hOk, hEff⟩

/-- **#248(b) Partial-Burn Zero-Payout Settlement (`burn = 100_000 < 500_000`, `pay = 0`, ZERO CPI!)**
    directly on REAL `PercolatorVault.dispatch`: debits shares cleanly with zero CPI
    (`post.cpiTrace = []`) while preserving `owner` and every non-target account. -/
theorem withdrawVaultPartialPayZeroNV_proved : WithdrawVaultPartialPayZeroNV := by
  have hPref : Prefix 11 (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx 100000) wPid :=
    flat_prefix 0 0 42 (withdrawVaultIx 100000) (withdrawVaultIx_le64 100000)
  have hBase := flat_base 0 (Or.inr rfl) 100000 (Or.inr rfl)
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hR := wRecRead
  have hP := mkFlatPflRead 0 (Or.inr rfl)
  have hReq : ixReq (withdrawVaultIx 100000) = 100000 := withdrawVaultIx_req 100000 (Or.inr rfl)
  have hClk : VaultClockReady (mkFlatChain 0 0 42) wFlatMetas 0 flat_lenM :=
    VaultClockReady.of_idle flat_lenM
      (by
        rw [flat_K5, flat_A5]
        exact hP.2.2.2.2.2)
      (by
        rw [flat_K5, flat_A5, hP.2.2.2.2.1, hP.2.1]
        decide)
      (fun i => by
        rw [flat_K5, flat_A5]
        exact mkFlatPfl_idleByte 0 (Or.inr rfl) i)
  obtain ⟨hOk, hEff⟩ := poly_partial_zero_effects (mkFlatChain 0 0 42) wFlatMetas wSg
    (withdrawVaultIx 100000) wPid 0 flat_lenM hPref (withdrawVaultIx_tag 100000) hBase
    (by
      rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]
      decide)
    (Or.inl (by
      rw [flat_K0, vaultOf, flat_A0]
      exact hV.2.2.2.2.1))
    (owner := wOwnPk) rfl rfl (by decide) (by decide) (by decide)
    (by
      rw [flat_K0]
      decide)
    (by
      rw [flat_K1]
      decide)
    (by
      rw [flat_K0, flat_A0]
      decide)
    (by
      rw [flat_K1, flat_A1]
      decide)
    (by
      rw [flat_K0, flat_A0]
      exact mkBytes_size ..)
    (by
      rw [flat_K1, flat_A1]
      exact mkBytes_size ..)
    (flat_funded 0 0 42) hClk (fun v res fs1 fs2 hEv => by
      have hEv' := (Query.CpiUpdate2.eval_ok (withdrawAction (UInt64.ofNat wFlatMetas.length))
        (Query.inputs (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx 100000) wPid
          (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 0) flat_lenM)))
        (mkFlatChain 0 0 42).slot v res fs1 fs2).mp hEv
      have hQ := withdrawQuery_basic hEv'.2.1
      have hC := withdrawCompute_fields hEv'.2.2.1
      refine ⟨?_, hC.2.2
        (by
          rw [hQ.2.2.2.2.1, flat_K5, pflOf, flat_A5]
          exact hP.2.2.2.2.1)
        (by
          rw [hQ.2.2.2.2.2, flat_K5, pflOf, flat_A5]
          exact hP.2.1)
        (by
          rw [hQ.2.2.1, flat_K0, vaultOf, flat_A0]
          exact hV.2.2.2.2.1)⟩
      rw [hC.2.1, hQ.1, hQ.2.2.2.1, flat_K1, recOf, flat_A1, hR.2.2.2.1, hReq]
      decide)
  rw [hReq] at hEff
  obtain ⟨post, hPass⟩ := step_ok_of_succeeded hOk
  exact ⟨mkFlatChain 0 0 42, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk,
    wAuthPk, wMintPk, wDexVaultPk, splTokenProgId, 100000, post, by decide,
    by
      rw [readReceipt_eq_recOf_shares, recOf, flat_A1, hR.2.2.2.1]
      decide,
    hPass, flatZero_cpiTrace_empty 100000 hPass, hOk, hEff⟩

/-- Paired NV witness for Op 3 rejection (`WithdrawVaultRejectsUnauthorizedOrUnmaturedNV`):
    on `mkFlatChain 0 0 42`, unsigned (`sg = []`) rejects BEFORE CPI (`cpiTrace = []`) while
    signed (`sg = [wOwnPk]`) succeeds! -/
theorem withdrawVaultRejectsUnauthorizedOrUnmaturedNV_proved :
    WithdrawVaultRejectsUnauthorizedOrUnmaturedNV := by
  have hPrefSg : Prefix 11 (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx 500000) wPid :=
    flat_prefix 0 0 42 (withdrawVaultIx 500000) (withdrawVaultIx_le64 500000) wSg
  have hIxPkt : (withdrawVaultIx 500000).size ≤ PACKET_DATA_SIZE := by
    rw [withdrawVaultIx_size]
    decide
  have hSetupSg : LocalTxSetup (mkFlatChain 0 0 42) wFlatMetas wSg (withdrawVaultIx 500000) wPid :=
    flat_localSetup 0 0 42 (withdrawVaultIx 500000) hIxPkt wSg
  have hSetupNo : LocalTxSetup (mkFlatChain 0 0 42) wFlatMetas [] (withdrawVaultIx 500000) wPid :=
    flat_localSetup 0 0 42 (withdrawVaultIx 500000) hIxPkt []
  obtain ⟨⟨e, t, hErr, hTr⟩, hOkF, hAcctsF⟩ :=
    withdrawVaultRejectsUnauthorizedOrUnmatured_proved (mkFlatChain 0 0 42) wPid
      ⟨wVaultPk, true⟩ ⟨wRecPk, true⟩ ⟨wOwnPk, true⟩ ⟨wDestPk, true⟩ ⟨wDexPk, true⟩
      ⟨wPflPk, true⟩ ⟨wAuthPk, false⟩ ⟨wMintPk, false⟩ ⟨wDexVaultPk, true⟩
      ⟨splTokenProgId, false⟩ ⟨wCorePid, false⟩ [] [] (withdrawVaultIx 500000) defaultCpiHandler hSetupNo
      (withdrawVaultIx_pos 500000) (withdrawVaultIx_tag 500000) (Or.inl (by simp))
  have hOkSg : vaultOk (mkFlatChain 0 0 42) wPid wFlatMetas wSg (withdrawVaultIx 500000) = true := by
    have hBase := flat_base 0 (Or.inr rfl) 500000 (Or.inl rfl)
    have hV := mkVaultRead 0 (Or.inl rfl)
    have hR := wRecRead
    have hP := mkFlatPflRead 0 (Or.inr rfl)
    have hReq : ixReq (withdrawVaultIx 500000) = 500000 := withdrawVaultIx_req 500000 (Or.inl rfl)
    have hPay0 : vaultWithdrawPayout (mkFlatChain 0 0 42) wVaultPk wRecPk wPflPk (withdrawVaultIx 500000) = 0 := by
      unfold vaultWithdrawPayout
      rw [vaultOf, recOf, pflOf, flat_A0, flat_A1, flat_A5, hReq,
        hV.2.2.2.1, hV.2.2.2.2.1, hR.2.2.2.1, hP.2.2.2.2.1, hP.2.1]
      decide
    have hClk : VaultClockReady (mkFlatChain 0 0 42) wFlatMetas 0 flat_lenM :=
      VaultClockReady.of_idle flat_lenM
        (by
          rw [flat_K5, flat_A5]
          exact hP.2.2.2.2.2)
        (by
          rw [flat_K5, flat_A5, hP.2.2.2.2.1, hP.2.1]
          decide)
        (fun i => by
          rw [flat_K5, flat_A5]
          exact mkFlatPfl_idleByte 0 (Or.inr rfl) i)
    exact (poly_full_zero_settled (mkFlatChain 0 0 42) wFlatMetas wSg
      (withdrawVaultIx 500000) wPid 0 flat_lenM hPrefSg (withdrawVaultIx_tag 500000) hBase
      (by
        rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]
        decide)
      (Or.inl (by
        rw [flat_K0, vaultOf, flat_A0]
        exact hV.2.2.2.2.1))
      (by rw [flat_K1, recOf, flat_A1, hReq, hR.2.2.2.1]) hPay0
      (by
        rw [flat_K1, flat_K2, flat_A1, flat_A2]
        decide)
      (flat_funded 0 0 42) hClk (by decide)).1
  obtain ⟨post, hPass⟩ := step_ok_of_succeeded hOkSg
  have hMsEq : wFlatMetas = withdrawVaultMetas wVaultPk wRecPk wOwnPk wDestPk wDexPk wPflPk wAuthPk
      wMintPk wDexVaultPk splTokenProgId wCorePid := rfl
  rw [hMsEq] at hSetupNo hSetupSg hPass
  have hPassW : vaultDispatchWith (mkFlatChain 0 0 42) wPid
      (withdrawVaultMetas wVaultPk wRecPk wOwnPk wDestPk wDexPk wPflPk wAuthPk
        wMintPk wDexVaultPk splTokenProgId wCorePid)
      wSg (withdrawVaultIx 500000) defaultCpiHandler = .ok () post := by
    unfold vaultDispatchWith
    rw [serializeTx_with_default]
    exact hPass
  exact ⟨mkFlatChain 0 0 42, wPid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk, wAuthPk,
    wMintPk, wDexVaultPk, splTokenProgId, wCorePid, 500000, defaultCpiHandler, e, t, post,
    hSetupNo, hSetupSg, withdrawVaultIx_pos 500000, withdrawVaultIx_tag 500000,
    by decide, hErr, hTr, hOkF, hAcctsF, hPassW⟩

end Percolator.Vault.Proofs.Witness248

