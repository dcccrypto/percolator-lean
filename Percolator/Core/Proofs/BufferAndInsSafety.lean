import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.VaultPayoutsFwd
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.BufferAndInsSafety

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the 4 remaining
`Percolator.Core.VaultOps` opcodes — with ZERO shadow `VerifiedCpiHandler2` handlers:
- Op 9 (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- Op 24 (`IxOp.depositBuffer`, `VaultOps.handleDepositBuffer`)
- Op 25 (`IxOp.withdrawBuffer`, `VaultOps.handleWithdrawBuffer`)
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Reuses `AbstractVaultSpecsCollateral` (`handleWithdrawInsurance_gen`, `handleDepositBuffer_gen_noWrap`,
`handleWithdrawBuffer_gen`, `handleClaimReward_complete`), `PromiseCoreDebitFwd` (`reaches_transfer`),
`PromiseCoreFlatWithdrawFwd`, `SplTokenSpecs.mirrorExecTransferChecked_base`, and `Core.Abi.BufferAndIns`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (dexSolvent amountIx depositBufferHandler depositHandler VaultSlot
  withdrawInsuranceHandler withdrawBufferHandler claimRewardHandler payoutHandler)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)

/-! ### 1. Shared Dispatch, Solvency & Tightened SPL Delegate Authority Helpers -/

private theorem dispatch_op9_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawInsurance ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

theorem dispatch_op24_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositBuffer) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositBuffer ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

private theorem dispatch_op25_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawBuffer) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawBuffer ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

theorem dispatch_op21_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.claimReward) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleClaimReward ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

theorem coreOk_of_dispatch_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    coreOk c pid ms sg ix = true := by
  unfold coreOk Contract.succeeded
  rw [h]

private theorem coreOk_exists_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hOk : coreOk c pid ms sg ix = true) :
    ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded at hOk
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [hR] at hOk
    cases hOk
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩

private theorem reject_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hFail : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  cases hRes : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hRes (hFail post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hRes], by simp [runCore, executeChainTxn, hRes]⟩

private theorem vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem serializeTx_eq_withCpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    serializeTx c ms sg ix pid = serializeTxWithCpi c ms sg ix pid defaultCpiHandler :=
  rfl

private theorem withFrame_empty_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem dexSolvent_sub_insurance {d : Dex} {amt : UInt64}
    (hI : amt ≤ d.totalInsurance) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hI, UInt64.toNat_sub_of_le _ _ hV]
  have hIN := UInt64.le_iff_toNat_le.mp hI
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

private theorem dexSolvent_add_buffer {d : Dex} {amt : UInt64}
    (hB : d.totalBuffer.toNat + amt.toNat < 2 ^ 64) (hV : d.vaultBalance.toNat + amt.toNat < 2 ^ 64)
    (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hB, u64_add_toNat_noWrap hV]
  omega

private theorem dexSolvent_sub_buffer {d : Dex} {amt : UInt64}
    (hB : amt ≤ d.totalBuffer) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hB, UInt64.toNat_sub_of_le _ _ hV]
  have hBN := UInt64.le_iff_toNat_le.mp hB
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

private theorem dexSolvent_sub_rewards {d : Dex} {amt : UInt64}
    (hR : amt ≤ d.totalRewards) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hV]
  have hRN := UInt64.le_iff_toNat_le.mp hR
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

/-! ### 2. Concise Pre-CPI Peel Helpers (Bounds, Tight Auth & Reject Facts) -/

private theorem op9_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ m0.insuranceAuth ≠ Pubkey.zero ∧ m0.insuranceAuth = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.insurance ∧ amt ≤ d0.totalInsurance := by
  have hH : runVault7 withdrawInsuranceHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← handleWithdrawInsurance, ← dispatch_op9_eq S hPos hOp]
    exact hRun
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, hNon, hAuth, hPosAmt, hFund, hLeD, _⟩ :=
    peel_payoutHandler S.bounds Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
      false false (by decide) (by decide) (by decide) hH
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPosAmt hFund hLeD
  exact ⟨b, auth.signer, hNon, hAuth, hPosAmt, hFund, UInt64.le_iff_toNat_le.mpr hLeD⟩

private theorem op25_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawBuffer)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ m0.bufferAuth ≠ Pubkey.zero ∧ m0.bufferAuth = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.buffer ∧ amt ≤ d0.totalBuffer := by
  have hH : runVault7 withdrawBufferHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← handleWithdrawBuffer, ← dispatch_op25_eq S hPos hOp]
    exact hRun
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, hNon, hAuth, hPosAmt, hFund, hLeD, _⟩ :=
    peel_payoutHandler S.bounds Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
      false false (by decide) (by decide) (by decide) hH
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPosAmt hFund hLeD
  exact ⟨b, auth.signer, hNon, hAuth, hPosAmt, hFund, UInt64.le_iff_toNat_le.mpr hLeD⟩

private theorem op21_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.claimReward)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      let amt := if byteArrayReadU64 ix 1 == 0 then m0.rewardAccrued else byteArrayReadU64 ix 1
      b.key 2 ∈ sg ∧ m0.rewardRecipient ≠ Pubkey.zero ∧ m0.rewardRecipient = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.rewardAccrued ∧ amt ≤ d0.totalRewards := by
  have hH : runReward7 claimRewardHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← handleClaimReward, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, hNon, hAuth, hPosAmt, hFund, hLeD, _⟩ :=
    peel_payoutHandler S.bounds Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff
      true true (by decide) (by decide) (by decide) hH
  simp only [Bool.true_and] at hPosAmt hFund hLeD
  exact ⟨b, auth.signer, hNon, hAuth, hPosAmt, hFund, UInt64.le_iff_toNat_le.mpr hLeD⟩

private theorem op24_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.depositBuffer)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      b.key 2 ∈ sg ∧ (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      0 < amt ∧
      (b.key 6 = splTokenProgId →
        ((b.acct 3).splOwner = b.key 2 ∧
            ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
          ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
            amt ≤ (b.acct 3).splDelegatedAmount)) ∧
      (VaultLive c ms → pid ≠ splToken2022ProgId → d0.totalBuffer.toNat + amt.toNat < 2 ^ 64) := by
  have hRunD := hRun
  rw [dispatch_op24_eq S hPos hOp] at hRunD
  have hH : runVault7 depositBufferHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := hRunD
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, _, a, _, auth, _, hSt, hPosAmt, _, hTbOv, _,
    hs0, hSt1, hSt2, hSt3, hCpiS, _, _, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler S.bounds Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
      Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) hH
  have hFw := cash_fw_of_stores nd d a (by decide) (by decide) hs0 hSt1 hSt2 hSt3
  exact ⟨b, auth.signer, hSt rfl, hPosAmt,
    fun hTok => cash_spl_auth_of_xfer nd hTok hFw hCpiS hSpLo hSpHi hXfer,
    fun _ _ => hTbOv⟩

/-! ### 3. The 8 User-Facing Promises (Ops 9, 24, 25, 21) -/

theorem withdrawInsuranceBooksAndAuth_proved : WithdrawInsuranceBooksAndAuth := by
  refine ⟨?_, withdrawInsurance_splV1_iff, withdrawInsurance_splDyn2022_iff⟩
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op9_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, hPost⟩ :=
    handleWithdrawInsurance_gen S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op9_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨insAuth, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: insAuth :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr hLeV
  refine ⟨dex, mkt, insAuth, destTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, hRdM.symm ▸ hFund⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_sub_insurance hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead,
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvLe, hvAmt, _, _⟩ := hS.srcCommit
      obtain ⟨dst', hdstFound, _, _, _, _, _, _, hdstOv, hdstAmt, _, _⟩ := hS.dstCommit
      refine ⟨trivial, ⟨⟨v', hvFound, hvLe, hvAmt⟩, ⟨dst', hdstFound, hdstOv, hdstAmt⟩⟩,
        fun k a h0 h1 hv hd hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hv hd).1 a hk⟩

theorem withdrawInsuranceRejectsUnauthorized_proved : WithdrawInsuranceRejectsUnauthorized := by
  intro c pid dex mkt insAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op9_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = insAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem depositBufferBooksAndSolvency_proved : DepositBufferBooksAndSolvency := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op24_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hPosAmt, hLink, hStatus, _, hPre, hPost, hBufOv, hVbOv⟩ :=
    handleDepositBuffer_gen_noWrap S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, hTightAuth, hTotBufOv⟩ := op24_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨depositor, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hTotBufOv' := hTotBufOv hLive hNe22
  refine ⟨dex, mkt, depositor, srcTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hStatus, hBufOv⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hTotBufOv', hVbOv,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_add_buffer hTotBufOv' hVbOv hSol,
    hExec ▸ hmFound, hmRead,
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨src', hsrcFound, _, _, _, _, _, _, hsrcLe, hsrcAmt, _, _⟩ := hS.srcCommit
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvOv, hvAmt, _, _⟩ := hS.dstCommit
      refine ⟨hTightAuth hTok, ⟨⟨src', hsrcFound, hsrcLe, hsrcAmt⟩, ⟨v', hvFound, hvOv, hvAmt⟩⟩,
        fun k a h0 h1 hs hv hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hs hv).1 a hk⟩

theorem depositBufferRejectsUnsigned_proved : DepositBufferRejectsUnsigned := by
  intro c pid dex mkt depositor srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hStatus, hPosAmt, _, _⟩ := op24_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = depositor.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig
  rw [hA1] at hStatus
  rcases hBad with hNoSig | ⟨hNeAct, hNeWd⟩ | ⟨_, hAmt0⟩
  · exact hNoSig hSig
  · exact hStatus.elim hNeAct hNeWd
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt

theorem withdrawBufferBooksAndAuth_proved : WithdrawBufferBooksAndAuth := by
  refine ⟨?_, withdrawBuffer_splV1_iff, withdrawBuffer_splDyn2022_iff⟩
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op25_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, hPost⟩ :=
    handleWithdrawBuffer_gen S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op25_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨bufAuth, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: bufAuth :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr hLeV
  refine ⟨dex, mkt, bufAuth, destTok, mint, vault, tok, rest, d', m', rfl,
    hPosAmt, ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, hRdM.symm ▸ hFund⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_sub_buffer hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead,
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvLe, hvAmt, _, _⟩ := hS.srcCommit
      obtain ⟨dst', hdstFound, _, _, _, _, _, _, hdstOv, hdstAmt, _, _⟩ := hS.dstCommit
      refine ⟨trivial, ⟨⟨v', hvFound, hvLe, hvAmt⟩, ⟨dst', hdstFound, hdstOv, hdstAmt⟩⟩,
        fun k a h0 h1 hv hd hk => ?_⟩
      exact (other_slots b (vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hv hd).1 a hk⟩

theorem withdrawBufferRejectsUnauthorized_proved : WithdrawBufferRejectsUnauthorized := by
  intro c pid dex mkt bufAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op25_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = bufAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

theorem claimRewardBooksAndAuth_proved : ClaimRewardBooksAndAuth := by
  refine ⟨?_, claimReward_splV1_iff, claimReward_splDyn2022_iff⟩
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, ⟨hPost, hSplPost⟩⟩ :=
    handleClaimReward_complete S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op21_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨rewAuth, _ | ⟨mint, _ | ⟨vault, _ | ⟨destTok, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : (if byteArrayReadU64 ix 1 == 0 then
      (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) ≤
      (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr (hRdM.symm ▸ hLeV)
  have hdRead' : Dex.readBytes d'.data =
      { Dex.readBytes (c.acctOrEmpty dex.key).data with
        vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1),
        totalRewards := (Dex.readBytes (c.acctOrEmpty dex.key).data).totalRewards -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    rw [hRdM]
    exact hdRead
  have hmRead' : Market.readBytes m'.data =
      { Market.readBytes (c.acctOrEmpty mkt.key).data with
        rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    have h1 : Market.readBytes m'.data =
        { Market.readBytes (c.acctOrEmpty mkt.key).data with
          rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
            (if byteArrayReadU64 ix 1 == 0 then
              (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1) } := hmRead
    rw [← hRdM] at h1
    exact h1
  refine ⟨dex, mkt, rewAuth, destTok, mint, vault, tok, rest, d', m', rfl, ?_⟩
  dsimp only
  refine ⟨hRdM.symm ▸ hPosAmt,
    ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, hRdM.symm ▸ hFund⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead',
    fun hSol => by
      rw [hdRead']
      exact dexSolvent_sub_rewards hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead',
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hV := hSplPost hTok
      exact ⟨trivial, ⟨hRdM.symm ▸ hV.debit, hRdM.symm ▸ hV.credit⟩, hV.untouched⟩⟩

theorem claimRewardRejectsUnauthorized_proved : ClaimRewardRejectsUnauthorized := by
  intro c pid dex mkt rewAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op21_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = rewAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hPosAmt hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

end Percolator.Core.Proofs
