import Percolator.Vault.Audit.VaultAll
import Percolator.Vault.Proofs.Vault
import Percolator.Vault.Proofs.VaultCpi
import Percolator.Vault.Proofs.VaultWitness248
import Percolator.Vault.Proofs.VaultWitnessMatured
import Percolator.Vault.Proofs.VaultWitnessOpen
import Percolator.Vault.Proofs.VaultSpotEquityNV
import Percolator.Vault.Abi.Vault

/-!
# Percolator.Vault.Proofs.VaultWitnessOp29

Paired concrete outer-existential (`∃`) non-vacuity witnesses for Op 9
(`SettleMaturedWithdrawVault`) and Op 2 (`DepositVault`), plus master Half 2a bundle
`vaultCpi2a_complete : VaultCpi2aPromises`, combined bundle `vault_all_complete : VaultAllPromises`,
and full namespace hygiene/axiom audit over `Percolator.Vault.Proofs.`.
-/
namespace Percolator.Vault.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract.StrictInput
open Percolator.Verify.PromiseVaultPayFwd Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator Percolator.PercolatorVault
open Percolator.Vault.Audit Percolator.Vault.Abi
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.Witness248
open Percolator.Vault.Proofs.SpotEquityNV

/-! ### 4. Paired Op 3 / Op 9 / Op 2 Non-Vacuity Witnesses & Half 2a Bundle -/

private theorem poly_full_zero_step (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm sg ix pid) (tag : byteArrayRead ix 0 = 3)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelay0 : (vaultOf c (wm[0]'(by omega)).key).delay = 0)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hPay0 : vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix = 0)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (funded : LedgerFunds c) (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    ∃ post, vaultDispatchWith c pid wm sg ix defaultCpiHandler = .ok () post :=
  Witness248.step_ok_of_succeeded
    (withdrawVault_full_zero_settled (m := m) S hLenM tag
      (vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe (Or.inl hDelay0))
      hFull hPay0 hLamFit funded clkReady hPidTok).1

private theorem withdrawVaultSafetyAndExitGateNV_helper :
    ∃ post, vaultDispatchWith (mkFlatChain 0 0 42) wPid openWMetas0 wSg
      (withdrawVaultIx 500000) defaultCpiHandler = .ok () post := by
  have hLen0 : 11 + 0 ≤ openWMetas0.length := by decide
  have hPref : Prefix 11 (mkFlatChain 0 0 42) openWMetas0 wSg (withdrawVaultIx 500000) wPid := by
    refine ⟨agaveTxBounds_of_le (mkFlatChain 0 0 42) openWMetas0 wSg (withdrawVaultIx 500000)
      (by decide) (withdrawVaultIx_le64 500000) (fun m0 hm => ?_), by decide⟩
    simp only [openWMetas0, withdrawVaultMetas, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (ChainAcct.mk wMktPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 1856
      decide
    · change (ChainAcct.mk wAmmPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 1856
      decide
    · change (ChainAcct.mk wFeedPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 1856
      decide
  have hV := mkVaultRead 0 (Or.inl rfl)
  have hR := wRecRead
  have hP := mkFlatPflRead 0 (Or.inr rfl)
  have hReq : ixReq (withdrawVaultIx 500000) = 500000 := withdrawVaultIx_req 500000 (Or.inl rfl)
  have hBase : VaultWithdrawBase (mkFlatChain 0 0 42) openWMetas0 wSg (withdrawVaultIx 500000) wPid
      (Nat.le_trans (Nat.le_add_right 11 0) hLen0) :=
    { ixLen := by
        rw [withdrawVaultIx_size]
        decide
      signed := List.mem_cons_self
      wrVault := by
        rw [openW_K0]
        decide
      wrRec := by
        rw [openW_K1]
        decide
      wrOwner := by
        rw [openW_K2]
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
        rw [openW_K0, openW_K1, recOf, flat_A0, flat_A1, hR.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2]
        decide
      lockupDone := by
        rw [openW_K0, openW_K1, recOf, flat_A0, flat_A1, hR.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2]
        change (0 : UInt64) + 0 ≤ 42
        decide
      pflOwner := rfl
      pflSize := mkBytes_size ..
      pflMagic := hP.1
      sameSlotOk := Or.inl hP.2.2.2.2.2
      burnPos := by
        rw [hReq]
        decide
      pendCover := by
        rw [openW_K0, openW_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.2.2.1, hR.2.2.2.2.2.1, hReq]
        decide
      totCover := by
        rw [openW_K0, openW_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.1, hR.2.2.2.1]
        decide
      deadKeep := by
        rw [openW_K0, vaultOf, flat_A0, hV.2.2.2.1, hReq]
        decide
      capFit := by
        rw [openW_K5, pflOf, flat_A5, hP.2.2.2.2.1, hP.2.1]
        decide
      liveFit := by
        rw [openW_K0, openW_K5, vaultOf, pflOf, flat_A0, flat_A5, hV.2.2.2.1, hP.2.2.2.2.1, hP.2.1, hReq]
        decide
      capQuotFit := by
        dsimp only
        rw [openW_K0, openW_K1, vaultOf, recOf, flat_A0, flat_A1, hV.2.2.2.2.1, hR.2.2.2.1, hReq,
          hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2]
        decide }
  have hPay0 : vaultWithdrawPayout (mkFlatChain 0 0 42) wVaultPk wRecPk wPflPk (withdrawVaultIx 500000) = 0 := by
    unfold vaultWithdrawPayout
    rw [vaultOf, recOf, pflOf, flat_A0, flat_A1, flat_A5, hReq,
      hV.2.2.2.1, hV.2.2.2.2.1, hR.2.2.2.1, hP.2.2.2.2.1, hP.2.1]
    decide
  have hClk : VaultClockReady (mkFlatChain 0 0 42) openWMetas0 0 hLen0 :=
    VaultClockReady.of_idle hLen0
      (by
        rw [openW_K5, flat_A5]
        exact hP.2.2.2.2.2)
      (by
        rw [openW_K5, flat_A5, hP.2.2.2.2.1, hP.2.1]
        decide)
      (fun i => by
        rw [openW_K5, flat_A5]
        exact mkFlatPfl_idleByte 0 (Or.inr rfl) i)
  exact poly_full_zero_step (mkFlatChain 0 0 42) openWMetas0 wSg (withdrawVaultIx 500000) wPid 0 hLen0
    hPref (withdrawVaultIx_tag 500000) hBase
    (by
      rw [openW_K1, recOf, flat_A1, hReq, hR.2.2.2.1]
      decide)
    (by
      rw [openW_K0, vaultOf, flat_A0]
      exact hV.2.2.2.2.1)
    (by rw [openW_K1, recOf, flat_A1, hReq, hR.2.2.2.1]) hPay0
    (by
      rw [openW_K1, openW_K2, flat_A1, flat_A2]
      decide)
    (flat_funded 0 0 42) hClk (by decide)

theorem withdrawVaultSafetyAndExitGateNV_proved : WithdrawVaultSafetyAndExitGateNV := by
  obtain ⟨post, hOk⟩ := withdrawVaultSafetyAndExitGateNV_helper
  have hSetup : LocalTxSetup (mkFlatChain 0 0 42) openWMetas0 wSg (withdrawVaultIx 500000) wPid := by
    refine ⟨fun m0 hm => ?_, by decide, by decide, by decide⟩
    simp only [openWMetas0, withdrawVaultMetas, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · change (ChainAcct.mk wMktPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 10485760
      decide
    · change (ChainAcct.mk wAmmPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 10485760
      decide
    · change (ChainAcct.mk wFeedPk Pubkey.zero 0 ByteArray.empty false).data.size ≤ 10485760
      decide
  exact ⟨mkFlatChain 0 0 42, wPid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk, wAuthPk,
    wMintPk, wDexVaultPk, splTokenProgId, wCorePid, wMktPk, wAmmPk, wFeedPk, 500000,
    defaultCpiHandler, post, hSetup, withdrawVaultIx_pos 500000, withdrawVaultIx_tag 500000,
    by decide, hOk⟩

/-! ### 1. Op 9 (`SettleMaturedWithdrawVault`) Concrete NV Witnesses -/

private theorem witSettle_ok :
    ∃ post, vaultDispatchWith (settleMaturedChain 42) pvPid flatWMetas []
      settleMaturedIx acceptMatcherCpi = .ok () post :=
  let ⟨post, hOk, _⟩ := witOp9_ok
  ⟨post, hOk⟩

private theorem witSettleSetup (slot : UInt64) (hSlot : slot = 41 ∨ slot = 42) :
    LocalTxSetup (settleMaturedChain slot) flatWMetas [] settleMaturedIx pvPid := by
  rcases hSlot with rfl | rfl
  all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem settleMaturedWithdrawGuardNV_proved : SettleMaturedWithdrawGuardNV := by
  obtain ⟨post, hOk⟩ := witSettle_ok
  exact ⟨settleMaturedChain 42, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, pvDestTokKey, pvDexKey,
    pvPflKey, pvAuthKey, pvMintKey, pvDexVaultKey, splTokenProgId, pvPercKey,
    acceptMatcherCpi, post, witSettleSetup 42 (Or.inr rfl), by decide, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, hOk⟩

theorem settleMaturedWithdrawRejectsPrematureOrSpoofedNV_proved :
    SettleMaturedWithdrawRejectsPrematureOrSpoofedNV := by
  obtain ⟨post, hGood⟩ := witSettle_ok
  have hPrem : (settleMaturedChain 41).slot <
      (readReceipt ((settleMaturedChain 41).acctOrEmpty pvRecKey).data).withdrawUnlockSlot := by
    decide +kernel
  have hMat : (readReceipt ((settleMaturedChain 42).acctOrEmpty pvRecKey).data).withdrawUnlockSlot ≤
      (settleMaturedChain 42).slot := by
    decide +kernel
  obtain ⟨⟨e, t, hErr, hTrace⟩, hDefF, hDefAccts⟩ :=
    settleMaturedWithdrawRejectsPrematureOrSpoofed_proved (settleMaturedChain 41) pvPid
      ⟨pvVaultKey, true⟩ ⟨pvRecKey, true⟩ ⟨pvOwnerKey, true⟩ ⟨pvDestTokKey, true⟩
      ⟨pvDexKey, true⟩ ⟨pvPflKey, true⟩ ⟨pvAuthKey, false⟩ ⟨pvMintKey, false⟩
      ⟨pvDexVaultKey, true⟩ ⟨splTokenProgId, false⟩ ⟨pvPercKey, false⟩ [] [] settleMaturedIx
      acceptMatcherCpi (witSettleSetup 41 (Or.inl rfl)) (by decide) rfl (Or.inr (Or.inl hPrem))
  exact ⟨settleMaturedChain 41, settleMaturedChain 42, pvPid, pvVaultKey, pvRecKey, pvOwnerKey,
    pvDestTokKey, pvDexKey, pvPflKey, pvAuthKey, pvMintKey, pvDexVaultKey, splTokenProgId,
    pvPercKey, acceptMatcherCpi, e, t, post,
    witSettleSetup 41 (Or.inl rfl), witSettleSetup 42 (Or.inr rfl),
    by decide, rfl, hPrem, hMat, hErr, hTrace, hDefF, hDefAccts, hGood⟩

/-! ### 2. Op 2 (`DepositVault`) Concrete NV Witnesses -/

private theorem witDeposit_ok :
    ∃ post, vaultDispatchWith depositHappyChain pvPid depTestMetas [pvOwnerKey]
      (depositVaultIx 200_000) acceptMatcherCpi = .ok () post :=
  witOp2_ok

private theorem witDepositSetup (sg : List Pubkey) :
    LocalTxSetup depositHappyChain depTestMetas sg (depositVaultIx 200_000) pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem depositVaultSafetyAndAuthNV_proved : DepositVaultSafetyAndAuthNV := by
  obtain ⟨post, hOk⟩ := witDeposit_ok
  exact ⟨depositHappyChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, pvDestTokKey, pvDexKey,
    pvPflKey, pvMintKey, pvDexVaultKey, splTokenProgId, pvPercKey, 200_000,
    acceptMatcherCpi, post, witDepositSetup [pvOwnerKey], by decide, rfl, by decide, hOk⟩

theorem depositVaultRejectsUnsignedOrZeroNV_proved : DepositVaultRejectsUnsignedOrZeroNV := by
  obtain ⟨post, hGood⟩ := witDeposit_ok
  obtain ⟨⟨e, hErr⟩, hDefF, hDefAccts⟩ :=
    depositVaultRejectsUnsignedOrZero_proved depositHappyChain pvPid
      ⟨pvVaultKey, true⟩ ⟨pvRecKey, true⟩ ⟨pvOwnerKey, false⟩ ⟨pvDestTokKey, true⟩
      ⟨pvDexKey, true⟩ ⟨pvPflKey, true⟩ ⟨pvMintKey, false⟩ ⟨pvDexVaultKey, true⟩
      ⟨splTokenProgId, false⟩ ⟨pvPercKey, false⟩ [] [] (depositVaultIx 200_000)
      acceptMatcherCpi (witDepositSetup []) (by decide) rfl (Or.inl (by simp))
  exact ⟨depositHappyChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, pvDestTokKey, pvDexKey,
    pvPflKey, pvMintKey, pvDexVaultKey, splTokenProgId, pvPercKey, 200_000,
    acceptMatcherCpi, e, post, witDepositSetup [], witDepositSetup [pvOwnerKey],
    by decide, rfl, by decide, hErr, hDefF, hDefAccts, hGood⟩

/-! ### 3. Master Half 2a & Combined Bundles + Full Namespace Hygiene/Axiom Audit -/

/-- Complete standalone Half 2a `PercolatorVault` bundle: Ops 2, 3, 9 universal promises +
    6 paired NV witnesses + standalone `#248` zero-CPI witnesses (full-burn pay=0, partial pay=0).
    Cross-program Core-linked witnesses & universal forward exit-liveness promises are bundled in
    `Percolator.Vault.Proofs.ExitFwdNV.vaultCrossAudit_complete : VaultCrossAuditPromises`. -/
theorem vaultCpi2a_complete : VaultCpi2aPromises :=
  ⟨withdrawVaultSafetyAndExitGate_proved,
   withdrawVaultRejectsUnauthorizedOrUnmatured_proved,
   settleMaturedWithdrawGuard_proved,
   settleMaturedWithdrawRejectsPrematureOrSpoofed_proved,
   depositVaultSafetyAndAuth_proved,
   depositVaultRejectsUnsignedOrZero_proved,
   withdrawVaultSafetyAndExitGateNV_proved,
   withdrawVaultRejectsUnauthorizedOrUnmaturedNV_proved,
   settleMaturedWithdrawGuardNV_proved,
   settleMaturedWithdrawRejectsPrematureOrSpoofedNV_proved,
   depositVaultSafetyAndAuthNV_proved,
   depositVaultRejectsUnsignedOrZeroNV_proved,
   withdrawVaultFullBurnPayZeroNV_proved,
   withdrawVaultPartialPayZeroNV_proved⟩

/-- Combined Half 1 + Half 2a + `#200` Story S03 `PercolatorVault` master bundle
    (`Ops 2, 3, 5, 6, 7, 8, 9` + complete `#248` closure + spot equity cap & NAV non-dilution). -/
theorem vault_all_complete : VaultAllPromises :=
  ⟨vault_complete, vaultCpi2a_complete, vaultSpotEquity_complete⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.")

end Percolator.Vault.Proofs
