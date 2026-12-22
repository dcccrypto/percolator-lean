import Percolator.Vault.Proofs.VaultSpotNoDilution
import Percolator.Vault.Proofs.VaultWitness248
import Percolator.Vault.Abi.Vault

/-!
# Percolator.Vault.Proofs.VaultSpotEquityNV

Paired concrete outer-existential (`∃`) non-vacuity witnesses for Issue `#200` Story S03:
- `withdrawVaultSpotEquityCapNV_proved : WithdrawVaultSpotEquityCapNV` (strictly positive-payout
  Op 3 `WithdrawVault` and Op 9 `SettleMaturedWithdrawVault` on REAL `PercolatorVault.dispatch`),
- `vaultSpotNoDilutionNV_proved : VaultSpotNoDilutionNV` (strictly positive Op 2 `DepositVault`
  with `0 < totalShares` verifying exact spot NAV non-dilution),
- `vaultSpotEquity_complete : VaultSpotEquityPromises` (complete Story S03 master bundle).
-/
namespace Percolator.Vault.Proofs.SpotEquityNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault
open Percolator.Vault.Audit Percolator.Vault.Abi
open Percolator.Vault.Proofs.SpotSettle Percolator.Vault.Proofs.SpotNoDilution
open Percolator.Vault.Proofs.Witness248

/-! ### 1. Generic Bool-Decision Helpers for Concrete Fixtures -/

private def stepOkWithCpi (st : SvmStep Unit) : Bool :=
  match st with
  | .ok () p => !p.cpiTrace.isEmpty
  | .err _ _ => false

private theorem step_ok_with_cpi {m : SvmStep Unit} (h : stepOkWithCpi m = true) :
    ∃ post, m = .ok () post ∧ 0 < post.cpiTrace.length := by
  cases m with
  | ok u t =>
    cases hTr : t.cpiTrace with
    | nil => simp [stepOkWithCpi, hTr] at h
    | cons _ _ =>
      refine ⟨t, rfl, ?_⟩
      rw [hTr]
      exact Nat.succ_pos _
  | err _ _ => cases h

private theorem pay_pos_of_cpi {post : SvmState} {percProg : Pubkey} {pay : UInt64}
    (hCpi : WithdrawCpiPayout post percProg pay)
    (hTrace : 0 < post.cpiTrace.length) :
    0 < pay := by
  rcases hCpi with ⟨_, hNil⟩ | ⟨hPos, _⟩
  · rw [hNil] at hTrace
    exact absurd hTrace (Nat.not_lt_zero 0)
  · exact hPos

/-! ### 2. Concrete Fixture Runs (`settleMaturedChain 42`, `depositHappyChain`) -/

theorem witOp3_ok :
    ∃ post, vaultDispatchWith (settleMaturedChain 42) pvPid flatWMetas [pvOwnerKey]
      (withdrawVaultIx 100_000) acceptMatcherCpi = .ok () post ∧
      0 < post.cpiTrace.length :=
  step_ok_with_cpi (by decide +kernel)

theorem witOp9_ok :
    ∃ post, vaultDispatchWith (settleMaturedChain 42) pvPid flatWMetas []
      settleMaturedIx acceptMatcherCpi = .ok () post ∧
      0 < post.cpiTrace.length :=
  step_ok_with_cpi (by decide +kernel)

theorem witOp2_ok :
    ∃ post, vaultDispatchWith depositHappyChain pvPid depTestMetas [pvOwnerKey]
      (depositVaultIx 200_000) acceptMatcherCpi = .ok () post :=
  Witness248.step_ok_of_succeeded (by decide +kernel)

private theorem witOp3_setup :
    LocalTxSetup (settleMaturedChain 42) flatWMetas [pvOwnerKey] (withdrawVaultIx 100_000) pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witOp9_setup :
    LocalTxSetup (settleMaturedChain 42) flatWMetas [] settleMaturedIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witOp2_setup :
    LocalTxSetup depositHappyChain depTestMetas [pvOwnerKey] (depositVaultIx 200_000) pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witW_lamNz : ((settleMaturedChain 42).acctOrEmpty pvVaultKey).lamports ≠ 0 := by
  decide +kernel

private theorem witDep_lamNz : (depositHappyChain.acctOrEmpty pvVaultKey).lamports ≠ 0 := by
  decide +kernel

/-! ### 3. Story S03 Paired Non-Vacuity Witnesses & Master Bundle -/

theorem withdrawVaultSpotEquityCapNV_proved : WithdrawVaultSpotEquityCapNV := by
  obtain ⟨post3, hOk3, hTr3⟩ := witOp3_ok
  obtain ⟨post9, hOk9, hTr9⟩ := witOp9_ok
  obtain ⟨v3, r3, o3, dt3, dx3, pf3, au3, mi3, dv3, tp3, pp3, rs3, pay3, hMs3,
    hCpi3, hBurn3, _, _, _, hCap3, _, hV3Fn⟩ :=
    withdrawVaultSpotEquityCap_proved (settleMaturedChain 42) pvPid flatWMetas [pvOwnerKey]
      (withdrawVaultIx 100_000) acceptMatcherCpi post3 witOp3_setup (by decide)
      (Or.inl (by decide)) hOk3
  obtain ⟨v9, r9, o9, dt9, dx9, pf9, au9, mi9, dv9, tp9, pp9, rs9, pay9, hMs9,
    hCpi9, hBurn9, _, _, _, hCap9, _, _⟩ :=
    withdrawVaultSpotEquityCap_proved (settleMaturedChain 42) pvPid flatWMetas []
      settleMaturedIx acceptMatcherCpi post9 witOp9_setup (by decide)
      (Or.inr rfl) hOk9
  simp only [flatWMetas, withdrawVaultMetas, List.map_nil, List.append_nil, List.cons.injEq] at hMs3 hMs9
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs9
  have hTag3 : byteArrayRead (withdrawVaultIx 100_000) 0 = 3 := by decide
  have hArg3 : byteArrayReadU64 (withdrawVaultIx 100_000) 1 = 100_000 := by decide
  have hTag9 : byteArrayRead settleMaturedIx 0 = 9 := rfl
  have hNe3 : byteArrayRead settleMaturedIx 0 ≠ 3 := by decide
  rw [ite_eq_left hTag3, hArg3] at hBurn3 hCap3 hV3Fn
  rw [ite_eq_right hNe3] at hBurn9 hCap9
  have hKey (k : Pubkey) (w : Bool) : (TxAccMeta.mk k w).key = k := rfl
  simp -zeta -proj -beta -iota -decide only [hKey] at hCpi3 hBurn3 hCap3 hV3Fn hCpi9 hBurn9 hCap9
  have hV3' := hV3Fn witW_lamNz
  have hWMs : flatWMetas =
      withdrawVaultMetas pvVaultKey pvRecKey pvOwnerKey pvDestTokKey pvDexKey pvPflKey
        pvAuthKey pvMintKey pvDexVaultKey splTokenProgId pvPercKey := rfl
  have hS3 := witOp3_setup
  have hS9 := witOp9_setup
  rw [hWMs] at hS3 hS9 hOk3 hOk9 hV3'
  exact ⟨settleMaturedChain 42, settleMaturedChain 42, pvPid, pvVaultKey, pvRecKey, pvOwnerKey,
    pvDestTokKey, pvDexKey, pvPflKey, pvAuthKey, pvMintKey, pvDexVaultKey, splTokenProgId,
    pvPercKey, 100_000, acceptMatcherCpi, post3, post9, pay3, pay9,
    hS3, witW_lamNz, by decide, hTag3, hOk3, hCpi3, hBurn3, pay_pos_of_cpi hCpi3 hTr3, hV3', hCap3,
    hS9, by decide, hTag9, hOk9, hCpi9, hBurn9, pay_pos_of_cpi hCpi9 hTr9, hCap9⟩

theorem vaultSpotNoDilutionNV_proved : VaultSpotNoDilutionNV := by
  obtain ⟨postDep, hOkDep⟩ := witOp2_ok
  obtain ⟨vD, rD, oD, dtD, dxD, pfD, miD, dvD, tpD, ppD, rsD, hMsD, hDepPos, hDepCpi, hDepDil⟩ :=
    vaultSpotNoDilution_proved depositHappyChain pvPid depTestMetas [pvOwnerKey]
      (depositVaultIx 200_000) acceptMatcherCpi postDep witOp2_setup
      (by decide) (by decide) hOkDep
  simp only [depTestMetas, depositVaultMetas, List.map_nil, List.append_nil, List.cons.injEq] at hMsD
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsD
  have hTagD : byteArrayRead (depositVaultIx 200_000) 0 = 2 := by decide
  have hArgD : byteArrayReadU64 (depositVaultIx 200_000) 1 = 200_000 := by decide
  have hTotPosD : 0 < (readVault (depositHappyChain.acctOrEmpty pvVaultKey).data).totalShares := by
    decide +kernel
  have hKey (k : Pubkey) (w : Bool) : (TxAccMeta.mk k w).key = k := rfl
  simp -zeta -proj -beta -iota -decide only [hKey] at hDepPos hDepCpi hDepDil
  obtain ⟨_, _, hMintPos, _, hV1D, hMintCap⟩ := hDepDil hTotPosD witDep_lamNz
  rw [hArgD] at hDepPos hDepCpi hMintCap
  have hDepMs : depTestMetas =
      depositVaultMetas pvVaultKey pvRecKey pvOwnerKey pvDestTokKey pvDexKey pvPflKey
        pvMintKey pvDexVaultKey splTokenProgId pvPercKey := rfl
  have hSD := witOp2_setup
  rw [hDepMs] at hSD hOkDep hMintPos hV1D hMintCap
  exact ⟨depositHappyChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey,
    pvDestTokKey, pvDexKey, pvPflKey, pvMintKey, pvDexVaultKey, splTokenProgId,
    pvPercKey, 200_000, acceptMatcherCpi, postDep,
    hSD, witDep_lamNz, by decide, hTagD, hOkDep, hDepCpi, hDepPos, hTotPosD,
    hMintPos, hV1D, hMintCap⟩

/-- Master Story S03 bundle (`WithdrawVaultSpotEquityCap`, `VaultSpotNoDilution`,
    and both concrete positive-payout / positive-deposit `*NV` witnesses). -/
theorem vaultSpotEquity_complete : VaultSpotEquityPromises :=
  ⟨withdrawVaultSpotEquityCap_proved,
   vaultSpotNoDilution_proved,
   withdrawVaultSpotEquityCapNV_proved,
   vaultSpotNoDilutionNV_proved⟩

end Percolator.Vault.Proofs.SpotEquityNV

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotEquityNV.")
