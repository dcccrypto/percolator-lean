/-
  Percolator.Insurance.Proofs.InsuranceExitNV
  Concrete outer-existential (`∃`) non-vacuity witnesses directly matching the exact `insCpiOk` +
  `CoreAccepts` + `CpiNoForgePid` premises of `Percolator.Insurance.Audit.InsuranceCpi`:
  - `withdraw_cash_only_and_bounds_nv : WithdrawCashOnlyAndBoundsNV`
  - `withdraw_rejects_invalid_call_nv : WithdrawRejectsInvalidCallNV`
  - `withdraw_live_nv : WithdrawLiveNV`
  - `delayed_exit_live_nv : DelayedExitLiveNV`
  - `share_ledger_genesis_nv : ShareLedgerGenesisNV`
  - `owner_only_receipt_frame_nv : OwnerOnlyReceiptFrameNV`
-/
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceOp0NV
import Percolator.Insurance.Proofs.InsuranceOp2NVFix
import Percolator.Insurance.Proofs.InsuranceExitPayStub
import Percolator.Insurance.Proofs.InsuranceExitFwd
import Percolator.Insurance.Proofs.InsuranceDelayedExitFwd
import Percolator.Insurance.Proofs.InsuranceCoreDistinct
import Percolator.Insurance.Proofs.InsuranceShareLedger
import Percolator.Insurance.Proofs.InsuranceOwnerFrame

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi

/-! ### Shared Fixture Lookups & `LocalTxSetup` / `InsLive` -/

private theorem mkInsChain_mem' {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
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

private theorem mkInsChain_key_eq {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : k = a.key := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hBeq := List.find?_some hFind
  have hK : ek = a.key := congrArg ChainAcct.key hEq
  exact (beq_iff_eq.mp hBeq).symm.trans hK

private theorem wd_pool_acct : cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey =
    mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl
private theorem wd_rec_acct : cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey =
    mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
private theorem wd_dex_acct : cpiWithdrawFrontedChain.acctOrEmpty insDexKey =
    mkCpiDexAcct 10_000 10_000 := rfl
private theorem wd_mkt_acct : cpiWithdrawFrontedChain.acctOrEmpty insMktKey =
    mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000 := rfl
private theorem wd_dest_acct : cpiWithdrawFrontedChain.acctOrEmpty insUserTokKey =
    mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
private theorem wd_mint_acct : cpiWithdrawFrontedChain.acctOrEmpty insMintKey =
    mkSplMintAcct insMintKey 6 := rfl
private theorem wd_vault_acct : cpiWithdrawFrontedChain.acctOrEmpty insVaultKey =
    mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem insCpiOk_congr {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi1 cpi2 : VerifyCpiHandler} (h : cpi1 = cpi2) :
    insCpiOk c pid ms sg ix cpi1 = insCpiOk c pid ms sg ix cpi2 := h ▸ rfl

private theorem runInsCpi_accts_congr {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi1 cpi2 : VerifyCpiHandler} (h : cpi1 = cpi2) :
    (runInsCpi c pid ms sg ix cpi1).accts = (runInsCpi c pid ms sg ix cpi2).accts := h ▸ rfl

private theorem wdFixture_setup_ix (sg : List Pubkey) (ix : ByteArray) (hIx : ix.size ≤ PACKET_DATA_SIZE) :
    LocalTxSetup cpiWithdrawFrontedChain
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      sg ix insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) hIx (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem wdFixture_setup (sg : List Pubkey) :
    LocalTxSetup cpiWithdrawFrontedChain
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      sg (withdrawIx 500) insPid :=
  wdFixture_setup_ix sg (withdrawIx 500) (by decide)

private theorem wdFixture_live :
    InsLive cpiWithdrawFrontedChain
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

private theorem wdFixture_poolBound :
    PoolBound cpiWithdrawFrontedChain insPid insInstantPoolKey insCoreProgKey
      insDexKey insMktKey insMintKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wd_pool_acct]
    rfl
  · rw [wd_pool_acct]
    simp only [mkCpiPoolAcct, size_patchFieldList]
    decide
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel
  · rw [wd_pool_acct]
    decide +kernel

private theorem wdFixture_recBound :
    RecBound cpiWithdrawFrontedChain insPid insReceiptKey insInstantPoolKey insOwnerKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wd_rec_acct]
    rfl
  · rw [wd_rec_acct]
    simp only [mkCpiReceiptAcct, size_patchFieldList]
  · rw [wd_rec_acct]
    decide +kernel
  · rw [wd_rec_acct]
    decide +kernel
  · rw [wd_rec_acct]
    decide +kernel

private theorem wdFixture_payout :
    insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500 = 2_500 := by
  unfold insWithdrawPayout insWithdrawCash
  rw [wd_pool_acct, wd_rec_acct, wd_mkt_acct]
  decide +kernel

private theorem wdFixture_op :
    poolWithdrawOp (InsPoolView.readBytes
      (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind = IxOp.withdrawInsurance := by
  rw [wd_pool_acct]
  decide +kernel

private theorem wdFixture_pda :
    pdaDerive (insPoolSeedBytes
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind
      insMktKey
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).cooldown
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).delay
      (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).bump)
      (pubkeyToBytes insPid) = pubkeyToBytes insInstantPoolKey := by
  rw [wd_pool_acct]
  decide +kernel

theorem insInstantPoolKey_offCurve : ConcreteIsOffCurvePda insInstantPoolKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem insPoolKey_offCurve : ConcreteIsOffCurvePda insPoolKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem insVaultKey_offCurve : ConcreteIsOffCurvePda insVaultKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

private theorem insVaultKey_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT insDexKey (Dex.readBytes (mkCpiDexAcct 10_000 10_000).data).vaultBump)
      (pubkeyToBytes insCoreProgKey) = pubkeyToBytes insVaultKey := by
  decide +kernel

private theorem fixture_splTransferFacts :
    SplTransferFacts (mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000)
      (mkSplMintAcct insMintKey 6) (mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
      insMintKey insVaultKey 2_500 (Dex.readBytes (mkCpiDexAcct 10_000 10_000).data).decimals := by
  refine ⟨rfl, rfl, rfl, by simp [mkSplTokAcct], by simp [mkSplMintAcct], by simp [mkSplTokAcct],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

private theorem wdFixture_coreWithdrawPre :
    CoreWithdrawPre cpiWithdrawFrontedChain insInstantPoolKey insDexKey insMktKey insUserTokKey
      insMintKey insVaultKey insCoreProgKey 2_500 := by
  unfold CoreWithdrawPre
  rw [wd_pool_acct, wd_dex_acct, wd_mkt_acct, wd_dest_acct, wd_mint_acct, wd_vault_acct]
  refine ⟨by decide, rfl, by simp only [mkCpiDexAcct, size_patchFieldList],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    rfl, by simp only [mkCpiMktAcct, size_patchFieldList],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fixture_splTransferFacts, insVaultKey_pda, insVaultKey_offCurve⟩

private theorem wdFixture_live_pass :
    insCpiOk cpiWithdrawFrontedChain insPid
      (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
        insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
      [insOwnerKey] (withdrawIx 500)
      (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500) = true ∧
    ∃ p' r',
      (runInsCpi cpiWithdrawFrontedChain insPid
        (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
          insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
        [insOwnerKey] (withdrawIx 500)
        (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)).accts
        insInstantPoolKey = some p' ∧
      (runInsCpi cpiWithdrawFrontedChain insPid
        (withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
          insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey)
        [insOwnerKey] (withdrawIx 500)
        (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)).accts
        insReceiptKey = some r' ∧
      InsPoolView.readBytes p'.data =
        withdrawnPool 500 (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data) ∧
      InsReceiptView.readBytes r'.data =
        withdrawnReceipt (InsPoolView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data) 500
          (InsReceiptView.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey).data) := by
  refine ⟨wdFixture_check_ok, ?_⟩
  obtain ⟨p1, r1, _, _, _, _, _, _, _, _, _, p', r', hMsEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hP', hR', hPV, hRV, _⟩ :=
    withdraw_cash_only_and_bounds cpiWithdrawFrontedChain insPid _ [insOwnerKey] (withdrawIx 500)
      (withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500)
      (wdFixture_setup [insOwnerKey]) wdFixture_live (by decide) (by decide) wdFixture_check_ok
  have hP1 : p1.key = insInstantPoolKey := by
    have := congrArg (fun l => l[0]?.map TxAccMeta.key) hMsEq
    simpa [withdrawMetas, depositMetas] using this.symm
  have hR1 : r1.key = insReceiptKey := by
    have := congrArg (fun l => l[1]?.map TxAccMeta.key) hMsEq
    simpa [withdrawMetas, depositMetas] using this.symm
  have hIx500 : byteArrayReadU64 (withdrawIx 500) 1 = 500 := (wd_ix_read 2 500).2.2
  rw [hP1] at hP' hPV hRV
  rw [hR1] at hR' hRV
  rw [hIx500] at hPV hRV
  exact ⟨p', r', hP', hR', hPV, hRV⟩

/-! ### 1. `WithdrawCashOnlyAndBoundsNV`, `WithdrawRejectsInvalidCallNV`, `WithdrawLiveNV` -/

theorem withdraw_cash_only_and_bounds_nv : WithdrawCashOnlyAndBoundsNV := by
  obtain ⟨hOk, p', r', hP', hR', hPRd, hRRd⟩ := wdFixture_live_pass
  have hCpi : withdrawCoreCheckCpi insCoreProgKey
      (poolWithdrawOp (InsPoolView.readBytes
        (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind)
      (insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500) =
      withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500 := by
    rw [wdFixture_op, wdFixture_payout]
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500, p', r',
    wdFixture_setup [insOwnerKey], wdFixture_live, by decide, by decide, by decide,
    by
      rw [wdFixture_payout]
      decide,
    by
      rw [wd_mkt_acct]
      decide +kernel,
    (insCpiOk_congr hCpi).trans hOk,
    (congrFun (runInsCpi_accts_congr hCpi) insInstantPoolKey).trans hP',
    (congrFun (runInsCpi_accts_congr hCpi) insReceiptKey).trans hR',
    hPRd, hRRd⟩

theorem withdraw_rejects_invalid_call_nv : WithdrawRejectsInvalidCallNV := by
  let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  let ixPad := withdrawIxMinPad 500 2_501
  have hCpi : withdrawCoreCheckCpi insCoreProgKey
      (poolWithdrawOp (InsPoolView.readBytes
        (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data).kind)
      (insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500) =
      cpi := by
    rw [wdFixture_op, wdFixture_payout]
  have hPadSetup := wdFixture_setup_ix [insOwnerKey] ixPad (by decide)
  have hPadBurn : byteArrayReadU64 ixPad 1 = 500 := by decide
  have hPadMin : byteArrayReadU64 ixPad 9 = 2_501 := by decide
  have hRej := withdraw_rejects_invalid_call cpiWithdrawFrontedChain insPid
    ⟨insInstantPoolKey, true⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ ⟨insDexKey, true⟩
    ⟨insMktKey, true⟩ ⟨insUserTokKey, true⟩ ⟨insMintKey, false⟩ ⟨insVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨insCoreProgKey, false⟩ [] [] (withdrawIx 500) cpi
    (wdFixture_setup []) (by decide) (by decide) (Or.inl (by simp))
  have hRejPad := withdraw_rejects_invalid_call cpiWithdrawFrontedChain insPid
    ⟨insInstantPoolKey, true⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ ⟨insDexKey, true⟩
    ⟨insMktKey, true⟩ ⟨insUserTokKey, true⟩ ⟨insMintKey, false⟩ ⟨insVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨insCoreProgKey, false⟩ [] [insOwnerKey] ixPad cpi
    hPadSetup (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by
      rw [hPadBurn, hPadMin, wdFixture_payout]
      decide⟩))))))
  have hOk := wdFixture_live_pass.1
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500, 2_501,
    wdFixture_setup [], wdFixture_setup [insOwnerKey], hPadSetup,
    by decide, by decide, by decide, by decide, by decide,
    by
      rw [wdFixture_payout]
      decide,
    by
      rw [wdFixture_payout]
      decide,
    (insCpiOk_congr hCpi).trans hRej.1,
    (runInsCpi_accts_congr hCpi).trans hRej.2,
    (insCpiOk_congr hCpi).trans hRejPad.1,
    (runInsCpi_accts_congr hCpi).trans hRejPad.2,
    (insCpiOk_congr hCpi).trans hOk⟩

theorem withdraw_live_nv : WithdrawLiveNV := by
  let cpi := withdrawCorePayCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  let linked := [pubkeyToBytes insCoreProgKey]
  have hPayPre : WithdrawPayPre cpiWithdrawFrontedChain insPid insInstantPoolKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey
      (insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500)
      cpi linked := by
    refine ⟨rfl,
      ⟨by
        rw [wd_dex_acct]
        rfl,
       by
        rw [wd_mkt_acct]
        rfl,
       by
        rw [wd_dest_acct]
        rfl,
       by
        rw [wd_vault_acct]
        rfl⟩,
      wdFixture_pda, insInstantPoolKey_offCurve, List.mem_cons_self,
      wdFixture_payout.symm ▸ wdFixture_coreWithdrawPre, ?_⟩
    rw [wdFixture_payout]
    have hAcc := withdrawCorePayCpi_coreAccepts cpiWithdrawFrontedChain insPid insInstantPoolKey
      insDexKey insMktKey insUserTokKey insMintKey insVaultKey insCoreProgKey 2_500
    dsimp only at hAcc
    rw [wdFixture_op] at hAcc
    exact hAcc
  obtain ⟨hOk, hSettled⟩ := withdraw_live cpiWithdrawFrontedChain insPid insInstantPoolKey
    insReceiptKey insOwnerKey insDexKey insMktKey insUserTokKey insMintKey insVaultKey
    splTokenProgId insCoreProgKey 500 cpi linked
    (wdFixture_setup [insOwnerKey]) wdFixture_live wdFixture_poolBound wdFixture_recBound
    (by decide)
    (by
      rw [wd_rec_acct]
      decide +kernel)
    (by
      rw [wd_rec_acct, wd_pool_acct]
      decide +kernel)
    (fun h => absurd h (by
      rw [wd_pool_acct]
      decide +kernel))
    (fun h => absurd h (by
      rw [wd_pool_acct]
      decide +kernel))
    (fun _ => hPayPre)
  exact ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500,
    cpi, linked, wdFixture_setup [insOwnerKey], wdFixture_live, wdFixture_poolBound, wdFixture_recBound,
    by
      rw [wd_pool_acct]
      decide +kernel,
    by
      rw [wd_mkt_acct]
      decide +kernel,
    by decide,
    by
      rw [wdFixture_payout]
      decide,
    hPayPre, hOk, hSettled⟩

/-! ### 2. `DelayedExitLiveNV` (`Op 4 RequestWithdraw` → Tick Clock → Paying `Op 2 Withdraw`) -/

def cpiDelayedAccts : List ChainAcct :=
  [ mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId
  , mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0
  , mkSysAcct insOwnerKey 500_000
  , mkCpiDexAcct 10_000 10_000
  , mkCpiMktAcct insPoolKey insMktId 10_000 2_000
  , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
  , mkSplMintAcct insMintKey 6
  , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
  , mkSplProgAcct
  , mkCoreProgAcct ]

def cpiDelayedChain : Chain := mkInsChain 80 cpiDelayedAccts

private theorem del_pool_some : cpiDelayedChain.accts insPoolKey =
    some (mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId) := rfl
private theorem del_rec_some : cpiDelayedChain.accts insReceiptKey =
    some (mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0) := rfl
theorem del_pool_acct : cpiDelayedChain.acctOrEmpty insPoolKey =
    mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId := rfl
theorem del_rec_acct : cpiDelayedChain.acctOrEmpty insReceiptKey =
    mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl
theorem del_dex_acct : cpiDelayedChain.acctOrEmpty insDexKey =
    mkCpiDexAcct 10_000 10_000 := rfl
theorem del_mkt_acct : cpiDelayedChain.acctOrEmpty insMktKey =
    mkCpiMktAcct insPoolKey insMktId 10_000 2_000 := rfl
theorem del_dest_acct : cpiDelayedChain.acctOrEmpty insUserTokKey =
    mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl
theorem del_mint_acct : cpiDelayedChain.acctOrEmpty insMintKey =
    mkSplMintAcct insMintKey 6 := rfl
theorem del_vault_acct : cpiDelayedChain.acctOrEmpty insVaultKey =
    mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

theorem delayed_setup (ms : List TxAccMeta) (ix : ByteArray)
    (hMsLen : ms.length ≤ 10) (hIxLen : ix.size ≤ 64) (hNd : (ms.map TxAccMeta.key).Nodup) :
    LocalTxSetup cpiDelayedChain ms [insOwnerKey] ix insPid := by
  refine LocalTxSetup.ofLookups ?_ (Nat.le_trans hMsLen (by decide))
    (Nat.le_trans hIxLen (by decide)) hNd
  intro m _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiDelayedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

theorem delayed_live (ms : List TxAccMeta) : InsLive cpiDelayedChain ms := by
  intro k _ a ha
  have hMem := mkInsChain_mem' ha
  simp only [cpiDelayedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

theorem del_poolBound :
    PoolBound cpiDelayedChain insPid insPoolKey insCoreProgKey insDexKey insMktKey insMintKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [del_pool_acct]
    rfl
  · rw [del_pool_acct]
    simp only [mkCpiPoolAcct, size_patchFieldList]
    decide
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel
  · rw [del_pool_acct]
    decide +kernel

theorem del_recBound :
    RecBound cpiDelayedChain insPid insReceiptKey insPoolKey insOwnerKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [del_rec_acct]
    rfl
  · rw [del_rec_acct]
    simp only [mkCpiReceiptAcct, size_patchFieldList]
  · rw [del_rec_acct]
    decide +kernel
  · rw [del_rec_acct]
    decide +kernel
  · rw [del_rec_acct]
    decide +kernel

theorem del_pda :
    pdaDerive (insPoolSeedBytes
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).kind
      insMktKey
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).cooldown
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).delay
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).bump)
      (pubkeyToBytes insPid) = pubkeyToBytes insPoolKey := by
  rw [del_pool_acct]
  decide +kernel

private theorem acctOrEmpty_of_accts_eq {c1 c2 : Chain} {k : Pubkey}
    (h : c1.accts k = c2.accts k) : c1.acctOrEmpty k = c2.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]

private theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

theorem del_step1_frame :
    let reqMs := requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey
    let c2 := { runIns cpiDelayedChain insPid reqMs [insOwnerKey] (requestWithdrawIx 500) with slot := 180 }
    insWithdrawPayout c2 insPoolKey insReceiptKey insMktKey 500 = 2_500 ∧
    (∀ k, k ≠ insReceiptKey → c2.acctOrEmpty k = cpiDelayedChain.acctOrEmpty k) := by
  let reqMs := requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey
  let reqIx := requestWithdrawIx 500
  let c2 := { runIns cpiDelayedChain insPid reqMs [insOwnerKey] reqIx with slot := 180 }
  have hSReq : LocalTxSetup cpiDelayedChain reqMs [insOwnerKey] reqIx insPid :=
    delayed_setup reqMs reqIx (by decide) (by decide) (by decide)
  obtain ⟨_, ⟨recPost, hRecLk, hRecRd⟩, hOther⟩ :=
    requestWithdrawLocksQueueAndExitCap_proved.1 cpiDelayedChain insPid insPoolKey insReceiptKey
      insOwnerKey insMktKey 500
      (mkCpiPoolAcct insPoolKey insPoolBump 2_000 insPoolCooldown insPoolDelay insMktId)
      (mkCpiReceiptAcct insPoolKey insOwnerKey 1_000 10 0 0 0 0)
      hSReq (delayed_live reqMs) del_pool_some rfl
      (by
        simp only [mkCpiPoolAcct, size_patchFieldList]
        decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      del_rec_some rfl
      (by simp only [mkCpiReceiptAcct, size_patchFieldList])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel)
      (by
        unfold insPoolNav
        rw [del_pool_acct, del_mkt_acct]
        decide +kernel)
      (by decide +kernel)
  have hOtherE : ∀ k, k ≠ insReceiptKey → c2.acctOrEmpty k = cpiDelayedChain.acctOrEmpty k :=
    fun k hk => acctOrEmpty_of_accts_eq (hOther k hk)
  refine ⟨?_, hOtherE⟩
  have hRecEq : c2.acctOrEmpty insReceiptKey = recPost := acctOrEmpty_of_some hRecLk
  change insWithdrawPayout c2 insPoolKey insReceiptKey insMktKey 500 = 2_500
  unfold insWithdrawPayout insWithdrawCash
  rw [hOtherE insPoolKey (by decide), hOtherE insMktKey (by decide), hRecEq, hRecRd]
  unfold requestedReceipt insPoolNav
  rw [del_pool_acct, del_mkt_acct]
  decide +kernel

theorem del_coreWithdrawPre :
    let reqMs := requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey
    let c2 := { runIns cpiDelayedChain insPid reqMs [insOwnerKey] (requestWithdrawIx 500) with slot := 180 }
    CoreWithdrawPre c2 insPoolKey insDexKey insMktKey insUserTokKey insMintKey insVaultKey
      insCoreProgKey 2_500 := by
  intro reqMs c2
  have hO := del_step1_frame.2
  unfold CoreWithdrawPre
  rw [hO insPoolKey (by decide), hO insDexKey (by decide), hO insMktKey (by decide),
    hO insUserTokKey (by decide), hO insMintKey (by decide), hO insVaultKey (by decide),
    del_pool_acct, del_dex_acct, del_mkt_acct, del_dest_acct, del_mint_acct, del_vault_acct]
  refine ⟨by decide, rfl, by simp only [mkCpiDexAcct, size_patchFieldList],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    rfl, by simp only [mkCpiMktAcct, size_patchFieldList],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fixture_splTransferFacts, insVaultKey_pda, insVaultKey_offCurve⟩

private theorem delayed_exit_live_nv_of
    (c : Chain) (pid pool receipt owner dex mkt dest mint vault core : Pubkey)
    (reqShares slot2 : UInt64) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (hSReq : LocalTxSetup c (requestWithdrawMetas pool receipt owner mkt) [owner]
      (requestWithdrawIx reqShares) pid)
    (hLReq : InsLive c (requestWithdrawMetas pool receipt owner mkt))
    (hSWd : LocalTxSetup c
      (withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core)
      [owner] (withdrawIx reqShares) pid)
    (hLWd : InsLive c
      (withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core))
    (hPB : PoolBound c pid pool core dex mkt mint)
    (hRB : RecBound c pid receipt pool owner)
    (hDelPos : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay)
    (hPend0 : (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).pending = 0)
    (hReqPos : 0 < reqShares)
    (hReqLe : reqShares ≤ (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares)
    (hShLe : (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares ≤
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares)
    (hCapFit : floorMulDivNat reqShares.toNat (insPoolNav c pool mkt).toNat
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat < 2 ^ 64)
    (hSlotFit : c.slot.toNat + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay.toNat < 2 ^ 64)
    (hSlot2Ge : c.slot + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay ≤ slot2)
    (hCd : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).depositSlot.toNat +
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown.toNat ≤ slot2.toNat)
    (hPayPos : 0 < insWithdrawPayout
      { runIns c pid (requestWithdrawMetas pool receipt owner mkt) [owner]
          (requestWithdrawIx reqShares) with slot := slot2 }
      pool receipt mkt reqShares)
    (hPayPre : WithdrawPayPre
      { runIns c pid (requestWithdrawMetas pool receipt owner mkt) [owner]
          (requestWithdrawIx reqShares) with slot := slot2 }
      pid pool dex mkt dest mint vault splTokenProgId core
      (insWithdrawPayout
        { runIns c pid (requestWithdrawMetas pool receipt owner mkt) [owner]
            (requestWithdrawIx reqShares) with slot := slot2 }
        pool receipt mkt reqShares) cpi linked) :
    DelayedExitLiveNV := by
  obtain ⟨hReqOk, hWdOk, hSettled⟩ :=
    delayed_exit_live c pid pool receipt owner dex mkt dest mint vault splTokenProgId core
      reqShares slot2 cpi linked hSReq hLReq hSWd hLWd hPB hRB hDelPos hPend0 hReqPos hReqLe hShLe
      hCapFit hSlotFit hSlot2Ge hCd (fun _ => hPayPre)
  exact ⟨c, pid, pool, receipt, owner, dex, mkt, dest, mint, vault, core, reqShares, slot2,
    cpi, linked, hSReq, hLReq, hSWd, hLWd, hDelPos, hPend0, hReqPos, hSlot2Ge, hPayPos,
    hPayPre, hReqOk, hWdOk, hSettled⟩

theorem delayed_exit_live_nv : DelayedExitLiveNV := by
  let reqMs := requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey
  let c2 := { runIns cpiDelayedChain insPid reqMs [insOwnerKey] (requestWithdrawIx 500) with slot := 180 }
  let cpi := withdrawCorePayCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  let linked := [pubkeyToBytes insCoreProgKey]
  have hO := del_step1_frame.2
  have hPay2 : insWithdrawPayout c2 insPoolKey insReceiptKey insMktKey 500 = 2_500 := del_step1_frame.1
  have hOp : poolWithdrawOp (InsPoolView.readBytes (c2.acctOrEmpty insPoolKey).data).kind =
      IxOp.withdrawInsurance := by
    rw [hO insPoolKey (by decide), del_pool_acct]
    decide +kernel
  have hPayPre : WithdrawPayPre c2 insPid insPoolKey insDexKey insMktKey insUserTokKey insMintKey
      insVaultKey splTokenProgId insCoreProgKey
      (insWithdrawPayout c2 insPoolKey insReceiptKey insMktKey 500) cpi linked := by
    refine ⟨rfl,
      ⟨by
        rw [hO insDexKey (by decide), del_dex_acct]
        rfl,
       by
        rw [hO insMktKey (by decide), del_mkt_acct]
        rfl,
       by
        rw [hO insUserTokKey (by decide), del_dest_acct]
        rfl,
       by
        rw [hO insVaultKey (by decide), del_vault_acct]
        rfl⟩,
      by
        rw [hO insPoolKey (by decide)]
        exact del_pda,
      insPoolKey_offCurve, List.mem_cons_self,
      hPay2.symm ▸ del_coreWithdrawPre, ?_⟩
    rw [hPay2]
    have hAcc := withdrawCorePayCpi_coreAccepts c2 insPid insPoolKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey insCoreProgKey 2_500
    dsimp only at hAcc
    rw [hOp] at hAcc
    exact hAcc
  exact delayed_exit_live_nv_of cpiDelayedChain insPid insPoolKey insReceiptKey insOwnerKey
    insDexKey insMktKey insUserTokKey insMintKey insVaultKey insCoreProgKey 500 180 cpi linked
    (delayed_setup _ _ (by decide) (by decide) (by decide))
    (delayed_live _)
    (delayed_setup _ _ (by decide) (by decide) (by decide))
    (delayed_live _)
    del_poolBound del_recBound
    (by
      rw [del_pool_acct]
      decide +kernel)
    (by
      rw [del_rec_acct]
      decide +kernel)
    (by decide)
    (by
      rw [del_rec_acct]
      decide +kernel)
    (by
      rw [del_rec_acct, del_pool_acct]
      decide +kernel)
    (by
      unfold insPoolNav
      rw [del_pool_acct, del_mkt_acct]
      decide +kernel)
    (by
      rw [del_pool_acct]
      decide +kernel)
    (by
      rw [del_pool_acct]
      decide +kernel)
    (fun _ => by
      rw [del_rec_acct, del_pool_acct]
      decide +kernel)
    (by
      rw [hPay2]
      decide)
    hPayPre

/-! ### 3. `ShareLedgerGenesisNV` & `OwnerOnlyReceiptFrameNV` -/

private theorem wdFixture_coreDist : CoreDistinctFromPid cpiWithdrawFrontedChain insPid := by
  intro k a ha hOwn hSz hMag
  have hMem := mkInsChain_mem' ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact absurd hMag (by decide +kernel)
  all_goals exact absurd hOwn (by decide)

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {signers sRev : List Pubkey} :
    ∀ {ms : List TxAccMeta}, (∀ m ∈ ms, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 allMetas signers sRev ms = txAccSpecsAux c2 allMetas signers sRev ms
  | [], _ => rfl
  | m :: rest, h => by
    unfold txAccSpecsAux
    have hA : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key :=
      acctOrEmpty_of_accts_eq (h m List.mem_cons_self)
    rw [hA, txAccSpecsAux_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} :
    ∀ (rel : Nat) (pairs : List (TxAccMeta × SerializedAccSpec)),
      (∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) →
      readAccsMem c1 rel pairs = readAccsMem c2 rel pairs
  | _, [], _ => rfl
  | rel, (m, spec) :: rest, h => by
    unfold readAccsMem
    have hA : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key :=
      acctOrEmpty_of_accts_eq (h (m, spec) List.mem_cons_self)
    rw [hA, readAccsMem_congr _ rest (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem serializeTx_congr_mkInsChain {slot : UInt64} {l1 l2 : List ChainAcct}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : ∀ m ∈ ms, (mkInsChain slot l1).accts m.key = (mkInsChain slot l2).accts m.key) :
    serializeTx (mkInsChain slot l1) ms sg ix pid =
      serializeTx (mkInsChain slot l2) ms sg ix pid := by
  have hSp : txAccSpecs (mkInsChain slot l1) ms sg = txAccSpecs (mkInsChain slot l2) ms sg :=
    txAccSpecsAux_congr h
  have hMem : serializeMem (mkInsChain slot l1) ms sg ix pid =
      serializeMem (mkInsChain slot l2) ms sg ix pid := by
    funext addr
    unfold serializeMem
    dsimp only
    rw [hSp]
    have hRead : ∀ r, readAccsMem (mkInsChain slot l1) r (ms.zip (txAccSpecs (mkInsChain slot l2) ms sg)) =
        readAccsMem (mkInsChain slot l2) r (ms.zip (txAccSpecs (mkInsChain slot l2) ms sg)) :=
      fun r => readAccsMem_congr r _ (fun p hp => h p.1 (List.of_mem_zip hp).1)
    simp only [hRead]
  unfold serializeTx
  rw [hMem, hSp]
  rfl

private def existingPoolAcct : ChainAcct :=
  mkCpiPoolAcct insInstantPoolKey insInstantBump 0 0 0 insMktId

private def initPoolWithExistingAccts : List ChainAcct :=
  initPoolPreFundedAccts ++ [existingPoolAcct]

private def initPoolWithExistingChain : Chain :=
  mkInsChain 10 initPoolWithExistingAccts

theorem ins_owned_typed_genesis_nv : InsOwnedTypedGenesisNV := by
  let c := mkInsChain 10 initPoolPreFundedAccts
  let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
  let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
  have hS : LocalTxSetup c ms [insPayerKey] ix insPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hL : InsLive c ms := by
    intro k _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hNoOwn : ∀ k a, c.accts k = some a → a.owner ≠ insPid := by
    intro k a ha
    have hMem := mkInsChain_mem' ha
    simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hTypedPre : InsOwnedTyped c insPid := ins_owned_typed_genesis.1 c insPid hNoOwn
  have hTypedPost : InsOwnedTyped (runIns c insPid ms [insPayerKey] ix) insPid :=
    ins_owned_typed_genesis.2.2 c insPid ms [insPayerKey] ix defaultCpiHandler hS hL
      (by decide) (fun _ hNe => absurd (by decide) hNe) (fun _ _ => rfl) hTypedPre
  exact ⟨c, insPid, ms, [insPayerKey], ix, hS, hL, by decide, by decide, by decide,
    hNoOwn, initPool_genesis_ok, hTypedPost, ins_owned_typed_genesis.2.1 _ _ hTypedPost⟩

theorem share_ledger_genesis_nv : ShareLedgerGenesisNV := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Concrete `Op 0 InitPool` Genesis establishing `ShareLedgerInv c' pid pool []`
    let c := mkInsChain 10 initPoolPreFundedAccts
    let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
    let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
    have hS : LocalTxSetup c ms [insPayerKey] ix insPid := by
      refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
      intro m _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    have hL : InsLive c ms := by
      intro k _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    have hNoRec : ∀ k, isInsReceipt c insPid insPoolKey k = false := by
      intro k
      unfold isInsReceipt
      cases hLk : c.accts k with
      | none => rfl
      | some a =>
        have hMem := mkInsChain_mem' hLk
        simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact Or.inl (Or.inl (Or.inl (by decide)))
    obtain ⟨pool, rest, hMsEq, hGen⟩ :=
      share_ledger_genesis.1 c insPid ms [insPayerKey] ix hS hL
        (by decide) (by decide) (by decide) initPool_genesis_ok
    have hPoolEq : pool.key = insPoolKey := by
      have := congrArg (fun l => l[0]?.map TxAccMeta.key) hMsEq
      simpa [ms, initPoolMetas] using this.symm
    have hNoRec' : ∀ k, isInsReceipt c insPid pool.key k = false := by
      rw [hPoolEq]
      exact hNoRec
    exact ⟨c, insPid, ms, [insPayerKey], ix, pool, rest,
      hS, hL, by decide, by decide, by decide, initPool_genesis_ok, hMsEq, hNoRec', hGen hNoRec'⟩
  · -- Part 2: Concrete `Op 0 InitPool` preservation (`cpi = defaultCpiHandler`, initializing a 2nd pool)
    let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
    let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
    have hS : LocalTxSetup initPoolWithExistingChain ms [insPayerKey] ix insPid := by
      refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
      intro m _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · simp only [existingPoolAcct, mkCpiPoolAcct, size_patchFieldList]
        decide
    have hL : InsLive initPoolWithExistingChain ms := by
      intro k _ a ha
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [mkSysAcct, mkInsMktAcct, mkInsDexAcct, mkMintAcct, mkCoreProgAcct,
        mkSysProgAcct, existingPoolAcct, mkCpiPoolAcct, insPoolRent]
    have hCD : CoreDistinctFromPid initPoolWithExistingChain insPid := by
      intro k a ha hOwn hSz hMag
      have hMem := mkInsChain_mem' ha
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · decide +kernel
    have hSerEq : serializeTx initPoolWithExistingChain ms [insPayerKey] ix insPid =
        serializeTx (mkInsChain 10 initPoolPreFundedAccts) ms [insPayerKey] ix insPid := by
      refine serializeTx_congr_mkInsChain fun m hm => ?_
      simp only [ms, initPoolMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    have hOk0 : insCpiOk initPoolWithExistingChain insPid ms [insPayerKey] ix defaultCpiHandler = true := by
      have hEq : serializeTxWithCpi initPoolWithExistingChain ms [insPayerKey] ix insPid defaultCpiHandler =
          serializeTx (mkInsChain 10 initPoolPreFundedAccts) ms [insPayerKey] ix insPid := by
        unfold serializeTxWithCpi
        rw [hSerEq]
        rfl
      unfold insCpiOk
      rw [hEq]
      exact initPool_genesis_ok
    have hPoolPre : ∃ p, initPoolWithExistingChain.accts insInstantPoolKey = some p ∧
        p.owner = insPid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
        (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL := by
      refine ⟨existingPoolAcct, rfl, rfl, ?_, by decide +kernel⟩
      simp only [existingPoolAcct, mkCpiPoolAcct, size_patchFieldList]
      decide
    have hInvPre : ShareLedgerInv initPoolWithExistingChain insPid insInstantPoolKey [] := by
      refine ⟨List.nodup_nil, ?_, Nat.zero_le _⟩
      intro k hR
      obtain ⟨a, hLk, hOwn, _, hMag, _⟩ := isInsReceipt_true_iff.mp hR
      have hMem := mkInsChain_mem' hLk
      simp only [initPoolWithExistingAccts, initPoolPreFundedAccts, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hOwn (by decide)
      · exact absurd hMag (by decide +kernel)
    obtain ⟨keys', hInvPost⟩ :=
      share_ledger_genesis.2 initPoolWithExistingChain insPid insInstantPoolKey []
        ms [insPayerKey] ix defaultCpiHandler hS hL (by decide) hCD
        (fun _ hNe => absurd (by decide) hNe) (fun _ _ => rfl) hPoolPre hInvPre
    exact ⟨initPoolWithExistingChain, insPid, insInstantPoolKey, [], keys',
      ms, [insPayerKey], ix, hS, hL, by decide, hCD, by decide, by decide, hOk0, hPoolPre, hInvPre, hInvPost⟩
  · -- Part 3: Concrete passing `Op 2 Withdraw` preserving `ShareLedgerInv` under `CpiNoForgePid`
    let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
    have hInvPre : ShareLedgerInv cpiWithdrawFrontedChain insPid insInstantPoolKey [insReceiptKey] := by
      refine ⟨by decide, ?_, ?_⟩
      · intro k hR
        obtain ⟨a, hLk, hOwn, hSz, hMag, _⟩ := isInsReceipt_true_iff.mp hR
        have hMem := mkInsChain_mem' hLk
        simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hMag (by decide +kernel)
        · have hEqK : k = insReceiptKey := mkInsChain_key_eq hLk
          exact hEqK ▸ List.mem_cons_self
        all_goals exact absurd hOwn (by decide)
      · unfold liveReceiptSum receiptSharesOf isInsReceipt
        dsimp only [List.foldl]
        have hRLk : cpiWithdrawFrontedChain.accts insReceiptKey =
            some (mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0) := rfl
        rw [hRLk, wd_rec_acct, wd_pool_acct]
        decide +kernel
    have hPoolPre : ∃ p, cpiWithdrawFrontedChain.accts insInstantPoolKey = some p ∧
        p.owner = insPid ∧ InsPoolOff.size.toNat ≤ p.data.size ∧
        (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL := by
      refine ⟨mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId, rfl, rfl, ?_, by decide +kernel⟩
      simp only [mkCpiPoolAcct, size_patchFieldList]
      decide
    let wdMs := withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey
    obtain ⟨keys', hInvPost⟩ :=
      share_ledger_genesis.2 cpiWithdrawFrontedChain insPid insInstantPoolKey [insReceiptKey]
        wdMs [insOwnerKey] (withdrawIx 500) cpi
        (wdFixture_setup [insOwnerKey]) wdFixture_live (by decide) wdFixture_coreDist
        (fun _ _ => withdrawCoreCheckCpi_noForge insPid insCoreProgKey IxOp.withdrawInsurance 2_500)
        (fun _ h0 => absurd h0 (by decide)) hPoolPre hInvPre
    exact ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, [insReceiptKey], keys',
      wdMs, [insOwnerKey], withdrawIx 500, cpi,
      wdFixture_setup [insOwnerKey], wdFixture_live, by decide, wdFixture_coreDist,
      by decide, by decide,
      withdrawCoreCheckCpi_noForge insPid insCoreProgKey IxOp.withdrawInsurance 2_500,
      wdFixture_live_pass.1, hPoolPre, hInvPre, hInvPost⟩

private abbrev insReceipt2Key : Pubkey := ⟨49, 50, 51, 52⟩

private def cpiOtherReceiptAcct : ChainAcct :=
  ⟨insReceipt2Key, insPid, 1_500_000,
    patchFieldList InsRecOff.size.toNat
      [ (InsRecOff.magic.toNat, u32ToLeBytes MAGIC_INS_RECPT)
      , (InsRecOff.shares.toNat, u64ToLeBytes 500)
      , (InsRecOff.pool.toNat, pubkeyToBytes insInstantPoolKey)
      , (InsRecOff.owner.toNat, pubkeyToBytes insOtherKey)
      , (InsRecOff.lastDepositSlot.toNat, u64ToLeBytes 10)
      , (InsRecOff.startSlot.toNat, u64ToLeBytes 10)
      , (InsRecOff.minShares.toNat, u64ToLeBytes 500) ], false⟩

private def cpiFrameChain : Chain :=
  mkInsChain 80 (cpiLiquidityAccts 10_000 2_000 20_000 10_000 ++ [cpiOtherReceiptAcct])

theorem owner_only_receipt_frame_nv : OwnerOnlyReceiptFrameNV := by
  let cpi := withdrawCoreCheckCpi insCoreProgKey IxOp.withdrawInsurance 2_500
  let wdMs := withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
    insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey
  have hS : LocalTxSetup cpiFrameChain wdMs [insOwnerKey] (withdrawIx 500) insPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
        mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, cpiOtherReceiptAcct,
        size_patchFieldList]
      decide
  have hL : InsLive cpiFrameChain wdMs := by
    intro k _ a ha
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, cpiOtherReceiptAcct, insPoolRent]
  have hCD : CoreDistinctFromPid cpiFrameChain insPid := by
    intro k a ha hOwn hSz hMag
    have hMem := mkInsChain_mem' ha
    simp only [cpiLiquidityAccts, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact absurd hMag (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hMag (by decide +kernel)
  have hSerEq : serializeTx cpiFrameChain wdMs [insOwnerKey] (withdrawIx 500) insPid =
      serializeTx cpiWithdrawFrontedChain wdMs [insOwnerKey] (withdrawIx 500) insPid := by
    refine serializeTx_congr_mkInsChain fun m hm => ?_
    simp only [wdMs, withdrawMetas, depositMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have hOk : insCpiOk cpiFrameChain insPid wdMs [insOwnerKey] (withdrawIx 500) cpi = true := by
    unfold insCpiOk serializeTxWithCpi
    rw [hSerEq]
    exact wdFixture_check_ok
  have hRLk : cpiFrameChain.accts insReceipt2Key = some cpiOtherReceiptAcct := rfl
  have hROwn : cpiOtherReceiptAcct.owner = insPid := rfl
  have hRSz : cpiOtherReceiptAcct.data.size = InsRecOff.size.toNat := by
    simp only [cpiOtherReceiptAcct, size_patchFieldList]
  have hRMag : (InsReceiptView.readBytes cpiOtherReceiptAcct.data).magic = MAGIC_INS_RECPT := by
    decide +kernel
  have hRLam : cpiOtherReceiptAcct.lamports ≠ 0 := by decide
  have hNoSig : (InsReceiptView.readBytes cpiOtherReceiptAcct.data).owner ∉ [insOwnerKey] := by
    decide +kernel
  obtain ⟨rec', hPostLk, hPostOwn, hPostData⟩ :=
    owner_only_receipt_frame cpiFrameChain insPid insReceipt2Key cpiOtherReceiptAcct
      wdMs [insOwnerKey] (withdrawIx 500) cpi hS hL (by decide) hCD
      (fun _ h0 => absurd h0 (by decide)) hRLk hROwn hRSz hRMag hRLam hNoSig
  exact ⟨cpiFrameChain, insPid, insReceipt2Key, cpiOtherReceiptAcct, rec',
    wdMs, [insOwnerKey], withdrawIx 500, cpi,
    hS, hL, by decide, hCD, (fun _ h0 => absurd h0 (by decide)), hOk, hRLk, hROwn, hRSz, hRMag, hRLam, hNoSig,
    hPostLk, hPostOwn, hPostData⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
