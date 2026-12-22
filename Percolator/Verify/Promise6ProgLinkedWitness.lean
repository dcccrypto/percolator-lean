/-
  Percolator.Verify.Promise6ProgLinkedWitness — Concrete successful 2-level linked companion
  `MultiProgTxStep` witness (`InsuranceModule.dispatch` Op 2 → `Percolator.Core.dispatch` Op 9 →
  SPL Token v1) exercising the purely pre-state `LinkedInsWithdrawPre` branch of `progAdm`
  (ZERO `CoreRely`, ZERO existential post-state decomposition, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.PromiseCrossProgramAudit

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgLinkedWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.OpContractAuto LeanSVM.Verify.LinkedCpiAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Audit
open Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.Abi
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCrossProgram6
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgLinkedCpi
open Percolator.Verify.Promise6ProgCompiledRefinement Percolator.Verify.PromiseCrossProgramAudit
open Percolator.Verify.PromiseDelayedExitFwdKit

private theorem runInsLinked_eq_exec (c : Chain) (pid core : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) :
    executeChainTxnWithLinkedCpi c pid Prog.insurance.dispatch ms sg ix cpi [pubkeyToBytes core] =
      runInsLinked c pid core ms sg ix cpi := rfl

private theorem insLinkedOk_exists {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (h : insLinkedOk c pid core ms sg ix cpi = true) :
    ∃ t, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c ms sg ix pid cpi [pubkeyToBytes core]) = .ok () t ∧
      runInsLinked c pid core ms sg ix cpi = commitTx c ms sg t := by
  unfold insLinkedOk at h
  unfold runInsLinked
  cases hExec : InsuranceModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := [pubkeyToBytes core] } with
  | err _ _ =>
    rw [hExec] at h
    cases h
  | ok u t =>
    cases u
    exact ⟨t, hExec, by simp only [hExec]⟩

/-- Abstract linked-step lift: from purely pre-state `dexBucketVaultSolvent` +
    `InsWithdrawCorePreReady` + `Percolator6ChainRel` + `GlobalSafe`, constructs a genuine
    `MultiProgTxStep` via the `LinkedInsWithdrawPre` branch of `progAdm` and proves Core C13
    preservation plus exact `10_000 → 7_500` bucket debit (`c₁ ≠ c₀`). -/
theorem linked_multiProg_debit_step {w : TypedWorld} {extId : Prog → Pubkey}
    {pid core pool receipt owner dexKey mkt dest mint vaultKey tok : Pubkey}
    {tail : List TxAccMeta} {sg : List Pubkey} {c₀ : Chain} {s₀ : W}
    (hPid : extId .insurance = pid) (hCore : w.progId = core) (hDex : w.dexKey = dexKey)
    (hVault : w.vaultKey = vaultKey)
    (hPidCore : pid ≠ core) (hPidZero : pid ≠ Pubkey.zero) (hCoreSpl : core ≠ splTokenProgId)
    (hC13 : dexBucketVaultSolvent c₀ core dexKey vaultKey)
    (hPre : InsWithdrawCorePreReady c₀ pid core pool receipt owner dexKey mkt dest mint vaultKey
      tok tail sg 500 0 2_500)
    (hRel₀ : Percolator6ChainRel w c₀ s₀) (hSafe₀ : GlobalSafe 7 9 20000 s₀)
    (hBal0 : (dexOf (c₀.acctOrEmpty dexKey)).vaultBalance = 10_000)
    (hCap0 : (dexOf (c₀.acctOrEmpty dexKey)).totalCapital = 0)
    (hIns0 : (dexOf (c₀.acctOrEmpty dexKey)).totalInsurance = 10_000)
    (hBuf0 : (dexOf (c₀.acctOrEmpty dexKey)).totalBuffer = 0)
    (hRes0 : (dexOf (c₀.acctOrEmpty dexKey)).totalResidual = 0)
    (hRew0 : (dexOf (c₀.acctOrEmpty dexKey)).totalRewards = 0) :
    ∃ c₁ s₁,
      MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId) c₀ c₁ ∧
      dexBucketVaultSolvent c₁ w.progId w.dexKey w.vaultKey ∧
      Percolator6ChainRel w c₁ s₁ ∧ GlobalSafe 7 9 20000 s₁ ∧
      s₀.coreVault = 10_000 ∧ s₁.coreVault = 7_500 ∧
      s₀.insurance = 10_000 ∧ s₁.insurance = 7_500 ∧ c₁ ≠ c₀ := by
  subst hPid
  subst hCore
  subst hDex
  subst hVault
  obtain ⟨hOk, -, -, -, -, hDexPost, -, -, hMkLink⟩ :=
    insuranceWithdrawLinkedCoreCpi_full c₀ (extId .insurance) w.progId pool receipt owner w.dexKey
      mkt dest mint w.vaultKey tok tail sg 500 0 2_500 hC13 hPre
  have hLinkPre := hMkLink w rfl rfl rfl hPidCore hPidZero hCoreSpl
  let ms := insWithdrawLinkedMetas pool receipt owner w.dexKey mkt dest mint w.vaultKey tok
    w.progId tail
  let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes 500 ++ u64ToLeBytes 0⟩⟩
  let cpi := coreLinkedCpiRuntime (extId .insurance) w.progId
  let c₁ := executeChainTxnWithLinkedCpi c₀ (progIdOf w extId .insurance) Prog.insurance.dispatch
    ms sg ix cpi [pubkeyToBytes w.progId]
  have hStep : MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId) c₀ c₁ :=
    MultiProgTxStep.step .insurance
      (TxStep.tx c₀ ms sg ix cpi [pubkeyToBytes w.progId] hPre.setup.bounds (Or.inr hLinkPre))
  obtain ⟨hC13', s₁, hRel₁, hSafe₁, -, -⟩ :=
    percolator6_multiProg_preserves_c13 w extId (.snoc (.refl c₀) hStep) hRel₀ hSafe₀
  have hC1Eq : c₁ = runInsLinked c₀ (extId .insurance) w.progId ms sg ix cpi :=
    runInsLinked_eq_exec c₀ (extId .insurance) w.progId ms sg ix cpi
  have hDexBal1 : (Dex.readBytes (c₁.acctOrEmpty w.dexKey).data).vaultBalance = 7_500 := by
    rw [hC1Eq, hDexPost]
    change (dexOf (c₀.acctOrEmpty w.dexKey)).vaultBalance - 2_500 = 7_500
    rw [hBal0]
    rfl
  have hV0 : s₀.coreVault = 10_000 := by
    rw [hRel₀.coreVaultEq, hBal0]
    rfl
  have hI0 : s₀.insurance = 10_000 := by
    rw [hRel₀.insuranceEq, hIns0]
    rfl
  have hV1 : s₁.coreVault = 7_500 := by
    rw [hRel₁.coreVaultEq]
    exact congrArg UInt64.toNat hDexBal1
  have hNe : c₁ ≠ c₀ := by
    intro hEq
    rw [hEq] at hDexBal1
    change (dexOf (c₀.acctOrEmpty w.dexKey)).vaultBalance = 7_500 at hDexBal1
    rw [hBal0] at hDexBal1
    exact absurd hDexBal1 (by decide)
  have hIns1 : s₁.insurance = 7_500 := by
    have hBkt : s₁.userCash + s₁.insurance + s₁.buffer + s₁.payout + s₁.fee = 7_500 :=
      hV1 ▸ hSafe₁.bucketsConserved
    obtain ⟨t, ht, hRunC1⟩ := insLinkedOk_exists hOk
    have hC1t : c₁ = commitTx c₀ ms sg t := hC1Eq.trans hRunC1
    obtain ⟨-, -, p2, hPos, -, -, hCap1, hRes1, hRew1, hBkt1⟩ :=
      linkedInsWithdraw_preserves_inv_and_buckets hLinkPre ht hRel₀.inv
    rw [← hC1t] at hCap1 hRes1 hRew1 hBkt1
    have hU1 : s₁.userCash = 0 := by
      rw [hRel₁.userCashEq, hCap1, hCap0]
      rfl
    have hP1 : s₁.payout = 0 := by
      rw [hRel₁.payoutEq, hRes1, hRes0]
      rfl
    have hF1 : s₁.fee = 0 := by
      rw [hRel₁.feeEq, hRew1, hRew0]
      rfl
    have hB1 : s₁.buffer = 0 := by
      rcases hBkt1 with ⟨-, -, hBufEq⟩ | ⟨hPayBuf, -, -⟩
      · rw [hRel₁.bufferEq, hBufEq, hBuf0]
        rfl
      · rw [hBuf0] at hPayBuf
        have hZ : (0 : UInt64).toNat = 0 := rfl
        omega
    omega
  exact ⟨c₁, s₁, hStep, hC13', hRel₁, hSafe₁, hV0, hV1, hI0, hIns1, hNe⟩

/-- Concrete zero-fronted chain (`10_000` insurance, `0` fronted, `10_000` vault) for `MultiProgTxStep`. -/
def cpiWithdrawZeroFrontChain : Chain := mkInsChain 80 (cpiLiquidityAccts 10_000 0 20_000 10_000)

private theorem zeroFront_vaultOff : ConcreteIsOffCurvePda insVaultKey := by
  unfold ConcreteIsOffCurvePda ed25519IsOffCurve
  rw [ed25519IsOnCurve_eq_isOnCurveBytes]
  exact (wdWit_preReady_for 0 (Or.inr rfl)).dexReady.2.2.2.2.1

private theorem zeroFront_vaultDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT insDexKey insVaultBump) (pubkeyToBytes insCoreProgKey) =
      pubkeyToBytes insVaultKey := by
  have h := (wdWit_preReady_for 0 (Or.inr rfl)).dexReady.2.2.2.2.2
  have hD : (mkInsChain 80 (cpiLiquidityAccts 10_000 0 20_000 10_000)).acctOrEmpty insDexKey =
      mkCpiDexAcct 10_000 10_000 := rfl
  have hB : (Dex.readBytes (mkCpiDexAcct 10_000 10_000).data).vaultBump = insVaultBump := by
    decide +kernel
  rw [hD, hB] at h
  exact h

/-- Concrete `TypedWorld` on `insCoreProgKey` / `insDexKey` / `insVaultKey` for the linked witness. -/
def zeroFrontWorld : TypedWorld where
  progId := insCoreProgKey
  dexKey := insDexKey
  vaultKey := insVaultKey
  vaultBump := insVaultBump
  allowedSigners := fun _ => False
  allowedInboundPdas := fun _ => False
  hVaultOff := zeroFront_vaultOff
  hVaultNotInbound := False.elim
  hVaultDerived := zeroFront_vaultDerived
  vaultSeedDomain := fun s => s = pda3SeedsBytes TAG_DEX_VAULT insDexKey insVaultBump
  hVaultInDomain := rfl
  hVaultUnique := fun _ hs _ => hs
  hProgNe2022 := by decide

private theorem zeroFront_inv : zeroFrontWorld.Inv cpiWithdrawZeroFrontChain := by
  have hDL : cpiWithdrawZeroFrontChain.accts insDexKey = some (mkCpiDexAcct 10_000 10_000) := rfl
  have hVL : cpiWithdrawZeroFrontChain.accts insVaultKey =
      some (mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000) := rfl
  refine ⟨mkCpiDexAcct 10_000 10_000, mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000,
    hDL, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by
      unfold DexBucketsConserved
      decide +kernel,
    hVL, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro k a ha hIsM _
    have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.2.1 (by decide +kernel)
    · unfold MktGlobalInv
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel),
        fun _ => by decide +kernel, fun h => absurd h (by decide +kernel)⟩
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
    · exact absurd hIsM.1 (by decide)
  · intro k a ha hIsP _
    have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.2.1 (by decide +kernel)
    · exact absurd hIsP.2.1 (by decide +kernel)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)
    · exact absurd hIsP.1 (by decide)

private def zeroFrontS0 : W :=
  { coreVault := 10_000, userCash := 0, insurance := 10_000, buffer := 0, payout := 0, fee := 0,
    rules := 7, insFronted := 0, slot := 80, vShares := 0, vNav := 0, vQueued := 0,
    iShares := 2_000, iQueued := 0, iReserved := 0, rPool := 0, rClaimed := 0, rAuth := 9,
    gVault := 0, gEscrow := 0, gPassed := 0, gUnlockSlot := 0, mark := 1_000,
    maxMoveBps := 500, fundingRate := 0, fundingCap := 100, ammIm := 0, ammEquity := 0 }

private theorem zeroFront_dex_fields :
    let d := dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)
    d.vaultBalance = 10_000 ∧ d.totalCapital = 0 ∧ d.totalInsurance = 10_000 ∧
    d.totalBuffer = 0 ∧ d.totalResidual = 0 ∧ d.totalRewards = 0 := by
  have hD : cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000 := rfl
  rw [hD]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem zeroFront_rel0 :
    Percolator6ChainRel zeroFrontWorld cpiWithdrawZeroFrontChain zeroFrontS0 := by
  obtain ⟨hB, hC, hI, hBf, hRs, hRw⟩ := zeroFront_dex_fields
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, Nat.le_refl _⟩, zeroFront_inv, rfl⟩
  · change 10_000 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).vaultBalance.toNat
    rw [hB]
    rfl
  · change 0 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).totalCapital.toNat
    rw [hC]
    rfl
  · change 10_000 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).totalInsurance.toNat
    rw [hI]
    rfl
  · change 0 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).totalBuffer.toNat
    rw [hBf]
    rfl
  · change 0 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).totalResidual.toNat
    rw [hRs]
    rfl
  · change 0 = (dexOf (cpiWithdrawZeroFrontChain.acctOrEmpty insDexKey)).totalRewards.toNat
    rw [hRw]
    rfl

private theorem zeroFront_safe0 : GlobalSafe 7 9 20000 zeroFrontS0 :=
  ⟨rfl, rfl, ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩,
    ⟨Nat.le_refl _, rfl⟩, Nat.le_refl _, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **Concrete linked companion `MultiProgTxStep` witness**: executes real compiled
    `InsuranceModule.dispatch` Op 2 → `Percolator.Core.dispatch` Op 9 → SPL Token v1 inside
    `MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)` via the purely pre-state
    `LinkedInsWithdrawPre` branch, preserving Core C13 (`dexBucketVaultSolvent`) and `GlobalSafe`
    while genuinely debiting `coreVault` and `insurance` from `10_000` to `7_500` (`c₁ ≠ c₀`). -/
theorem insurance_linked_multiProg_witness :
    let w : TypedWorld := zeroFrontWorld
    let extId : Prog → Pubkey := fun _ => insPid
    let c₀ := cpiWithdrawZeroFrontChain
    ∃ c₁ s₀ s₁,
      Percolator6ChainRel w c₀ s₀ ∧ GlobalSafe 7 9 20000 s₀ ∧
      MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId) c₀ c₁ ∧
      dexBucketVaultSolvent c₁ w.progId w.dexKey w.vaultKey ∧
      Percolator6ChainRel w c₁ s₁ ∧ GlobalSafe 7 9 20000 s₁ ∧
      s₀.coreVault = 10_000 ∧ s₁.coreVault = 7_500 ∧
      s₀.insurance = 10_000 ∧ s₁.insurance = 7_500 ∧ c₁ ≠ c₀ := by
  obtain ⟨hB, hC, hI, hBf, hRs, hRw⟩ := zeroFront_dex_fields
  obtain ⟨c₁, s₁, hStep, hC13', hRel₁, hSafe₁, hV0, hV1, hI0, hI1, hNe⟩ :=
    linked_multiProg_debit_step (w := zeroFrontWorld) (extId := fun _ => insPid)
      rfl rfl rfl rfl (by decide) (by decide) (by decide)
      (wdWit_c13_for 0) (wdWit_preReady_for 0 (Or.inr rfl))
      zeroFront_rel0 zeroFront_safe0 hB hC hI hBf hRs hRw
  exact ⟨c₁, zeroFrontS0, s₁, zeroFront_rel0, zeroFront_safe0, hStep, hC13', hRel₁, hSafe₁,
    hV0, hV1, hI0, hI1, hNe⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgLinkedWitness.")

end Percolator.Verify.Promise6ProgLinkedWitness
