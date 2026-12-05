/-
  Percolator.Verify.HandlerFrames
  Master 21-Opcode + Dead-Op Dispatch Frame (`dispatch_chainStepSummary`):

  Combines:
    - `HandlerFramesA` (Ops 0, 2, 4, 5, 6, 7, 8, 9),
    - `HandlerFramesB` (Ops 10, 11, 12, 13, 14, 15, 16, 17 — incl. S1(a) Mode 0/1 Liquidate),
    - `HandlerFramesC` (Ops 18, 19, 21, 22, 23 under W2 `CpiPolicyAgave` + dead ops `1, 3, 20, ≥ 24`)

  into ONE master theorem `dispatch_chainStepSummary` discharging
  `Promises.PercolatorDispatchStepSummary df tcb` directly on compiled `Percolator.Program.dispatch`
  and `LeanSVM.Verify.executeChainTxnWithCpi`.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
-/
import Percolator.Verify.HandlerFramesA
import Percolator.Verify.HandlerFramesB
import Percolator.Verify.HandlerFramesC
import Percolator.Verify.Promises

namespace Percolator.Verify.HandlerFrames

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.Promises

private theorem packStepSummaryA
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {sPost : SvmState}
    (h : ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2)) :
    Nonempty (PercolatorStepSummary df c (commitTx c metas signers sPost) signers) := by
  rcases h with ⟨sum, _, _, hStay, hNoDef, hNoNone⟩
  exact ⟨{
    core := sum
    noNoneToLiveMkt := hNoNone
    liveMktStayOrClose := hStay
    noDeficitWithoutShortfall := fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 =>
      False.elim (hNoDef m a1 a2 h1 h2 hL1 hL2 hD1 hD2)
  }⟩

private theorem packStepSummaryB
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {sPost : SvmState}
    (h : ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2)) :
    Nonempty (PercolatorStepSummary df c (commitTx c metas signers sPost) signers) := by
  rcases h with ⟨sum, hStay, hNoDef, hNoNone⟩
  exact ⟨{
    core := sum
    noNoneToLiveMkt := hNoNone
    liveMktStayOrClose := hStay
    noDeficitWithoutShortfall := hNoDef
  }⟩

private theorem packStepSummaryC
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {sPost : SvmState}
    (sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers)
    (hLife :
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall)) :
    Nonempty (PercolatorStepSummary df c (commitTx c metas signers sPost) signers) :=
  ⟨{
    core := sum
    noNoneToLiveMkt := hLife.1
    liveMktStayOrClose := hLife.2.1
    noDeficitWithoutShortfall := hLife.2.2
  }⟩

private theorem defaultCpi_of_ne_op23
    {hCpi : VerifyCpiHandler} {ix : ByteArray}
    (hOpMode : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher))
    (hNe : byteArrayRead ix 0 ≠ IxOp.tradeWithMatcher) :
    hCpi = defaultCpiHandler := by
  rcases hOpMode with hDef | ⟨_, hEq⟩
  · exact hDef
  · exact absurd hEq hNe

/-- **Master 21-Opcode + Dead-Op Dispatch Frame (`dispatch_chainStepSummary`)**:
    For EVERY transaction targeting `Percolator.Program.dispatch` under Agave `AgaveTxBounds`
    and W2 `CpiPolicyAgave` (`defaultCpiHandler` on all opcodes, or ANY `CpiPolicyAgave`
    external matcher handler on Op 23), `executeChainTxnWithCpi` produces a complete
    `Promises.PercolatorStepSummary` covering all 21 live opcodes and dead opcodes. -/
theorem dispatch_chainStepSummary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    PercolatorDispatchStepSummary df tcb := by
  intro c metas signers ix hCpi hNoVault hB hPol hOpMode
  unfold executeChainTxnWithCpi
  dsimp only
  cases hDisp : Program.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) with
  | err _ _ =>
    exact ⟨PercolatorStepSummary.ofAcctsEq df signers (fun _ => rfl)⟩
  | ok u sPost =>
    cases u
    have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
    unfold Program.dispatch at hDisp
    rw [bind_ok_iff] at hDisp
    rcases hDisp with ⟨⟨n, acc0, ixSl, progId⟩, s1, hParse, hRest⟩
    rw [hv.parseIxOnly_valid] at hParse
    cases hParse
    rw [bind_ok_iff] at hRest
    rcases hRest with ⟨u1, s1', hReq, hRest⟩
    cases u1
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hLenGe1
      simp only [SolanaM.pure] at hReq; cases hReq
      have hIxPos : 1 ≤ ix.size := by
        have hSzLt : ix.size < 2 ^ 64 := by
          have := hB.2.2; omega
        have hToNat : (UInt64.ofNat ix.size).toNat = ix.size := by
          simp [Nat.mod_eq_of_lt hSzLt]
        have hGe : 1 ≤ (UInt64.ofNat ix.size).toNat := by
          have h1 := of_decide_eq_true hLenGe1
          simpa [UInt64.le_iff_toNat_le] using h1
        omega
      rw [bind_ok_iff] at hRest
      rcases hRest with ⟨op, s2, hLoadOp, hBranch⟩
      have hOpEq : op = byteArrayRead ix 0 ∧ s2 = serializeTxWithCpi c metas signers ix df.percProgId hCpi := by
        unfold loadU8 at hLoadOp
        cases hLoadOp
        have hByte : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = byteArrayRead ix 0 := by
          rw [u64_add_0]
          have hMemEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem =
              (serializeTx c metas signers ix df.percProgId).mem := rfl
          have hb := serializeTx_ix_byte c metas signers ix df.percProgId hB.2.2 (i := 0) hIxPos
          unfold SvmState.readU8
          rw [hMemEq]
          simpa [u64_add_0] using hb
        exact ⟨hByte, rfl⟩
      rcases hOpEq with ⟨rfl, rfl⟩
      -- Case-split across all 21 live opcodes + dead fallback
      by_cases h0 : byteArrayRead ix 0 == IxOp.initDex
      · simp only [h0, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h0]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op0_initDex_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h2 : byteArrayRead ix 0 == IxOp.createMarket
      · simp only [h2, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h2]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op2_createMarket_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h4 : byteArrayRead ix 0 == IxOp.updateOracle
      · simp only [h4, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h4]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op4_updateOracle_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h5 : byteArrayRead ix 0 == IxOp.initPortfolio
      · simp only [h5, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h5]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op5_initPortfolio_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h6 : byteArrayRead ix 0 == IxOp.depositCollateral
      · simp only [h6, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h6]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op6_depositCollateral_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h6, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h7 : byteArrayRead ix 0 == IxOp.withdrawCollateral
      · simp only [h7, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h7]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op7_withdrawCollateral_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h7, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h8 : byteArrayRead ix 0 == IxOp.depositInsurance
      · simp only [h8, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h8]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op8_depositInsurance_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h8, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h9 : byteArrayRead ix 0 == IxOp.withdrawInsurance
      · simp only [h9, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h9]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryA (HandlerFramesA.op9_withdrawInsurance_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h9, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h10 : byteArrayRead ix 0 == IxOp.refreshLeg
      · simp only [h10, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h10]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op10_refreshLeg_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h10, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h11 : byteArrayRead ix 0 == IxOp.trade
      · simp only [h11, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h11]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op11_trade_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h11, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h12 : byteArrayRead ix 0 == IxOp.liquidate
      · simp only [h12, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h12]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op12_liquidate_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h12, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h13 : byteArrayRead ix 0 == IxOp.clearDeadLeg
      · simp only [h13, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h13]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op13_clearDeadLeg_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h13, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h14 : byteArrayRead ix 0 == IxOp.startWindDown
      · simp only [h14, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h14]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op14_startWindDown_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h14, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h15 : byteArrayRead ix 0 == IxOp.forceClosePair
      · simp only [h15, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h15]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op15_forceClosePair_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h15, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h16 : byteArrayRead ix 0 == IxOp.resolveMarket
      · simp only [h16, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h16]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op16_resolveMarket_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h16, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h17 : byteArrayRead ix 0 == IxOp.claimResolved
      · simp only [h17, ↓reduceIte] at hBranch
        have hDef := defaultCpi_of_ne_op23 hOpMode (by rw [beq_iff_eq.mp h17]; decide)
        subst hDef; rw [serializeTxWithCpi_default] at hBranch
        exact packStepSummaryB (HandlerFramesB.op17_claimResolved_summary df tcb c metas signers ix sPost hNoVault hB hBranch)
      simp only [h17, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h18 : byteArrayRead ix 0 == IxOp.tombstoneMarket
      · simp only [h18, ↓reduceIte] at hBranch
        exact packStepSummaryC
          (HandlerFramesC.op18_tombstoneMarket_summary df c metas signers ix hCpi hB hBranch)
          (HandlerFramesC.op18_mktLifecycle df c metas signers ix hCpi hB hBranch)
      simp only [h18, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h19 : byteArrayRead ix 0 == IxOp.closeAccount
      · simp only [h19, ↓reduceIte] at hBranch
        exact packStepSummaryC
          (HandlerFramesC.op19_closeAccount_summary df c metas signers ix hCpi hB hBranch)
          (HandlerFramesC.op19_mktLifecycle df c metas signers ix hCpi hB hBranch)
      simp only [h19, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h21 : byteArrayRead ix 0 == IxOp.claimReward
      · simp only [h21, ↓reduceIte] at hBranch
        have hVaultUnique : ∀ (otherKey : Pubkey) (otherBump : UInt8),
            pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
              pubkeyToBytes df.vaultPdaKey → otherKey = df.dexKey :=
          fun otherKey otherBump hEq =>
            (tcb.vaultPdaTargetSeedUnique otherKey otherBump (hEq.trans tcb.vaultPdaDerived.symm)).1
        exact packStepSummaryC
          (HandlerFramesC.op21_claimReward_summary df c metas signers ix hCpi hPol hB hNoVault hVaultUnique hBranch)
          (HandlerFramesC.op21_mktLifecycle df c metas signers ix hCpi hPol hB hNoVault hVaultUnique hBranch)
      simp only [h21, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h22 : byteArrayRead ix 0 == IxOp.setPortfolioMatcher
      · simp only [h22, ↓reduceIte] at hBranch
        exact packStepSummaryC
          (HandlerFramesC.op22_setPortfolioMatcher_summary df c metas signers ix hCpi hB hBranch)
          (HandlerFramesC.op22_mktLifecycle df c metas signers ix hCpi hB hBranch)
      simp only [h22, Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases h23 : byteArrayRead ix 0 == IxOp.tradeWithMatcher
      · simp only [h23, ↓reduceIte] at hBranch
        exact packStepSummaryC
          (HandlerFramesC.op23_tradeWithMatcher_summary df c metas signers ix hCpi hPol hB hBranch)
          (HandlerFramesC.op23_mktLifecycle df c metas signers ix hCpi hPol hB hBranch)
      simp only [h23, Bool.false_eq_true, ↓reduceIte] at hBranch
      simp [SolanaM.fail] at hBranch
    · simp only [SolanaM.fail] at hReq; cases hReq

end Percolator.Verify.HandlerFrames
