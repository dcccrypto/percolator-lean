import Percolator.Core.Audit.Ledger
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.LedgerTraceOpAccounting

/-!
# Percolator.Core.Proofs.LedgerC13

Kernel-pure proofs for **C13 (`CoreBucketVaultLedger`)** and the shared 21-opcode step preservation
bridge (`core_step_preserves_ledger`) over REAL compiled `Percolator.Core.dispatch`:
1. Exact equivalence between `coreChainLedgerInv` (`Audit/Ledger.lean`) and `TypedWorld.Inv`
   (`CustodyInv ChainAcct.isInitSplTokenV1`).
2. On-the-fly `TypedWorld` construction from `vaultPdaScoped` + `vaultKey ∉ sg` + `pid ≠ splToken2022ProgId`.
3. Universal all-opcode step preservation (`core_step_preserves_ledger`) discharging all 21 live
   Core opcodes via `PromiseCoreWaveHandlersLiq.core_wave_handlers` (plus dead/failing ops via rollback).
4. `InitDex` Genesis (`coreBucketVaultLedger_genesis`) and full `coreBucketVaultLedger_proved`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersLiq
open Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceInitDexAccounting
open Percolator.Verify.LedgerTraceOpAccounting

/-! ### 1. Exact Equivalence: `coreChainLedgerInv` ↔ `CustodyInv ChainAcct.isInitSplTokenV1` -/

theorem sumActiveLegField_eq_legSum (f : Leg → UInt64) (a : ChainAcct) :
    sumActiveLegField f a.data = legSum f a := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl (fun s j =>
        let l := legAt a.data j
        if l.active = 0 then s else s + (f l).toNat) acc =
      acc + (ls.map fun j =>
        if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat).sum := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      change (if (legOf a j).active = 0 then acc else acc + (f (legOf a j)).toNat) + _ =
        acc + ((if (legOf a j).active = 0 then 0 else (f (legOf a j)).toNat) + _)
      by_cases ha : (legOf a j).active = 0
      · simp [ha]
      · simp [ha]
        omega
  unfold sumActiveLegField legSum
  rw [hAux, Nat.zero_add]

theorem pflTotalsExact_iff_mmMargin (a : ChainAcct) :
    pflTotalsExact a.data ↔ PflMmExact a ∧ PflMarginExact a := by
  unfold pflTotalsExact PflMmExact PflMarginExact PflFlatZero LegFlatZero
  rw [sumActiveLegField_eq_legSum, sumActiveLegField_eq_legSum, sumActiveLegField_eq_legSum]
  constructor
  · rintro ⟨hL, hM, hI, hF⟩
    exact ⟨hL, hM, hI, fun j hj hf =>
      let ⟨hl, hm, hi⟩ := hF j hj hf
      ⟨hm, hi, hl⟩⟩
  · rintro ⟨hL, hM, hI, hF⟩
    exact ⟨hL, hM, hI, fun j hj hf =>
      let ⟨hm, hi, hl⟩ := hF j hj hf
      ⟨hl, hm, hi⟩⟩

theorem dexBucketSum_eq_conserved (d : Dex) :
    dexBucketSum d = d.vaultBalance.toNat ↔ DexBucketsConserved d := Iff.rfl

theorem coreChainLedgerInv_iff_custodyInv (c : Chain) (pid dexKey vaultKey : Pubkey) :
    coreChainLedgerInv c pid dexKey vaultKey ↔
      CustodyInv ChainAcct.isInitSplTokenV1 pid vaultKey c dexKey := by
  constructor
  · rintro ⟨⟨dA, vA, hD, hDOwn, hDSz, hDMag, hDVp, hDBuk, hV, hVOwn, hVSz, hVSt,
        hVMint, hVSOwn, hVDel, hVCls, hVLe, _⟩, hMkts, hPfls⟩
    refine ⟨dA, vA, hD, ⟨hDOwn, hDSz, hDMag⟩, hDVp, hDBuk, hV, ⟨hVOwn, hVSz, hVSt⟩,
      hVMint, hVSOwn, hVDel, hVCls, hVLe, ?_, ?_⟩
    · intro k a ha ⟨hO, hS, hM⟩ hDx
      exact hMkts k a ha hO hS hM hDx
    · intro k a ha ⟨hO, hS, hM⟩ hDx
      rw [portfolioLayout_totalSize] at hS
      exact (pflTotalsExact_iff_mmMargin a).mp (hPfls k a ha hO hS hM hDx)
  · rintro ⟨dA, vA, hD, ⟨hDOwn, hDSz, hDMag⟩, hDVp, hDBuk, hV, ⟨hVOwn, hVSz, hVSt⟩,
      hVMint, hVSOwn, hVDel, hVCls, hVLe, hMkts, hPfls⟩
    refine ⟨⟨dA, vA, hD, hDOwn, hDSz, hDMag, hDVp, hDBuk, hV, hVOwn, hVSz, hVSt,
        hVMint, hVSOwn, hVDel, hVCls, hVLe, Nat.le_trans (Nat.le_of_eq hDBuk) hVLe⟩, ?_, ?_⟩
    · intro k a ha hO hS hM hDx
      exact hMkts k a ha ⟨hO, hS, hM⟩ hDx
    · intro k a ha hO hS hM hDx
      exact (pflTotalsExact_iff_mmMargin a).mpr
        (hPfls k a ha ⟨hO, hS.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm), hM⟩ hDx)

/-! ### 2. Single-Transaction Scoped `TypedWorld` & Universal All-Op Preservation -/

private def scopedTypedWorld (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8)
    (ms : List TxAccMeta) (hNe22 : pid ≠ splToken2022ProgId)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) : TypedWorld where
  progId := pid
  dexKey := dexKey
  vaultKey := vaultKey
  vaultBump := vaultBump
  allowedSigners := fun k => k ≠ vaultKey
  allowedInboundPdas := fun k => k ≠ vaultKey
  hVaultOff := (concreteIsOffCurvePda_iff_isOffCurveBytes vaultKey).mpr hSc.1
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := hSc.2.1
  vaultSeedDomain := fun seeds =>
    (∃ b : UInt8, seeds = dexVaultSeeds dexKey b) ∨
    (∃ m b, ms[0]? = some m ∧ seeds = dexVaultSeeds m.key b)
  hVaultInDomain := Or.inl ⟨vaultBump, rfl⟩
  hVaultUnique := by
    intro otherSeeds hDom hDer
    rcases hDom with ⟨b, rfl⟩ | ⟨m, b, hm, rfl⟩
    · exact congrArg (dexVaultSeeds dexKey) (hSc.2.2.1 b hDer)
    · obtain ⟨hEqK, hEqB⟩ := hSc.2.2.2 m b hm hDer
      rw [hEqK, hEqB]
      rfl
  hProgNe2022 := hNe22

private theorem extendedSignerOk_of_not_mem (vaultKey : Pubkey) {sg : List Pubkey}
    (hNot : vaultKey ∉ sg) :
    ExtendedSignerOk ConcreteIsOffCurvePda (fun k => k ≠ vaultKey) (fun k => k ≠ vaultKey) sg := by
  intro k hk
  have hNe : k ≠ vaultKey := fun h => hNot (h ▸ hk)
  by_cases hOff : ConcreteIsOffCurvePda k
  · exact Or.inr ⟨hNe, hOff⟩
  · exact Or.inl ⟨hNe, hOff⟩

private theorem transferFunds_of_vaultLive {c : Chain} {ms : List TxAccMeta}
    (hLive : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hLive.1, hLive.2⟩

private theorem stepScope_of_scoped {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {c : Chain} {ms : List TxAccMeta} (hNe22 : pid ≠ splToken2022ProgId)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) (hLive : VaultLive c ms) (o : LiveOp) :
    (scopedTypedWorld pid dexKey vaultKey vaultBump ms hNe22 hSc).StepScope o c ms :=
  ⟨transferFunds_of_vaultLive hLive, fun _ hi bump =>
    Or.inr ⟨ms[0]'hi, bump, by simp [hi], rfl⟩⟩

private theorem liveOp_isOutflow_eq_false_of_not {o : LiveOp}
    (hNot : ¬ isCoreOutflowOp o.code) : o.isOutflow = false := by
  cases o
  all_goals first
    | rfl
    | exact absurd (by
        unfold isCoreOutflowOp LiveOp.code
        decide) hNot

/-- Exact equivalence between pure-SDK `token2022CpiIsolated` and `Token2022NoOwnerEscalation`. -/
theorem token2022CpiIsolated_iff (pid : Pubkey) (h : VerifyCpiHandler) :
    token2022CpiIsolated h ↔ Token2022NoOwnerEscalation pid h :=
  ⟨fun hIso mem mem' inv h22 hOk =>
    let ⟨hM, hD⟩ := hIso mem mem' inv h22 hOk
    ⟨hM, hD⟩,
   fun hEsc mem mem' inv h22 hOk =>
    let f := hEsc mem mem' inv h22 hOk
    ⟨f.metadata, f.dataOnly⟩⟩

/-- `defaultCpiHandler` vacuously satisfies `token2022CpiIsolated` (it rejects Token-2022). -/
theorem token2022CpiIsolated_default : token2022CpiIsolated defaultCpiHandler :=
  (token2022CpiIsolated_iff Pubkey.zero defaultCpiHandler).mpr
    (defaultCpiHandler_token2022NoOwnerEscalation Pubkey.zero)

/-- **Universal 21-Opcode + Op 23 + Dead/Failing-Tx Core Ledger Step Preservation (`runCoreWithCpi`):**
    Every `runCoreWithCpi` step on REAL `Percolator.Core.dispatch` under ANY `CpiPolicyAgave` and
    `token2022CpiIsolated` handler — covering all 21 live Core opcodes **including Op 23
    (`TradeWithMatcher`)** plus dead/failing opcodes — preserves `coreChainLedgerInv` (C13
    bucket↔vault solvency + market risk invariant + C14 `pflTotalsExact` on all portfolios),
    the vault-flow inequality, and SPL vault non-decrease for non-outflow opcodes. -/
theorem core_step_preserves_ledger_withCpi {c : Chain} {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey)
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms)
    (hPol : CpiPolicyAgave pid hCpi) (h22 : token2022CpiIsolated hCpi)
    (hNe22 : pid ≠ splToken2022ProgId) (hNoVaultSg : vaultKey ∉ sg)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) :
    let c' := runCoreWithCpi c pid ms sg ix hCpi
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat) := by
  let w := scopedTypedWorld pid dexKey vaultKey vaultBump ms hNe22 hSc
  cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
  | err e sPost =>
    have hEq : runCoreWithCpi c pid ms sg ix hCpi = c := by
      unfold runCoreWithCpi executeChainTxnWithCpi
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c) = c
      rw [hDisp]
    dsimp only
    rw [hEq]
    exact ⟨hInv, hInv.1, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | ok u post =>
    cases u
    have hEq : runCoreWithCpi c pid ms sg ix hCpi = commitTx c ms sg post := by
      unfold runCoreWithCpi executeChainTxnWithCpi
      change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c) = commitTx c ms sg post
      rw [hDisp]
    obtain ⟨o, hCode, hHand⟩ := routeOK hB hDisp
    have hWInv : w.Inv c := (coreChainLedgerInv_iff_custodyInv c pid dexKey vaultKey).mp hInv
    have hFacts := (core_wave_handlers w).get o c ms sg ix hCpi post
      hB hWInv hPol ((token2022CpiIsolated_iff pid hCpi).mp h22)
      (extendedSignerOk_of_not_mem vaultKey hNoVaultSg) hHand
      (stepScope_of_scoped hNe22 hSc hLive o)
    have hInv' : coreChainLedgerInv (commitTx c ms sg post) pid dexKey vaultKey :=
      (coreChainLedgerInv_iff_custodyInv (commitTx c ms sg post) pid dexKey vaultKey).mpr hFacts.1
    dsimp only
    rw [hEq]
    refine ⟨hInv', hInv'.1, hFacts.2.2.1, fun hNonOut => ?_⟩
    have hNotOutOp : ¬ isCoreOutflowOp o.code := by
      rcases hNonOut with hZero | hNot
      · have hB0 : byteArrayRead ix 0 = 0 := by
          unfold byteArrayRead
          simp [hZero]
        rw [← hCode, hB0]
        unfold isCoreOutflowOp
        decide
      · rw [← hCode]
        exact hNot
    exact hFacts.2.2.2 (liveOp_isOutflow_eq_false_of_not hNotOutOp)

/-- Specialization of `core_step_preserves_ledger_withCpi` to `defaultCpiHandler` (`runCore`). -/
theorem core_step_preserves_ledger {c : Chain} {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey)
    (hSetup : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms)
    (hNe22 : pid ≠ splToken2022ProgId) (hNoVaultSg : vaultKey ∉ sg)
    (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms) :
    let c' := runCore c pid ms sg ix
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat) :=
  core_step_preserves_ledger_withCpi hInv hSetup.bounds hLive
    (defaultCpiHandler_satisfies_cpiPolicyAgave pid) token2022CpiIsolated_default hNe22 hNoVaultSg hSc

/-! ### 3. C13 Master Theorem (`CoreBucketVaultLedger`) & `CoreAuditReachable` Invariant -/

theorem auditLedgerFunds_iff_ledgerFunds (c : Chain) :
    auditLedgerFunds c ↔ LedgerFunds c :=
  ⟨fun ⟨hL, hB⟩ => ⟨hL, fun k a ha ⟨hO, hS, hN⟩ => hB k a ha hO hS hN⟩,
   fun ⟨hL, hB⟩ => ⟨hL, fun k a ha hO hS hN => hB k a ha ⟨hO, hS, hN⟩⟩⟩

theorem vaultLive_of_auditLedgerFunds {c : Chain} (hF : auditLedgerFunds c) (ms : List TxAccMeta) :
    VaultLive c ms :=
  ⟨fun k _ a ha => hF.1 k a ha, fun k _ a ha hO hS hN => hF.2 k a ha hO hS hN⟩

private theorem emptyAccountsRemoved_eq (raw : Chain) : emptyAccountsRemoved raw = reapLedger raw := rfl

private theorem zeroData_readU32 {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hb : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j =>
    if hj : j < a.data.size then hZ j hj
    else by
      unfold byteArrayRead
      simp [hj]
  unfold byteArrayReadU32
  rw [hb 0, hb 1, hb 2, hb 3]
  decide

/-- A step of another program keeps the Core ledger invariant once the vault survives it. -/
private theorem external_preserves_ledger {pid dexKey vaultKey ext : Pubkey} {c raw : Chain}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey) (hFunds : auditLedgerFunds c)
    (hNePid : ext ≠ pid) (hRun : anyoneButVaultStep vaultKey ext c raw)
    (hVault : ∀ vA, c.accts vaultKey = some vA → vA.owner = splTokenProgId → vA.data.size = 165 →
      vA.splState = 1 → vA.splOwner = vaultKey → vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 →
      ∃ vA', (reapLedger raw).accts vaultKey = some vA' ∧ vA'.owner = splTokenProgId ∧
        vA'.data.size = 165 ∧ vA'.splState = 1 ∧ vA'.splMint = vA.splMint ∧
        vA'.splOwner = vaultKey ∧ vA'.splDelegateOpt = 0 ∧ vA'.splCloseAuthOpt = 0 ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat) :
    coreChainLedgerInv (reapLedger raw) pid dexKey vaultKey := by
  obtain ⟨⟨dA, vA, hD, hDOwn, hDSz, hDMag, hDVp, hDBuk, hV, hVOwn, hVSz, hVSt,
    hVMint, hVSOwn, hVDel, hVCls, hVLe, hSum⟩, hMkts, hPfls⟩ := hInv
  obtain ⟨lam, hLam, hD'⟩ := hRun.ownerRule dexKey dA hD (hDOwn ▸ hNePid.symm)
  have hLamNe : lam ≠ 0 := fun h => by
    subst h
    exact hFunds.1 _ _ hD (UInt64.toNat_inj.mp (Nat.le_zero.mp hLam))
  obtain ⟨vA', hV', hVOwn', hVSz', hVSt', hVMint', hVSOwn', hVDel', hVCls', hVGe⟩ :=
    hVault vA hV hVOwn hVSz hVSt hVSOwn hVDel hVCls
  have kept : ∀ k a, (reapLedger raw).accts k = some a → a.owner = pid →
      byteArrayReadU32 a.data 0 ≠ 0 → ∃ a0, c.accts k = some a0 ∧ a0.owner = pid ∧ a0.data = a.data := by
    intro k a ha hOwn hMag
    have hRaw := (reapLedger_some.mp ha).1
    cases h0 : c.accts k with
    | none =>
      exact absurd (zeroData_readU32 (hRun.assignZeroInit pid k a hNePid.symm (Or.inl h0) hRaw hOwn)) hMag
    | some a0 =>
      by_cases hOwn0 : a0.owner = pid
      · obtain ⟨lam0, _, hPost⟩ := hRun.ownerRule k a0 h0 (hOwn0 ▸ hNePid.symm)
        cases Option.some.inj (hPost.symm.trans hRaw)
        exact ⟨a0, rfl, hOwn0, rfl⟩
      · exact absurd (zeroData_readU32 (hRun.assignZeroInit pid k a hNePid.symm
          (Or.inr ⟨a0, h0, hOwn0⟩) hRaw hOwn)) hMag
  refine ⟨⟨{ dA with lamports := lam }, vA', reapLedger_some.mpr ⟨hD', hLamNe⟩, hDOwn, hDSz, hDMag,
    hDVp, hDBuk, hV', hVOwn', hVSz', hVSt', hVMint'.trans hVMint, hVSOwn', hVDel', hVCls',
    Nat.le_trans hVLe hVGe, Nat.le_trans hSum hVGe⟩, ?_, ?_⟩
  · intro k a ha hOwn hSz hMag hDx
    have hNz : byteArrayReadU32 a.data 0 ≠ 0 := by
      intro h
      have hM : byteArrayReadU32 a.data 0 = MAGIC_MARKET := hMag
      exact absurd (hM.symm.trans h) (by decide)
    obtain ⟨a0, h0, hOwn0, hData⟩ := kept k a ha hOwn hNz
    exact hData ▸ hMkts k a0 h0 hOwn0 (hData ▸ hSz) (hData ▸ hMag) (hData ▸ hDx)
  · intro k a ha hOwn hSz hMag hDx
    have hNz : byteArrayReadU32 a.data 0 ≠ 0 := by
      intro h
      have hM : byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO := hMag
      exact absurd (hM.symm.trans h) (by decide)
    obtain ⟨a0, h0, hOwn0, hData⟩ := kept k a ha hOwn hNz
    exact hData ▸ hPfls k a0 h0 hOwn0 (hData ▸ hSz) (hData ▸ hMag) (hData ▸ hDx)

/-- The `otherProgram` and `splToken` steps keep funds and the ledger invariant. -/
private theorem otherProgram_preserves {pid dexKey vaultKey ext : Pubkey} {c raw : Chain}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey) (hFunds : auditLedgerFunds c)
    (hNePid : ext ≠ pid) (hNeSpl : ext ≠ splTokenProgId)
    (hRun : anyoneButVaultStep vaultKey ext c raw) :
    auditLedgerFunds (reapLedger raw) ∧ coreChainLedgerInv (reapLedger raw) pid dexKey vaultKey := by
  refine ⟨(auditLedgerFunds_iff_ledgerFunds _).mpr
    (((auditLedgerFunds_iff_ledgerFunds c).mp hFunds).reap (hRun.native_of_ne hNeSpl)), ?_⟩
  refine external_preserves_ledger hInv hFunds hNePid hRun fun vA hV hO hS hSt hSO hD hC => ?_
  obtain ⟨lam, hLam, hV'⟩ := hRun.ownerRule vaultKey vA hV (hO ▸ hNeSpl.symm)
  have hLamNe : lam ≠ 0 := fun h => by
    subst h
    exact hFunds.1 _ _ hV (UInt64.toNat_inj.mp (Nat.le_zero.mp hLam))
  exact ⟨{ vA with lamports := lam }, reapLedger_some.mpr ⟨hV', hLamNe⟩, hO, hS, hSt, rfl, hSO, hD, hC,
    Nat.le_refl _⟩

private theorem splToken_preserves {pid dexKey vaultKey : Pubkey} {c raw : Chain}
    (hInv : coreChainLedgerInv c pid dexKey vaultKey) (hFunds : auditLedgerFunds c)
    (hNePid : splTokenProgId ≠ pid)
    (hRun : anyoneButVaultStep vaultKey splTokenProgId c raw)
    (hSpl : splTokenLamportRule vaultKey c raw) :
    auditLedgerFunds (reapLedger raw) ∧ coreChainLedgerInv (reapLedger raw) pid dexKey vaultKey := by
  refine ⟨hSpl.2 hFunds, ?_⟩
  refine external_preserves_ledger hInv hFunds hNePid hRun fun vA hV hO hS hSt hSO hD hC => ?_
  obtain ⟨sg, hSg, hRule⟩ := hRun.splTokenRule rfl
  have hNot : vaultKey ∉ sg := fun h => hSg vaultKey h (Or.inr ⟨not_false, fun hNe => hNe rfl⟩)
  rcases hRule vaultKey vA hV ⟨hO, hS, hSt⟩ with
    ⟨a', hPost, hInit, hMint, hOwner, hDel, _, hCls, _, hGe⟩ | h | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨a', reapLedger_some.mpr ⟨hPost, hSpl.1 vaultKey vA a' hV ⟨hO, hS, hSt⟩ hSO hD hC hPost⟩,
      hInit.1, hInit.2.1, hInit.2.2, hMint, hOwner.trans hSO, hDel.trans hD, hCls.trans hC, hGe⟩
  · exact absurd (hSO ▸ h) hNot
  · exact absurd hD h
  · exact absurd hC h

theorem coreAuditReachable_ne22 {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8} {c0 c : Chain}
    (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c) :
    pid ≠ splToken2022ProgId := by
  induction hReach with
  | genesis _ hNe22 => exact hNe22
  | idle _ _ ih => exact ih
  | coreStep _ _ _ _ hNe22 => exact hNe22
  | otherProgram _ _ _ _ ih => exact ih
  | splToken _ _ _ _ ih => exact ih

private theorem coreBucketVaultLedger_genesis :
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → Live c ms →
      0 < ix.size → byteArrayRead ix 0 = IxOp.initDex → coreOk c pid ms sg ix = true →
      ∃ dex admin mint vault tokProg sysProg rest d' v',
        ms = dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest ∧
        let c' := runCore c pid ms sg ix
        c'.accts dex.key = some d' ∧ c'.accts vault.key = some v' ∧
        let b1 := Dex.readBytes d'.data
        b1.vaultBalance = 0 ∧ b1.totalCapital = 0 ∧ b1.totalInsurance = 0 ∧
        b1.totalResidual = 0 ∧ b1.totalRewards = 0 ∧ b1.totalBuffer = 0 ∧
        dexBucketSum b1 = 0 ∧ 0 ≤ v'.splAmount.toNat ∧
        dexBucketVaultSolvent c' pid dex.key vault.key ∧
        ((∀ k a, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key → c.accts k = some a →
            a.owner = pid →
            ((a.data.size = Market.size.toNat ∧ (Market.readBytes a.data).magic = MAGIC_MARKET →
                (Market.readBytes a.data).dex ≠ dex.key) ∧
             (a.data.size = PflOff.size.toNat ∧ (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
                (PortfolioHeader.readBytes a.data).dex ≠ dex.key))) →
          (∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
            c.accts k = none → metaIsWritable ms k = false) →
          (c'.accts admin.key = none ∨ ∀ aA, c'.accts admin.key = some aA → aA.owner ≠ pid) →
          coreChainLedgerInv c' pid dex.key vault.key) := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d0, d', v',
    hMs, _, _, _, _, _, _, _, hd', hDOwn, hDSz,
    hMag, hQMin, hVp, _, _, hVb, hTc, hTi, hTr, hTf, hTb, _,
    _, hv', hVOwn, hVSz, _, hVMint, hVSOwn, hVSt, hVDel, hVCls, _, hFrame⟩ :=
    initDexGenesisAndVault_proved c pid ms sg ix S hLive hPos hOp hOk
  have hSum0 : dexBucketSum (Dex.readBytes d'.data) = 0 := by
    unfold dexBucketSum
    rw [hTc, hTi, hTr, hTf, hTb]
    rfl
  have hVbNat : (Dex.readBytes d'.data).vaultBalance.toNat = 0 := by
    rw [hVb]
    rfl
  have hSolv : dexBucketVaultSolvent (runCore c pid ms sg ix) pid dex.key vault.key :=
    ⟨d', v', hd', hDOwn, hDSz, hMag, hVp, hSum0.trans hVbNat.symm,
      hv', hVOwn, hVSz, hVSt, hVMint.trans hQMin.symm, hVSOwn, hVDel, hVCls,
      hVbNat.symm ▸ Nat.zero_le _, hSum0.symm ▸ Nat.zero_le _⟩
  refine ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d', v', hMs,
    hd', hv', hVb, hTc, hTi, hTr, hTf, hTb, hSum0, Nat.zero_le _, hSolv, ?_⟩
  intro hNoPre hNoNew hAdm
  refine ⟨hSolv, ?_, ?_⟩
  · intro k a ha hOwn hSz hMMag hMDex
    by_cases hkd : k = dex.key
    · subst hkd
      have haEq : a = d' := Option.some.inj (ha.symm.trans hd')
      subst haEq
      exact absurd (hSz.symm.trans hDSz) (by decide)
    · by_cases hkv : k = vault.key
      · subst hkv
        have haEq : a = v' := Option.some.inj (ha.symm.trans hv')
        subst haEq
        exact absurd (hSz.symm.trans hVSz) (by decide)
      · by_cases hka : k = admin.key
        · subst hka
          rcases hAdm with hNone | hNeOwn
          · cases (ha.symm.trans hNone)
          · exact absurd hOwn (hNeOwn a ha)
        · have hEqPre : (runCore c pid ms sg ix).accts k = c.accts k :=
            hFrame k hkd hka hkv (fun hNone => hNoNew k hkd hka hkv hNone)
          have haPre : c.accts k = some a := hEqPre.symm.trans ha
          exact absurd hMDex ((hNoPre k a hkd hka hkv haPre hOwn).1 ⟨hSz, hMMag⟩)
  · intro k a ha hOwn hSz hPMag hPDex
    by_cases hkd : k = dex.key
    · subst hkd
      have haEq : a = d' := Option.some.inj (ha.symm.trans hd')
      subst haEq
      exact absurd (hSz.symm.trans hDSz) (by decide)
    · by_cases hkv : k = vault.key
      · subst hkv
        have haEq : a = v' := Option.some.inj (ha.symm.trans hv')
        subst haEq
        exact absurd (hSz.symm.trans hVSz) (by decide)
      · by_cases hka : k = admin.key
        · subst hka
          rcases hAdm with hNone | hNeOwn
          · cases (ha.symm.trans hNone)
          · exact absurd hOwn (hNeOwn a ha)
        · have hEqPre : (runCore c pid ms sg ix).accts k = c.accts k :=
            hFrame k hkd hka hkv (fun hNone => hNoNew k hkd hka hkv hNone)
          have haPre : c.accts k = some a := hEqPre.symm.trans ha
          exact absurd hPDex ((hNoPre k a hkd hka hkv haPre hOwn).2 ⟨hSz, hPMag⟩)

/-- **Carried-reserve & full ledger invariant over ALL `CoreAuditReachable` chains (`#229`, `#245`):**
    establishes `auditLedgerFunds c`, `coreChainLedgerInv c`, and `dexBucketVaultSolvent c`
    inductively from Genesis with ZERO per-step `VaultLive` re-assumption. -/
theorem coreAuditReachable_inv {pid dexKey vaultKey : Pubkey} {vaultBump : UInt8} {c0 c : Chain}
    (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c) :
    auditLedgerFunds c ∧ coreChainLedgerInv c pid dexKey vaultKey ∧
    dexBucketVaultSolvent c pid dexKey vaultKey := by
  induction hReach with
  | @genesis ms sg ix dex admin mint vault tokProg sysProg rest
      hFunds0 hNe22 hSetup hPos hOp hOk hMs hDex hVault hNonNatMint hNoPre hNoFresh hAdm =>
    have hOk' := hOk
    unfold coreOk LeanSVM.Verify.HandlerContract.Contract.succeeded at hOk'
    cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c0 ms sg ix pid) with
    | err _ _ =>
      rw [hDisp] at hOk'
      cases hOk'
    | ok u t =>
      cases u
      have hRun : SimpleOps.handleInitDex ACC_MEM_LO (serializeTx c0 ms sg ix pid) = .ok () t := by
        obtain ⟨o, hCode, hHand⟩ := routeOK hSetup.bounds hDisp
        rw [hOp] at hCode
        cases o
        all_goals first | exact hHand | exact absurd hCode (by decide)
      have hRc : runCore c0 pid ms sg ix = commitTx c0 ms sg t := by
        unfold runCore executeChainTxn
        change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c0 ms sg ix pid) with
          | .ok () sPost => commitTx c0 ms sg sPost
          | .err _ _ => c0) = commitTx c0 ms sg t
        rw [hDisp]
      have hL0 : LedgerFunds c0 := (auditLedgerFunds_iff_ledgerFunds c0).mp hFunds0
      have hSlot2 : slotKey ms 2 = mint.key := by simp [slotKey, hMs]
      have hAcc : NativeAccounting c0 (commitTx c0 ms sg t) :=
        initDex_accounting_nonNative hSetup.bounds (hL0.transfer ms).existing hRun
          (hSlot2.symm ▸ hNonNatMint)
      have hFunds1 : auditLedgerFunds (runCore c0 pid ms sg ix) := by
        rw [hRc]
        exact (auditLedgerFunds_iff_ledgerFunds _).mpr (hL0.commit hAcc)
      obtain ⟨dex', admin', mint', vault', tokProg', sysProg', rest', _, _, hMs',
        _, _, _, _, _, _, _, _, _, _, _, hInvFn⟩ :=
        coreBucketVaultLedger_genesis c0 pid ms sg ix hSetup (hL0.transfer ms).existing hPos hOp hOk
      have hEqMs := hMs.symm.trans hMs'
      injection hEqMs with hD0 hR1
      injection hR1 with hA0 hR2
      injection hR2 with hM0 hR3
      injection hR3 with hV0 _
      subst hD0
      subst hA0
      subst hM0
      subst hV0
      subst hDex
      subst hVault
      have hInv1 : coreChainLedgerInv (runCore c0 pid ms sg ix) pid dex.key vault.key :=
        hInvFn hNoPre hNoFresh hAdm
      exact ⟨hFunds1, hInv1, hInv1.1⟩
  | @idle c1 c2 _ hSame ih =>
    obtain ⟨⟨hL, hB⟩, ⟨⟨dA, vA, hD, hRestD⟩, hMkts, hPfls⟩, _⟩ := ih
    have hFunds2 : auditLedgerFunds c2 :=
      ⟨fun k a ha => hL k a (hSame ▸ ha),
       fun k a ha hO hS hN => hB k a (hSame ▸ ha) hO hS hN⟩
    have hSolv2 : dexBucketVaultSolvent c2 pid dexKey vaultKey := by
      rcases hRestD with ⟨h1, h2, h3, h4, h5, hV, hRestV⟩
      exact ⟨dA, vA, hSame.symm ▸ hD, h1, h2, h3, h4, h5, hSame.symm ▸ hV, hRestV⟩
    have hInv2 : coreChainLedgerInv c2 pid dexKey vaultKey :=
      ⟨hSolv2,
       fun k a ha => hMkts k a (hSame ▸ ha),
       fun k a ha => hPfls k a (hSame ▸ ha)⟩
    exact ⟨hFunds2, hInv2, hSolv2⟩
  | @coreStep c1 ms sg ix hCpi _ hB hPol h22 hNe22 hNoVaultSg hSc hElig ih =>
    obtain ⟨hFunds1, hInv1, _⟩ := ih
    have hLive1 : VaultLive c1 ms := vaultLive_of_auditLedgerFunds hFunds1 ms
    have hStep := core_step_preserves_ledger_withCpi hInv1 hB hLive1 hPol h22 hNe22 hNoVaultSg hSc
    cases hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c1 ms sg ix pid hCpi) with
    | err _ _ =>
      have hEq : runCoreWithCpi c1 pid ms sg ix hCpi = c1 := by
        unfold runCoreWithCpi executeChainTxnWithCpi
        change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c1 ms sg ix pid hCpi) with
          | .ok () sPost => commitTx c1 ms sg sPost
          | .err _ _ => c1) = c1
        rw [hDisp]
      rw [hEq]
      exact ⟨hFunds1, hInv1, hInv1.1⟩
    | ok u post =>
      cases u
      have hEq : runCoreWithCpi c1 pid ms sg ix hCpi = commitTx c1 ms sg post := by
        unfold runCoreWithCpi executeChainTxnWithCpi
        change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c1 ms sg ix pid hCpi) with
          | .ok () sPost => commitTx c1 ms sg sPost
          | .err _ _ => c1) = commitTx c1 ms sg post
        rw [hDisp]
      have hOkCpi : coreOkWithCpi c1 pid ms sg ix hCpi = true := by
        unfold coreOkWithCpi LeanSVM.Verify.HandlerContract.Contract.succeeded
        rw [hDisp]
      obtain ⟨hEligInit, hEligTwm⟩ := hElig hOkCpi
      obtain ⟨o, hCode, hHand⟩ := routeOK hB hDisp
      let w := scopedTypedWorld pid dexKey vaultKey vaultBump ms hNe22 hSc
      have hWInv : w.Inv c1 := (coreChainLedgerInv_iff_custodyInv c1 pid dexKey vaultKey).mp hInv1
      have hL1 : LedgerFunds c1 := (auditLedgerFunds_iff_ledgerFunds c1).mp hFunds1
      have hAcc : NativeAccounting c1 (commitTx c1 ms sg post) :=
        coreLiveOp_nativeAccounting w hWInv hB hPol ((token2022CpiIsolated_iff pid hCpi).mp h22)
          (extendedSignerOk_of_not_mem vaultKey hNoVaultSg)
          (stepScope_of_scoped hNe22 hSc hLive1 o) hHand
          (fun hO => hEligInit (hCode.trans (congrArg LiveOp.code hO)))
          (fun hO => hEligTwm (hCode.trans (congrArg LiveOp.code hO)))
      have hFunds2 : auditLedgerFunds (runCoreWithCpi c1 pid ms sg ix hCpi) := by
        rw [hEq]
        exact (auditLedgerFunds_iff_ledgerFunds _).mpr (hL1.commit hAcc)
      exact ⟨hFunds2, hStep.1, hStep.2.1⟩
  | otherProgram _ hNePid hNeSpl hRun ih =>
    have h := otherProgram_preserves ih.2.1 ih.1 hNePid hNeSpl hRun
    exact emptyAccountsRemoved_eq _ ▸ ⟨h.1, h.2, h.2.1⟩
  | splToken _ hNePid hRun hSpl ih =>
    have h := splToken_preserves ih.2.1 ih.1 hNePid hRun hSpl
    exact ⟨h.1, h.2, h.2.1⟩

/-- **C13 Core Bucket↔Vault Solvency Ledger (Genesis + Single-Step + `CoreAuditReachable` Multi-Step).** -/
theorem coreBucketVaultLedger_proved : CoreBucketVaultLedger :=
  ⟨coreBucketVaultLedger_genesis,
   fun _ _ _ _ _ _ _ _ _ hInv hB hLive hPol h22 hNe22 hNoSg hSc =>
     core_step_preserves_ledger_withCpi hInv hB hLive hPol h22 hNe22 hNoSg hSc,
   fun _ _ _ _ _ _ hReach => coreAuditReachable_inv hReach⟩

end Percolator.Core.Proofs
