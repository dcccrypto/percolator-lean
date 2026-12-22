import Percolator.Verify.CoreGenesisTraceExtraFix
import Percolator.Verify.CoreGenesisTraceWitness
import Percolator.Core.Proofs.LiquidateDslNVMode0ArmA
import Percolator.Core.Proofs.BufferAndIns

/-!
# Additional Concrete Witnesses on `CorePostGenesisTrace` (`percolator-lean#229`, `#247`)

Concrete witness coverage on REAL compiled `Percolator.Core.dispatch`:
1. **`coreGenesisTrace_externalNonSpl_witness`:** Restores `.externalNonSpl` coverage directly on
   Genesis `InitDex` (`gwC0 → c1 → c2`, crediting `abiDexKey` from `1` to `2` lamports via a
   non-Core, non-SPL `AgaveExternalIxStep Pubkey.zero`), instantiating `coreGenesisTrace_safety`.
2. **`corePostGenesisTrace_op12_liquidate_witness`:** Executes live Op 12 (`Liquidate` Mode 0) on
   `liqChainA` (`concreteTypedWorld`), instantiating `CorePostGenesisTrace.safety`.
3. **`corePostGenesisTrace_token2022_witness`:** Executes live Op 9 (`WithdrawInsurance 40_000`) with
   `slotKey ms 6 = splToken2022ProgId` under REAL `token2022CpiHandler` on a 170-byte `ImmutableOwner`
   Token-2022 ATA alongside a disjoint classic-SPL tracked DEX (`t22TrackedWorld`), exercising the
   Token-2022 arm of `CorePostGenesisTrace` and instantiating `CorePostGenesisTrace.safety`.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceExtraWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Abi
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace
open Percolator.Verify.CoreGenesisTraceWitnessBase
open Percolator.Verify.CoreGenesisTraceWitness
open Percolator.Verify.CoreGenesisTraceExtraFix

/-! ## 1. Restored `.externalNonSpl` Witness on Genesis `InitDex` -/

private theorem postGenesis_safety_proj {w : TypedWorld} {c1 cN : Chain} {log : List StepRec}
    (hist : CorePostGenesisTrace w c1 log cN) (funded1 : LedgerFunds c1) (inv1 : w.Inv c1) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := hist.safety funded1 inv1
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem genesis_safety_proj {w : TypedWorld} {c0 c1 cN : Chain} {log : List StepRec}
    (funded0 : LedgerFunds c0) (gen : CoreGenesisInit w c0 c1)
    (hist : CorePostGenesisTrace w c1 log cN) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := coreGenesisTrace_safety funded0 gen hist
  ⟨h.1, h.2.1, h.2.2.1⟩

private def creditAcctChain (c : Chain) (targetKey : Pubkey) : Chain :=
  { c with
    slot := c.slot + 1
    accts := fun k =>
      if k == targetKey then
        (c.accts k).map fun a => { a with lamports := a.lamports + 1 }
      else c.accts k
    keysConsistent := by
      intro k a ha
      by_cases hk : k = targetKey
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte] at ha
        cases hPre : c.accts k with
        | none => simp [hPre] at ha
        | some a0 =>
          simp only [hPre, Option.map_some, Option.some.injEq] at ha
          rw [← ha]
          exact c.keysConsistent k a0 hPre
      · simp only [beq_iff_eq, hk, ↓reduceIte] at ha
        exact c.keysConsistent k a ha }

private theorem creditAcct_external_step {w : TypedWorld} {c : Chain}
    (hSlot : c.slot.toNat + 1 < 2 ^ 64)
    (hNoWrap : ∀ a, c.accts w.dexKey = some a → a.lamports.toNat + 1 < 2 ^ 64) :
    AgaveExternalIxStep Pubkey.zero w.isOffCurve (· = w.vaultKey) w.allowedSigners
      c (creditAcctChain c w.dexKey) := by
  refine ⟨?_, ?_, ?_, fun h => absurd h (by decide)⟩
  · have h1 : (1 : UInt64).toNat = 1 := rfl
    change c.slot.toNat ≤ (c.slot + 1).toNat
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hSlot]
    omega
  · intro k a ha _
    by_cases hk : k = w.dexKey
    · subst hk
      have hLt := hNoWrap a ha
      refine ⟨a.lamports + 1, ?_, ?_⟩
      · have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hLt]
        omega
      · simp [creditAcctChain, ha]
    · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
      simp [creditAcctChain, beq_iff_eq, hk, ha]
  · intro targetProg k a' _ hFresh hPost hOwn
    by_cases hk : k = w.dexKey
    · subst hk
      simp only [creditAcctChain, beq_self_eq_true, ↓reduceIte] at hPost
      cases hPre : c.accts w.dexKey with
      | none => simp [hPre] at hPost
      | some a =>
        simp only [hPre, Option.map_some, Option.some.injEq] at hPost
        rcases hFresh with hNone | ⟨a0, ha0, hNeOwn⟩
        · rw [hNone] at hPre
          cases hPre
        · cases Option.some.inj (ha0.symm.trans hPre)
          have hOwnEq : a'.owner = a.owner := by
            rw [← hPost]
          exact absurd (hOwnEq.symm.trans hOwn) hNeOwn
    · simp only [creditAcctChain, beq_iff_eq, hk, ↓reduceIte] at hPost
      rcases hFresh with hNone | ⟨a0, ha0, hNeOwn⟩
      · rw [hNone] at hPost
        cases hPost
      · cases Option.some.inj (ha0.symm.trans hPost)
        exact absurd hOwn hNeOwn

/-- **Restored `.externalNonSpl` Witness (`percolator-lean#229`):**
    Starts from pre-Genesis `gwC0`, runs Genesis `InitDex` (`gwC0 → c1`), then appends a live
    non-Core, non-SPL `.externalNonSpl` step (`AgaveExternalIxStep Pubkey.zero` crediting
    `abiDexKey` from `1` to `2` lamports), instantiating `coreGenesisTrace_safety`. -/
private theorem runCore_slot (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : (runCore c pid ms sg ix).slot = c.slot := by
  unfold runCore executeChainTxn
  change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | .ok () sPost => commitTx c ms sg sPost
    | .err _ _ => c).slot = c.slot
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

private theorem extStep_of_gen {c1 : Chain} {d1 : ChainAcct}
    (gen : CoreGenesisInit concreteTypedWorld gwC0 c1)
    (hd1 : c1.accts abiDexKey = some d1) (hLam1 : d1.lamports = 1) (hSlot1 : c1.slot = 1) :
    ∃ (c2 : Chain) (d2 : ChainAcct),
      let log : List StepRec := [⟨.idle, c1, c2⟩]
      c1.accts abiDexKey = some d1 ∧ d1.lamports = 1 ∧
      c2 = reapLedger (creditAcctChain c1 abiDexKey) ∧
      c2.accts abiDexKey = some d2 ∧ d2.lamports = 2 ∧
      CorePostGenesisTrace concreteTypedWorld c1 log c2 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  have hNoWrap : ∀ a, c1.accts concreteTypedWorld.dexKey = some a → a.lamports.toNat + 1 < 2 ^ 64 := by
    intro a ha
    have hEq := Option.some.inj (ha.symm.trans hd1)
    rw [hEq, hLam1]
    decide
  let raw := creditAcctChain c1 abiDexKey
  let c2 := reapLedger raw
  have hExt : AgaveExternalIxStep Pubkey.zero concreteTypedWorld.isOffCurve
      (· = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners c1 raw :=
    creditAcct_external_step (hSlot1 ▸ by decide) hNoWrap
  have hTr : CorePostGenesisTrace concreteTypedWorld c1 ([] ++ [⟨.idle, c1, c2⟩]) c2 :=
    CorePostGenesisTrace.externalNonSpl .start (by decide) (by decide) hExt
  have hSafe := genesis_safety_proj gwC0_ledgerFunds gen hTr
  have hRawD : raw.accts abiDexKey = some { d1 with lamports := d1.lamports + 1 } := by
    change (if (abiDexKey == abiDexKey) = true then
      (c1.accts abiDexKey).map fun a => { a with lamports := a.lamports + 1 } else c1.accts abiDexKey) = _
    rw [beq_self_eq_true, ite_eq_left rfl, hd1]
    rfl
  have hLam2 : (d1.lamports + 1) = 2 := by
    rw [hLam1]
    decide
  have hNz2 : ({ d1 with lamports := d1.lamports + 1 } : ChainAcct).lamports ≠ 0 := by
    change d1.lamports + 1 ≠ 0
    rw [hLam2]
    decide
  have hc2D : c2.accts abiDexKey = some { d1 with lamports := d1.lamports + 1 } :=
    reapLedger_some.mpr ⟨hRawD, hNz2⟩
  exact ⟨c2, { d1 with lamports := d1.lamports + 1 },
    hd1, hLam1, rfl, hc2D, hLam2, hTr, hSafe.1, hSafe.2.1, hSafe.2.2⟩

theorem coreGenesisTrace_externalNonSpl_witness :
    ∃ (c1 c2 : Chain) (d1 d2 : ChainAcct),
      let log : List StepRec := [⟨.idle, c1, c2⟩]
      c1 = runCore gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0 ∧
      c1.accts abiDexKey = some d1 ∧ d1.lamports = 1 ∧
      c2 = reapLedger (creditAcctChain c1 abiDexKey) ∧
      c2.accts abiDexKey = some d2 ∧ d2.lamports = 2 ∧
      CorePostGenesisTrace concreteTypedWorld c1 log c2 ∧
      LedgerFunds c2 ∧
      coreChainLedgerInv c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c2 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  obtain ⟨gen, d1, _, _, st1, _⟩ := gw_step0_gen
  obtain ⟨c2, d2, hRest⟩ := extStep_of_gen gen st1.hd st1.hDLam
    (runCore_slot gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0)
  exact ⟨_, c2, d1, d2, rfl, hRest⟩

/-! ## 2. Op 12 (`Liquidate`) Witness on `CorePostGenesisTrace` -/

private theorem liqChainA_mem {k : Pubkey} {a : ChainAcct} (ha : liqChainA.accts k = some a) :
    a ∈ liqAcctsA := by
  have ha' : liqAcctsA.find? (fun x => x.key == k) = some a := ha
  exact List.mem_of_find?_eq_some ha'

private theorem liqChainA_ledgerFunds : LedgerFunds liqChainA := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat.2.2
    · exact absurd hNat.2.1 (by decide +kernel)
    · exact absurd (by decide +kernel : liqVaultA.splIsNative = 0) hNat.2.2
    · exact absurd hNat.1 (by decide +kernel)

private theorem liqPflA_exact : pflTotalsExact liqPflA.data := by
  have hHdr : (PortfolioHeader.readBytes liqPflA.data).totalLockedMm = 250_000 ∧
      (PortfolioHeader.readBytes liqPflA.data).totalMm = 1_250_000 ∧
      (PortfolioHeader.readBytes liqPflA.data).totalIm = 2_500_000 := by
    decide +kernel
  have h0 : (legAt liqPflA.data 0).active = 1 ∧ (legAt liqPflA.data 0).side = 1 ∧
      (legAt liqPflA.data 0).lockedMm = 0 ∧ (legAt liqPflA.data 0).cachedMm = 1_000_000 ∧
      (legAt liqPflA.data 0).cachedIm = 2_000_000 := by decide +kernel
  have h1 : (legAt liqPflA.data 1).active = 1 ∧ (legAt liqPflA.data 1).side = 1 ∧
      (legAt liqPflA.data 1).lockedMm = 250_000 ∧ (legAt liqPflA.data 1).cachedMm = 250_000 ∧
      (legAt liqPflA.data 1).cachedIm = 500_000 := by decide +kernel
  have h2 : (legAt liqPflA.data 2).active = 0 ∧ (legAt liqPflA.data 2).lockedMm = 0 ∧
      (legAt liqPflA.data 2).cachedMm = 0 ∧ (legAt liqPflA.data 2).cachedIm = 0 := by decide +kernel
  have h3 : (legAt liqPflA.data 3).active = 0 ∧ (legAt liqPflA.data 3).lockedMm = 0 ∧
      (legAt liqPflA.data 3).cachedMm = 0 ∧ (legAt liqPflA.data 3).cachedIm = 0 := by decide +kernel
  have h4 : (legAt liqPflA.data 4).active = 0 ∧ (legAt liqPflA.data 4).lockedMm = 0 ∧
      (legAt liqPflA.data 4).cachedMm = 0 ∧ (legAt liqPflA.data 4).cachedIm = 0 := by decide +kernel
  have h5 : (legAt liqPflA.data 5).active = 0 ∧ (legAt liqPflA.data 5).lockedMm = 0 ∧
      (legAt liqPflA.data 5).cachedMm = 0 ∧ (legAt liqPflA.data 5).cachedIm = 0 := by decide +kernel
  have h6 : (legAt liqPflA.data 6).active = 0 ∧ (legAt liqPflA.data 6).lockedMm = 0 ∧
      (legAt liqPflA.data 6).cachedMm = 0 ∧ (legAt liqPflA.data 6).cachedIm = 0 := by decide +kernel
  have h7 : (legAt liqPflA.data 7).active = 0 ∧ (legAt liqPflA.data 7).lockedMm = 0 ∧
      (legAt liqPflA.data 7).cachedMm = 0 ∧ (legAt liqPflA.data 7).cachedIm = 0 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalLockedMm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).lockedMm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.1, h0.1, h0.2.2.1, h1.1, h1.2.2.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalMm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).cachedMm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.2.1, h0.1, h0.2.2.2.1, h1.1, h1.2.2.2.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · unfold sumActiveLegField
    change (PortfolioHeader.readBytes liqPflA.data).totalIm.toNat =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun acc j => if (legAt liqPflA.data j).active = 0 then acc else acc + (legAt liqPflA.data j).cachedIm.toNat) 0
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hHdr.2.2, h0.1, h0.2.2.2.2, h1.1, h1.2.2.2.2, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
    decide
  · intro j hj
    dsimp only
    intro hf
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hf with ha | hs
      · rw [h0.1] at ha
        exact absurd ha (by decide)
      · rw [h0.2.1] at hs
        exact absurd hs (by decide)
    · rcases hf with ha | hs
      · rw [h1.1] at ha
        exact absurd ha (by decide)
      · rw [h1.2.1] at hs
        exact absurd hs (by decide)
    · exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩
    · exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2⟩
    · exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2⟩
    · exact ⟨h5.2.1, h5.2.2.1, h5.2.2.2⟩
    · exact ⟨h6.2.1, h6.2.2.1, h6.2.2.2⟩
    · exact ⟨h7.2.1, h7.2.2.1, h7.2.2.2⟩

private theorem liqChainA_inv : concreteTypedWorld.Inv liqChainA := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (liqDexA.owner = abiVaultPid ∧ liqDexA.data.size = Dex.size.toNat ∧
        (Dex.readBytes liqDexA.data).magic = MAGIC_DEX ∧
        (Dex.readBytes liqDexA.data).vaultPda = abiVaultKey ∧
        dexBucketSum (Dex.readBytes liqDexA.data) = (Dex.readBytes liqDexA.data).vaultBalance.toNat ∧
        liqVaultA.owner = splTokenProgId ∧ liqVaultA.data.size = 165 ∧
        liqVaultA.splState = 1 ∧ liqVaultA.splMint = (Dex.readBytes liqDexA.data).quoteMint ∧
        liqVaultA.splOwner = abiVaultKey ∧ liqVaultA.splDelegateOpt = 0 ∧
        liqVaultA.splCloseAuthOpt = 0 ∧
        (Dex.readBytes liqDexA.data).vaultBalance.toNat ≤ liqVaultA.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes liqDexA.data) ≤ liqVaultA.splAmount.toNat) ∧
      ((Market.readBytes liqMktA.data).adlLong ≤ ADL_ONE ∧
        (Market.readBytes liqMktA.data).adlShort ≤ ADL_ONE ∧
        (Market.readBytes liqMktA.data).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
        (Market.readBytes liqMktA.data).realizedPool = 0 ∧
        (Market.readBytes liqMktA.data).insFronted = 0 ∧
        (Market.readBytes liqMktA.data).status ≠ STATUS_RESOLVED) ∧
      ((Market.readBytes liqMkt2Acct.data).adlLong ≤ ADL_ONE ∧
        (Market.readBytes liqMkt2Acct.data).adlShort ≤ ADL_ONE ∧
        (Market.readBytes liqMkt2Acct.data).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
        (Market.readBytes liqMkt2Acct.data).realizedPool = 0 ∧
        (Market.readBytes liqMkt2Acct.data).insFronted = 0 ∧
        (Market.readBytes liqMkt2Acct.data).status ≠ STATUS_RESOLVED) ∧
      (liqDexA.data.size ≠ Market.size.toNat ∧ liqPflA.data.size ≠ Market.size.toNat ∧
        liq0DestAcct.data.size ≠ Market.size.toNat ∧ Core.Abi.abiMintAcct.data.size ≠ Market.size.toNat ∧
        liqVaultA.data.size ≠ Market.size.toNat ∧
        liqDexA.data.size ≠ PflOff.size.toNat ∧ liqMktA.data.size ≠ PflOff.size.toNat ∧
        liq0DestAcct.data.size ≠ PflOff.size.toNat ∧ Core.Abi.abiMintAcct.data.size ≠ PflOff.size.toNat ∧
        liqVaultA.data.size ≠ PflOff.size.toNat ∧ liqMkt2Acct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨liqDexA, liqVaultA, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1, hAll.1.2.2.2.1,
      hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ _
    have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.2.1
    · exact ⟨hAll.2.1.1, hAll.2.1.2.1, hAll.2.1.2.2.1, Or.inl hAll.2.1.2.2.2.1,
        fun _ => hAll.2.1.2.2.2.2.1, fun h => absurd h hAll.2.1.2.2.2.2.2⟩
    · exact absurd hSz hAll.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact ⟨hAll.2.2.1.1, hAll.2.2.1.2.1, hAll.2.2.1.2.2.1, Or.inl hAll.2.2.1.2.2.2.1,
        fun _ => hAll.2.2.1.2.2.2.2.1, fun h => absurd h hAll.2.2.1.2.2.2.2.2⟩
  · intro k a ha _ hSz _ _
    have hm := liqChainA_mem ha
    simp only [liqAcctsA, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.1
    · exact liqPflA_exact
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Op 12 (`Liquidate`) Trace Witness (`percolator-lean#229`):**
    Executes live Op 12 (`Liquidate` Mode 0) on `liqChainA` (`concreteTypedWorld`), lifting it onto
    `CorePostGenesisTrace.core .liquidate` and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_op12_liquidate_witness :
    ∃ c1 : Chain,
      let log : List StepRec := [⟨.live .liquidate, liqChainA, c1⟩]
      coreOk liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) = true ∧
      c1 = runCore liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) ∧
      CorePostGenesisTrace concreteTypedWorld liqChainA log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey ∧
      dexBucketVaultSolvent c1 concreteTypedWorld.progId concreteTypedWorld.dexKey
        concreteTypedWorld.vaultKey := by
  obtain ⟨sPost, hDisp0, _, _, _, _⟩ := liqA_exec liqA_setup
  have hPidEq : concreteTypedWorld.progId = liqPid := rfl
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) concreteTypedWorld.progId) =
      .ok () sPost := hPidEq ▸ hDisp0
  have hOk : coreOk liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) = true := by
    unfold coreOk Contract.succeeded
    rw [hDisp]
  have hRc : runCore liqChainA concreteTypedWorld.progId liqMetasA [] (liquidateIx 0 0) =
      commitTx liqChainA liqMetasA [] sPost := by
    unfold runCore executeChainTxn
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) concreteTypedWorld.progId) with
      | .ok () t => commitTx liqChainA liqMetasA [] t
      | .err _ _ => liqChainA) = _
    rw [hDisp]
  have hHand : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi liqChainA liqMetasA [] (liquidateIx 0 0)
        concreteTypedWorld.progId defaultCpiHandler) = .ok () sPost := by
    obtain ⟨o, hCode, hH⟩ := routeOK liqA_setup.bounds hDisp
    have hEq : o = .liquidate := by
      have hC : o.code = IxOp.liquidate := hCode.symm.trans (by decide)
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hSeed : concreteTypedWorld.VaultSeedScope .liquidate liqMetasA :=
    fun _ _ bump => ⟨bump, rfl⟩
  have hTr : CorePostGenesisTrace concreteTypedWorld liqChainA
      ([] ++ [⟨.live .liquidate, liqChainA, commitTx liqChainA liqMetasA [] sPost⟩])
      (commitTx liqChainA liqMetasA [] sPost) :=
    CorePostGenesisTrace.core .liquidate .start liqA_setup.bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId)
      (defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId)
      (fun _ hk => nomatch hk) hHand hSeed (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hSafe := postGenesis_safety_proj hTr liqChainA_ledgerFunds liqChainA_inv
  exact ⟨commitTx liqChainA liqMetasA [] sPost, hOk, hRc.symm, hTr, hSafe.1, hSafe.2.1, hSafe.2.2⟩

/-! ## 3. Token-2022 170B `ImmutableOwner` ATA Step Witness on `CorePostGenesisTrace` -/

private def t22TrackedDexAcct : ChainAcct :=
  ⟨t22TrackedDexKey, abiVaultPid, 1,
    ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 254, 6, 0] ++
      pubkeyToBytes abiWMintKey ++ pubkeyToBytes t22TrackedVaultKey ++
      List.replicate 64 0⟩⟩, false⟩

private def t22TrackedVaultAcct : ChainAcct :=
  Core.Abi.mkTokAcct t22TrackedVaultKey t22TrackedVaultKey 0

private def t22TraceAccts : List ChainAcct :=
  bufIns2022Accts ++ [t22TrackedDexAcct, t22TrackedVaultAcct]

private def t22TraceChain : Chain := WitnessAuto.mkChain 1 t22TraceAccts

private theorem t22Trace_ser_eq :
    serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000)
      abiVaultPid token2022CpiHandler =
    serializeTxWithCpi bufIns2022Chain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000)
      abiVaultPid token2022CpiHandler := by
  refine serializeTxWithCpi_congr rfl rfl rfl rfl rfl rfl fun m hm => ?_
  simp only [wIns2022Metas, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem t22Trace_ledgerFunds : LedgerFunds t22TraceChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : t22TrackedVaultAcct.splIsNative = 0) hNat.2.2

private theorem t22Trace_inv : t22TrackedWorld.Inv t22TraceChain := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (t22TrackedDexAcct.owner = abiVaultPid ∧ t22TrackedDexAcct.data.size = Dex.size.toNat ∧
        (Dex.readBytes t22TrackedDexAcct.data).magic = MAGIC_DEX ∧
        (Dex.readBytes t22TrackedDexAcct.data).vaultPda = t22TrackedVaultKey ∧
        dexBucketSum (Dex.readBytes t22TrackedDexAcct.data) =
          (Dex.readBytes t22TrackedDexAcct.data).vaultBalance.toNat ∧
        t22TrackedVaultAcct.owner = splTokenProgId ∧ t22TrackedVaultAcct.data.size = 165 ∧
        t22TrackedVaultAcct.splState = 1 ∧
        t22TrackedVaultAcct.splMint = (Dex.readBytes t22TrackedDexAcct.data).quoteMint ∧
        t22TrackedVaultAcct.splOwner = t22TrackedVaultKey ∧ t22TrackedVaultAcct.splDelegateOpt = 0 ∧
        t22TrackedVaultAcct.splCloseAuthOpt = 0 ∧
        (Dex.readBytes t22TrackedDexAcct.data).vaultBalance.toNat ≤ t22TrackedVaultAcct.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes t22TrackedDexAcct.data) ≤ t22TrackedVaultAcct.splAmount.toNat) ∧
      (bufInsDexAcct.data.size ≠ Market.size.toNat ∧
        (Market.readBytes bufInsMktAcct.data).dex ≠ t22TrackedDexKey ∧
        openVault2022Acct.data.size ≠ Market.size.toNat ∧
        openUserAta170Acct.data.size ≠ Market.size.toNat ∧
        abiMint2022Acct.data.size ≠ Market.size.toNat ∧
        t22TrackedDexAcct.data.size ≠ Market.size.toNat ∧
        t22TrackedVaultAcct.data.size ≠ Market.size.toNat) ∧
      (bufInsDexAcct.data.size ≠ PflOff.size.toNat ∧ bufInsMktAcct.data.size ≠ PflOff.size.toNat ∧
        openVault2022Acct.data.size ≠ PflOff.size.toNat ∧
        openUserAta170Acct.data.size ≠ PflOff.size.toNat ∧
        abiMint2022Acct.data.size ≠ PflOff.size.toNat ∧
        t22TrackedDexAcct.data.size ≠ PflOff.size.toNat ∧
        t22TrackedVaultAcct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨t22TrackedDexAcct, t22TrackedVaultAcct, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1,
      hAll.1.2.2.2.1, hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.1.1
    · exact absurd hDx hAll.2.1.2.1
    · exact absurd hSz hAll.2.1.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2
  · intro k a ha _ hSz _ _
    have hm := List.mem_of_find?_eq_some ha
    simp only [t22TraceAccts, bufIns2022Accts, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.1
    · exact absurd hSz hAll.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2

/-- **Token-2022 Step Trace Witness (`percolator-lean#229`):**
    Executes live Op 9 (`WithdrawInsurance 40_000`) with `slotKey ms 6 = splToken2022ProgId` under
    REAL `token2022CpiHandler` on a 170-byte `ImmutableOwner` Token-2022 ATA (`openUserAta170Acct`)
    alongside a disjoint classic-SPL tracked DEX (`t22TrackedWorld`), entering the Token-2022 arm
    of `CorePostGenesisTrace` and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_token2022_witness :
    ∃ c1 : Chain,
      let ix := withdrawInsuranceIx 40_000
      let log : List StepRec := [⟨.live .withdrawInsurance, t22TraceChain, c1⟩]
      slotKey wIns2022Metas 6 = splToken2022ProgId ∧
      coreOkWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler = true ∧
      c1 = runCoreWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler ∧
      CorePostGenesisTrace t22TrackedWorld t22TraceChain log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 t22TrackedWorld.progId t22TrackedWorld.dexKey
        t22TrackedWorld.vaultKey := by
  let ix := withdrawInsuranceIx 40_000
  have hOkBuf := op9_2022_dispatch_ok
  have hOk : coreOkWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix
      token2022CpiHandler = true := by
    unfold coreOkWithCpi
    rw [t22Trace_ser_eq]
    exact hOkBuf
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) =
      .ok () post := by
    unfold coreOkWithCpi Contract.succeeded at hOk
    cases hD : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) with
    | err _ _ =>
      rw [hD] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hDisp⟩ := hSuc
  have hB : AgaveTxBounds t22TraceChain wIns2022Metas [abiWOwnerKey] ix := by
    refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
    simp only [wIns2022Metas, vault7Metas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have hHand : LiveOp.withdrawInsurance.handler ACC_MEM_LO
      (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix
        abiVaultPid token2022CpiHandler) = .ok () post := by
    obtain ⟨o, hCode, hH⟩ := routeOK hB hDisp
    have hCode9 : byteArrayRead ix 0 = IxOp.withdrawInsurance := by decide +kernel
    have hEq : o = .withdrawInsurance := by
      have hC : o.code = IxOp.withdrawInsurance := hCode.symm.trans hCode9
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hPol : CpiPolicyAgave t22TrackedWorld.progId token2022CpiHandler :=
    token2022CpiHandler_satisfies_cpiPolicyAgave t22TrackedWorld.progId
  have h22 : Token2022NoOwnerEscalation t22TrackedWorld.progId token2022CpiHandler :=
    fun _ _ _ hT hO => noOwnerEscalation_of_token2022Policy
      (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 t22TrackedWorld.progId) hT hO
  have hSg : ExtendedSignerOk t22TrackedWorld.isOffCurve t22TrackedWorld.allowedSigners
      t22TrackedWorld.allowedInboundPdas [abiWOwnerKey] := by
    intro k hk
    rw [List.mem_singleton.mp hk]
    have hNe : abiWOwnerKey ≠ t22TrackedVaultKey := by decide
    by_cases hOff : ConcreteIsOffCurvePda abiWOwnerKey
    · exact Or.inr ⟨hNe, hOff⟩
    · exact Or.inl ⟨hNe, hOff⟩
  have hSeed : t22TrackedWorld.VaultSeedScope .withdrawInsurance wIns2022Metas :=
    fun _ _ bump => Or.inr ⟨bump, rfl⟩
  have hTokOp : TokenOp .withdrawInsurance := by
    unfold TokenOp
    decide
  have hTr : CorePostGenesisTrace t22TrackedWorld t22TraceChain
      ([] ++ [⟨.live .withdrawInsurance, t22TraceChain, commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post⟩])
      (commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post) :=
    CorePostGenesisTrace.core .withdrawInsurance .start hB hPol h22 hSg hHand hSeed
      (Or.inr (Or.inl ⟨hTokOp, Or.inr rfl⟩))
  have hSafe := postGenesis_safety_proj hTr t22Trace_ledgerFunds t22Trace_inv
  have hRc : runCoreWithCpi t22TraceChain abiVaultPid wIns2022Metas [abiWOwnerKey] ix token2022CpiHandler =
      commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi t22TraceChain wIns2022Metas [abiWOwnerKey] ix abiVaultPid token2022CpiHandler) with
      | .ok () sPost => commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] sPost
      | .err _ _ => t22TraceChain) = _
    rw [hDisp]
  exact ⟨commitTx t22TraceChain wIns2022Metas [abiWOwnerKey] post, rfl, hOk, hRc.symm, hTr,
    hSafe.1, hSafe.2.1⟩

end Percolator.Verify.CoreGenesisTraceExtraWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceExtraWitness."
