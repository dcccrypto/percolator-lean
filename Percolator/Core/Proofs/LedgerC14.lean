import Percolator.Core.Proofs.LedgerC13
import Percolator.Core.Proofs.Withdraw
import Percolator.Verify.AbstractSimpleSpecs

/-!
# Percolator.Core.Proofs.LedgerC14

Kernel-pure proofs for **C14 (`PflMarginHeaderLedger`)** over REAL compiled `Percolator.Core.dispatch`:
1. **Genesis (`InitPortfolio`, Op 5):** `initPortfolio_effect` guarantees all 8 leg slots equal
   `zeroLeg` and the header has `legCount = 0`, `totalLockedMm = 0`, `totalMm = 0`, `totalIm = 0`,
   hence `activeLegCount = 0` and `pflTotalsExact`.
2. **All-21-Op `runCoreWithCpi` Step Preservation (including Op 23 `TradeWithMatcher`):** Direct
   projection of `core_step_preserves_ledger_withCpi` (`LedgerC13.lean`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedChainComposition (routeOK)

private theorem activeLegCount_zero_of_all_inactive {d : ByteArray}
    (hZero : ∀ j, j < MAX_LEGS.toNat → (legAt d j).active = 0) :
    activeLegCount d = 0 := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      (∀ j ∈ ls, j < MAX_LEGS.toNat) →
      ls.foldl (fun s j => if (legAt d j).active = 0 then s else s + 1) acc = acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      rfl
    | cons j rest ih =>
      intro acc hMem
      have hj : (legAt d j).active = 0 := hZero j (hMem j (List.mem_cons_self ..))
      simp only [List.foldl_cons, hj, ↓reduceIte]
      exact ih acc (fun x hx => hMem x (List.mem_cons_of_mem j hx))
  unfold activeLegCount
  exact hAux (List.range MAX_LEGS.toNat) 0 (fun _ hj => List.mem_range.mp hj)

private theorem sumActiveLegField_zero_of_all_inactive (f : Leg → UInt64) {d : ByteArray}
    (hZero : ∀ j, j < MAX_LEGS.toNat → (legAt d j).active = 0) :
    sumActiveLegField f d = 0 := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      (∀ j ∈ ls, j < MAX_LEGS.toNat) →
      ls.foldl (fun s j =>
        let l := legAt d j
        if l.active = 0 then s else s + (f l).toNat) acc = acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      rfl
    | cons j rest ih =>
      intro acc hMem
      have hj : (legAt d j).active = 0 := hZero j (hMem j (List.mem_cons_self ..))
      simp only [List.foldl_cons, hj, ↓reduceIte]
      exact ih acc (fun x hx => hMem x (List.mem_cons_of_mem j hx))
  unfold sumActiveLegField
  exact hAux (List.range MAX_LEGS.toNat) 0 (fun _ hj => List.mem_range.mp hj)

/-- **C14 Portfolio Header Margin Ledger (Genesis + Single-Step + `CoreAuditReachable` Multi-Step).** -/
theorem pflMarginHeaderLedger_proved : PflMarginHeaderLedger := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid ms sg ix S hLive _ hOp hOk
    have hSuc : ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
      unfold coreOk Contract.succeeded at hOk
      cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | err _ _ =>
        rw [hD] at hOk
        cases hOk
      | ok u t =>
        cases u
        exact ⟨t, rfl⟩
    obtain ⟨t, hDisp⟩ := hSuc
    have hRun : SimpleOps.handleInitPortfolio ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
      obtain ⟨o, hCode, hHand⟩ := routeOK S.bounds (hCpi := defaultCpiHandler) hDisp
      have hEqOp : o = .initPortfolio := by
        have hC : o.code = IxOp.initPortfolio := hCode.symm.trans hOp
        cases o
        all_goals first | rfl | exact absurd hC (by decide)
      subst hEqOp
      exact hHand
    obtain ⟨⟨b, _, ⟨p', hp', _, _, hHdr, hSlots⟩, _⟩, _⟩ :=
      initPortfolio_effect S.bounds hLive hRun
    have hLen : 3 ≤ ms.length := b.tx.hLen
    rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, rest⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · have hRc : runCore c pid (dex :: pfl :: owner :: rest) sg ix =
          commitTx c (dex :: pfl :: owner :: rest) sg t := by
        unfold runCore executeChainTxn
        change (match Percolator.Core.dispatch ACC_MEM_LO
            (serializeTx c (dex :: pfl :: owner :: rest) sg ix pid) with
          | .ok () sPost => commitTx c (dex :: pfl :: owner :: rest) sg sPost
          | .err _ _ => c) = _
        rw [hDisp]
      have hAllZero : ∀ j, j < MAX_LEGS.toNat →
          (legAt p'.data j).active = 0 ∧ (legAt p'.data j).lockedMm = 0 ∧
          (legAt p'.data j).cachedMm = 0 ∧ (legAt p'.data j).cachedIm = 0 := by
        intro j hj
        have hL : legAt p'.data j = zeroLeg := hSlots j hj
        rw [hL]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hActZero : ∀ j, j < MAX_LEGS.toNat → (legAt p'.data j).active = 0 :=
        fun j hj => (hAllZero j hj).1
      have hMag : (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO := by
        rw [hHdr]
      have hDex : (PortfolioHeader.readBytes p'.data).dex = dex.key := by
        rw [hHdr]
        rfl
      have hLc0 : (PortfolioHeader.readBytes p'.data).legCount = 0 := by
        rw [hHdr]
        rfl
      have hLk0 : (PortfolioHeader.readBytes p'.data).totalLockedMm = 0 := by
        rw [hHdr]
        rfl
      have hMm0 : (PortfolioHeader.readBytes p'.data).totalMm = 0 := by
        rw [hHdr]
        rfl
      have hIm0 : (PortfolioHeader.readBytes p'.data).totalIm = 0 := by
        rw [hHdr]
        rfl
      have hExact : pflTotalsExact p'.data := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hLk0, sumActiveLegField_zero_of_all_inactive Leg.lockedMm hActZero]
          rfl
        · rw [hMm0, sumActiveLegField_zero_of_all_inactive Leg.cachedMm hActZero]
          rfl
        · rw [hIm0, sumActiveLegField_zero_of_all_inactive Leg.cachedIm hActZero]
          rfl
        · intro j hj
          dsimp only
          intro _
          obtain ⟨_, h1, h2, h3⟩ := hAllZero j hj
          exact ⟨h1, h2, h3⟩
      refine ⟨dex, pfl, owner, rest, p', rfl, hRc.symm ▸ hp',
        hMag, hDex, hLc0, activeLegCount_zero_of_all_inactive hActZero,
        hLk0, hMm0, hIm0, hAllZero, hExact⟩
  · intro c pid dexKey vaultKey vaultBump ms sg ix hCpi hInv hB hLive hPol h22 hNe22 hNoSg hSc
    have hPost := (core_step_preserves_ledger_withCpi hInv hB hLive hPol h22 hNe22 hNoSg hSc).1
    exact hPost.2.2
  · intro pid dexKey vaultKey vaultBump c0 c hReach
    exact (coreAuditReachable_inv hReach).2.1.2.2

/-- **P6 Reachable (`#245`): Unconditional `WithdrawCollateral` IM Safety on Audit-Reachable States.**
    Composes C14 (`coreAuditReachable_inv`) directly into Op 7 (`withdrawCollateralIMAtCurrentMarks_proved`)
    with ZERO `pflTotalsExact` premise and ZERO `VaultLive` premise. -/
theorem withdrawCollateralIMReachable_proved : WithdrawCollateralIMReachable := by
  intro pid dexKey vaultKey vaultBump c0 c ms sg ix hReach hSetup hPos hOp hOk hDex
  obtain ⟨hFunds, hInv, _⟩ := coreAuditReachable_inv hReach
  have hNe22 : pid ≠ splToken2022ProgId := coreAuditReachable_ne22 hReach
  have hLive : VaultLive c ms := vaultLive_of_auditLedgerFunds hFunds ms
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, hMs, hpLookup,
    hPOwn, hPSz, hPMag, hPDex, hEach, hImBound⟩ :=
    withdrawCollateralIMAtCurrentMarks_proved c pid ms sg ix hSetup hLive hNe22 hPos hOp hOk
  have hDexEq : dex.key = dexKey := hDex dex _ hMs
  have hPDex' : (PortfolioHeader.readBytes pAcct.data).dex = dexKey := hPDex.trans hDexEq
  have hExact : pflTotalsExact pAcct.data := hInv.2.2 pfl.key pAcct hpLookup hPOwn hPSz hPMag hPDex'
  exact ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, hMs, hpLookup,
    hPOwn, hPSz, hPMag, hPDex', hExact, hEach, hImBound hExact⟩

end Percolator.Core.Proofs
