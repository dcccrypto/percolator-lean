import Percolator.Verify.TypedRefreshDslBridge

/-!
# Percolator.Verify.TypedTradeDslBridge

Exact semantic equivalence on valid serialized Agave inputs between the deployed `#128` DSL
Op 11 handler (`Impl.handleTradeDsl`) and the legacy `TradeAndLiqOps.handleTrade` specification.
-/
namespace Percolator.Verify.TypedTradeDslBridge

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedRefreshDslBridge

theorem handleTradeDsl_eq_spec (input : Ptr) :
    Impl.handleTradeDsl input = Impl.tradeSpec input :=
  verifiedBody_eq ..

private theorem trade6Roles_wf : DupRole.WellFormed trade6Roles := by
  intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | i, hi⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact ⟨by
      change 3 < 5
      decide, rfl⟩
  · omega

@[inline] private def tradeDispatchBody (dex mkt pflL pflS : AccountView)
    (pid trailStart trailCnt : UInt64) (mode : UInt8) (qty execPrice : UInt64) : SolanaM Unit := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 (if trailCnt > 0 then trailStart else 0)
  storeU64 freshCtx 32 trailCnt
  let args ← stackAlloc 40
  storeU64 args 0 (AccountView.keyPtr mkt)
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 execPrice
  storeU64 args 32 freshCtx
  if mode == 4 then
    tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
  else
    tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args

private theorem tradeTail_iff (dex mkt pflL ownerL pflS ownerS : AccountView)
    (ixSl : IxData) (pid : Ptr) (k : UInt8 → UInt64 → UInt64 → SolanaM Unit) (s sPost : SvmState) :
    let accs : Fin 6 → AccountView := fun i =>
      match i.val with | 0 => dex | 1 => mkt | 2 => pflL | 3 => ownerL | 4 => pflS | _ => ownerS
    ((do
      SolanaM.require (ixSl.len >= 10) Err.invalidInstructionData
      let (qty, execPrice) ← tradeHeaderQuery.run ⟨accs, ixSl, pid⟩
      let mode ← loadU8 ixSl.ptr 1
      k mode qty execPrice) s = .ok () sPost) ↔
    ((do
      SolanaM.require (ixSl.len >= 10) Err.invalidInstructionData
      requireSigner ownerL
      requireSigner ownerS
      requireWritable dex
      requireWritable mkt
      requireWritable pflL
      requireWritable pflS
      requireKeyNe (AccountView.keyPtr pflL) (AccountView.keyPtr pflS) PErr.aliasedAccounts
      checkOwnedMagic dex pid Dex.size MAGIC_DEX PErr.invalidMagic
      checkOwnedMagic mkt pid Market.size MAGIC_MARKET PErr.invalidMagic
      checkOwnedMagic pflL pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
      checkOwnedMagic pflS pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_dex (AccountView.dataPtr pflL) (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_dex (AccountView.dataPtr pflS) (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_owner (AccountView.dataPtr pflL) (AccountView.keyPtr ownerL) PErr.ownerMismatch
      PortfolioHeader.require_owner (AccountView.dataPtr pflS) (AccountView.keyPtr ownerS) PErr.ownerMismatch
      let mode ← loadU8 ixSl.ptr 1
      let qty ← loadU64 ixSl.ptr 2
      let execPrice ← if ixSl.len >= 18 then loadU64 ixSl.ptr 10 else Pure.pure 0
      SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
      k mode qty execPrice) s = .ok () sPost) := by
  intro accs
  let cur : Query.Cursor (Fin 6) := ⟨accs, ixSl, pid⟩
  by_cases hIx10 : ixSl.len ≥ 10
  · have hReq10 : SolanaM.require (decide (ixSl.len ≥ 10)) Err.invalidInstructionData s = .ok () s := by
      simp [SolanaM.require, hIx10, SolanaM.pure]
    have hRoReq10 : ∀ t, SolanaM.require (decide (ixSl.len ≥ 10)) Err.invalidInstructionData s = .ok () t → t = s :=
      fun t h => ((require_ok_iff ..).mp h).2
    rw [ro_check_ok_iff hRoReq10, ro_check_ok_iff hRoReq10]
    simp only [hReq10, true_and]
    have hSpec0 := acctSpec_owned_ok_iff (l := 10) (0 : Fin 6) Dex.size MAGIC_DEX (by decide) cur s
    have hSpec1 := acctSpec_owned_ok_iff (l := 10) (1 : Fin 6) Market.size MAGIC_MARKET (by decide) cur s
    have hSpec2 := acctSpec_owned_ok_iff (l := 10) (2 : Fin 6) PflOff.size MAGIC_PORTFOLIO (by decide) cur s
    have hSpec4 := acctSpec_owned_ok_iff (l := 10) (4 : Fin 6) PflOff.size MAGIC_PORTFOLIO (by decide) cur s
    have hRoSame : ∀ (a b : Query.Key (Fin 6)) (err : UInt64) (t : SvmState),
        (Query.bind (Query.same (l := 10) a b) fun eq => Query.check eq err).run cur s = .ok () t → t = s :=
      fun a b err t h => requireKeyEq_ro _ _ _ s t ((querySame_ok_iff a b err cur s t).mp h)
    have hRoNe : ∀ t,
        (Query.bind (Query.same (l := 10) (.account 2) (.account 4)) fun eq =>
          Query.check (!eq) PErr.aliasedAccounts).run cur s = .ok () t → t = s :=
      fun t h => requireKeyNe_ro _ _ _ s t ((queryNotSame_ok_iff 2 4 _ cur s t).mp h)
    have hRoSig3 : ∀ t, (signerSpec.check (l := 10) (3 : Fin 6)).run cur s = .ok () t → t = s :=
      fun t h => requireSigner_ro ownerL s t ((signerSpec_ok_iff 3 cur s t).mp h)
    have hRoSig5 : ∀ t, (signerSpec.check (l := 10) (5 : Fin 6)).run cur s = .ok () t → t = s :=
      fun t h => requireSigner_ro ownerS s t ((signerSpec_ok_iff 5 cur s t).mp h)
    let ep : UInt64 := if ixSl.len ≥ 18 then s.readU64 (ixSl.ptr + 10) else 0
    have hEpQ : (Query.branch (l := 10) (decide (ixSl.len ≥ 18)) (Query.argAt 10) (Query.pure 0)).run cur s =
        .ok ep s := by
      dsimp only [Query.branch, Query.argAt, Query.pure, loadU64, rawLoadU64, cur, ep]
      by_cases h18 : ixSl.len ≥ 18
      · simp [h18]
      · simp [h18]
    have hQry : ∀ q t, tradeHeaderQuery.run cur s = .ok q t ↔
        (t = s ∧ q = (s.readU64 (ixSl.ptr + 2), ep) ∧
         (requireSigner ownerL) s = .ok () s ∧ (requireSigner ownerS) s = .ok () s ∧
         (requireWritable dex) s = .ok () s ∧ (requireWritable mkt) s = .ok () s ∧
         (requireWritable pflL) s = .ok () s ∧ (requireWritable pflS) s = .ok () s ∧
         requireKeyNe (AccountView.keyPtr pflL) (AccountView.keyPtr pflS) PErr.aliasedAccounts s = .ok () s ∧
         checkOwnedMagic dex pid Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s ∧
         checkOwnedMagic mkt pid Market.size MAGIC_MARKET PErr.invalidMagic s = .ok () s ∧
         checkOwnedMagic pflL pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s ∧
         checkOwnedMagic pflS pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s ∧
         Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
         PortfolioHeader.require_dex (AccountView.dataPtr pflL) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
         PortfolioHeader.require_dex (AccountView.dataPtr pflS) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
         PortfolioHeader.require_owner (AccountView.dataPtr pflL)
           (AccountView.keyPtr ownerL) PErr.ownerMismatch s = .ok () s ∧
         PortfolioHeader.require_owner (AccountView.dataPtr pflS)
           (AccountView.keyPtr ownerS) PErr.ownerMismatch s = .ok () s ∧
         ep ≤ MAX_PRICE) := by
      intro q t
      have hDexSpec : (dexSpec : AccountSpec (Fin 6)) = ownedAccSpec Dex.size MAGIC_DEX := rfl
      have hMktSpec : (marketSpec : AccountSpec (Fin 6)) = ownedAccSpec Market.size MAGIC_MARKET := rfl
      have hPflSpec : (portfolioSpec : AccountSpec (Fin 6)) = ownedAccSpec PflOff.size MAGIC_PORTFOLIO := rfl
      have hRoCheckSpecs6 : ∀ u, (checkSpecs (l := 10) tradePrefixSpecs).run cur s = .ok () u → u = s := by
        intro u h
        simp only [tradePrefixSpecs, checkSpecs, hDexSpec, hMktSpec, hPflSpec] at h
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, h⟩
        cases hRoSig3 s1 h1
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s2, h2, h⟩
        cases hRoSig5 s2 h2
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s3, h3, h⟩
        cases ownedSpec_ro (l := 10) 0 Dex.size MAGIC_DEX (by decide) cur s s3 h3
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s4, h4, h⟩
        cases ownedSpec_ro (l := 10) 1 Market.size MAGIC_MARKET (by decide) cur s s4 h4
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s5, h5, h⟩
        cases ownedSpec_ro (l := 10) 2 PflOff.size MAGIC_PORTFOLIO (by decide) cur s s5 h5
        rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s6, h6, h⟩
        cases ownedSpec_ro (l := 10) 4 PflOff.size MAGIC_PORTFOLIO (by decide) cur s s6 h6
        exact (SvmStep.ok.inj h).2.symm
      have hCheckSpecs6 : (checkSpecs (l := 10) tradePrefixSpecs).run cur s = .ok () s ↔
          ((signerSpec.check (l := 10) (3 : Fin 6)).run cur s = .ok () s ∧
           (signerSpec.check (l := 10) (5 : Fin 6)).run cur s = .ok () s ∧
           ((ownedAccSpec Dex.size MAGIC_DEX).check (l := 10) (0 : Fin 6)).run cur s = .ok () s ∧
           ((ownedAccSpec Market.size MAGIC_MARKET).check (l := 10) (1 : Fin 6)).run cur s = .ok () s ∧
           ((ownedAccSpec PflOff.size MAGIC_PORTFOLIO).check (l := 10) (2 : Fin 6)).run cur s = .ok () s ∧
           ((ownedAccSpec PflOff.size MAGIC_PORTFOLIO).check (l := 10) (4 : Fin 6)).run cur s = .ok () s) := by
        simp only [tradePrefixSpecs, checkSpecs, hDexSpec, hMktSpec, hPflSpec]
        rw [ro_qbind_ok_iff hRoSig3, ro_qbind_ok_iff hRoSig5,
          ro_qbind_ok_iff (ownedSpec_ro (l := 10) 0 Dex.size MAGIC_DEX (by decide) cur s),
          ro_qbind_ok_iff (ownedSpec_ro (l := 10) 1 Market.size MAGIC_MARKET (by decide) cur s),
          ro_qbind_ok_iff (ownedSpec_ro (l := 10) 2 PflOff.size MAGIC_PORTFOLIO (by decide) cur s),
          ro_qbind_ok_iff (ownedSpec_ro (l := 10) 4 PflOff.size MAGIC_PORTFOLIO (by decide) cur s)]
        simp [Pure.pure, Query.pure, SolanaM.pure]
      have hDisj1Ok : ∀ u, (checkDistinct (l := 10) PErr.aliasedAccounts [(2, 4)]).run cur s = .ok () u ↔
          requireKeyNe (AccountView.keyPtr pflL) (AccountView.keyPtr pflS) PErr.aliasedAccounts s = .ok () u := by
        intro u
        have hEq : (checkDistinct (l := 10) PErr.aliasedAccounts [(2, 4)]).run cur s =
            ((Query.bind (Query.same (l := 10) (.account 2) (.account 4)) fun eq =>
              Query.check (!eq) PErr.aliasedAccounts).run cur >>= fun _ => SolanaM.pure ()) s := by
          simp only [checkDistinct, Bind.bind, Query.bind, Query.pure, Pure.pure, SolanaM.bind]
          cases (Query.same (l := 10) (.account 2) (.account 4)).run cur s
          · rfl
          · rfl
        rw [hEq, ro_check_ok_iff hRoNe, queryNotSame_ok_iff]
        simp only [cur, accs, SolanaM.pure, SvmStep.ok.injEq, true_and]
        constructor
        · intro ⟨hNe, hu⟩
          cases hu
          exact hNe
        · intro hNe
          cases requireKeyNe_ro _ _ _ s u hNe
          exact ⟨hNe, rfl⟩
      have hRoDisj1 : ∀ u, (checkDistinct (l := 10) PErr.aliasedAccounts [(2, 4)]).run cur s = .ok () u → u = s :=
        fun u h => requireKeyNe_ro _ _ _ s u ((hDisj1Ok u).mp h)
      have hDisj1 := hDisj1Ok s
      have hSzStep : ∀ (i : Fin 6) (sz : UInt64) (k : Unit → Query (Fin 6) 10 (UInt64 × UInt64)),
          (Query.size (ι := Fin 6) (l := 10) i >>= fun v =>
            Query.check (v == sz) Err.invalidAccountData >>= k).run cur s = .ok q t ↔
          ((Query.check (ι := Fin 6) (l := 10) (s.readU64 (cur.slot i + ABI.accDataLenOffset) == sz)
              Err.invalidAccountData).run cur s = .ok () s ∧ (k ()).run cur s = .ok q t) := by
        intro i sz k
        exact ro_qbind_ok_iff (queryCheck_ro _ _ cur s)
      have hSameStep : ∀ (x y : Query.Key (Fin 6)) (err : UInt64)
          (k : Unit → Query (Fin 6) 10 (UInt64 × UInt64)),
          (Query.same (l := 10) x y >>= fun eq => Query.check eq err >>= k).run cur s = .ok q t ↔
          ((Query.bind (Query.same (l := 10) x y) fun eq => Query.check eq err).run cur s = .ok () s ∧
            (k ()).run cur s = .ok q t) := by
        intro x y err k
        have hAssoc : (Query.same (l := 10) x y >>= fun eq => Query.check eq err >>= k).run cur s =
            ((Query.same (l := 10) x y >>= fun eq => Query.check eq err) >>= k).run cur s := by
          simp only [Bind.bind, Query.bind, SolanaM.bind]
          cases (Query.same (l := 10) x y).run cur s
          · rfl
          · rfl
        rw [hAssoc]
        exact ro_qbind_ok_iff (hRoSame x y err)
      have hArgStep : ∀ (off : UInt64) (h : off.toNat + 8 ≤ 10) (k : UInt64 → Query (Fin 6) 10 (UInt64 × UInt64)),
          (Query.arg (ι := Fin 6) (l := 10) off h >>= k).run cur s =
            (k (s.readU64 (ixSl.ptr + off))).run cur s := fun _ _ _ => rfl
      have hIxLenStep : ∀ (k : UInt64 → Query (Fin 6) 10 (UInt64 × UInt64)),
          (Query.ixLen (ι := Fin 6) (l := 10) >>= k).run cur s = (k ixSl.len).run cur s := fun _ => rfl
      unfold tradeHeaderQuery guardedRead
      rw [ro_qbind_ok_iff hRoCheckSpecs6, hCheckSpecs6, ro_qbind_ok_iff hRoDisj1, hDisj1]
      rw [hSzStep 0 Dex.size, hSzStep 1 Market.size, hSzStep 2 PflOff.size, hSzStep 4 PflOff.size,
        hSameStep _ _ _, hSameStep _ _ _, hSameStep _ _ _, hSameStep _ _ _, hSameStep _ _ _]
      rw [signerSpec_ok_iff, signerSpec_ok_iff,
        querySame_ok_iff, querySame_ok_iff, querySame_ok_iff, querySame_ok_iff, querySame_ok_iff]
      rw [hArgStep 2 (by decide), hIxLenStep]
      have hBranchStep : ∀ (k : UInt64 → Query (Fin 6) 10 (UInt64 × UInt64)),
          (Query.branch (ι := Fin 6) (l := 10) (decide (ixSl.len ≥ 18))
            (Query.argAt 10) (Query.pure 0) >>= k).run cur s =
            (k ep).run cur s := by
        intro k
        simp only [Bind.bind, Query.bind, SolanaM.bind, hEpQ]
      rw [hBranchStep, ro_qbind_ok_iff (queryCheck_ro _ _ cur s)]
      have hEpReq : (Query.check (ι := Fin 6) (l := 10) (decide (ep ≤ MAX_PRICE)) PErr.invalidParams).run cur s =
          .ok () s ↔ ep ≤ MAX_PRICE := by
        dsimp only [Query.check, SolanaM.require]
        by_cases h : ep ≤ MAX_PRICE
        · simp [h, SolanaM.pure]
        · simp [h, SolanaM.fail]
      rw [hEpReq]
      simp only [Query.Key.ptr, cur, accs, Pure.pure, Query.pure, SolanaM.pure,
        SvmStep.ok.injEq, eq_comm (a := t)]
      constructor
      · intro ⟨⟨h3, h5, h0, h1, h2, h4⟩, hNe, hSz0, hSz1, hSz2, hSz4, hD1, hD2, hD4, hO2, hO4, hEp, hEqP, hEqT⟩
        have ⟨hW0, hC0⟩ := hSpec0.mp ⟨h0, hSz0⟩
        have ⟨hW1, hC1⟩ := hSpec1.mp ⟨h1, hSz1⟩
        have ⟨hW2, hC2⟩ := hSpec2.mp ⟨h2, hSz2⟩
        have ⟨hW4, hC4⟩ := hSpec4.mp ⟨h4, hSz4⟩
        exact ⟨hEqT, hEqP.symm, h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4,
          hD1, hD2, hD4, hO2, hO4, hEp⟩
      · intro ⟨hEqT, hEqP, h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4,
          hD1, hD2, hD4, hO2, hO4, hEp⟩
        have ⟨h0, hSz0⟩ := hSpec0.mpr ⟨hW0, hC0⟩
        have ⟨h1, hSz1⟩ := hSpec1.mpr ⟨hW1, hC1⟩
        have ⟨h2, hSz2⟩ := hSpec2.mpr ⟨hW2, hC2⟩
        have ⟨h4, hSz4⟩ := hSpec4.mpr ⟨hW4, hC4⟩
        exact ⟨⟨h3, h5, h0, h1, h2, h4⟩, hNe, hSz0, hSz1, hSz2, hSz4, hD1, hD2, hD4, hO2, hO4,
          hEp, hEqP.symm, hEqT⟩
    rw [bind_ok_iff]
    rw [ro_check_ok_iff (requireSigner_ro ownerL s), ro_check_ok_iff (requireSigner_ro ownerS s),
      ro_check_ok_iff (requireWritable_ro dex s), ro_check_ok_iff (requireWritable_ro mkt s),
      ro_check_ok_iff (requireWritable_ro pflL s), ro_check_ok_iff (requireWritable_ro pflS s),
      ro_check_ok_iff (requireKeyNe_ro _ _ _ s),
      ro_check_ok_iff (checkOwnedMagic_ro dex pid Dex.size MAGIC_DEX PErr.invalidMagic s),
      ro_check_ok_iff (checkOwnedMagic_ro mkt pid Market.size MAGIC_MARKET PErr.invalidMagic s),
      ro_check_ok_iff (checkOwnedMagic_ro pflL pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s),
      ro_check_ok_iff (checkOwnedMagic_ro pflS pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic s)]
    dsimp only [Market.require_dex, PortfolioHeader.require_dex, PortfolioHeader.require_owner]
    rw [ro_check_ok_iff (requireKeyEq_ro _ _ _ s), ro_check_ok_iff (requireKeyEq_ro _ _ _ s),
      ro_check_ok_iff (requireKeyEq_ro _ _ _ s), ro_check_ok_iff (requireKeyEq_ro _ _ _ s),
      ro_check_ok_iff (requireKeyEq_ro _ _ _ s)]
    have hTailRhs : ((do
        let mode ← loadU8 ixSl.ptr 1
        let qty ← loadU64 ixSl.ptr 2
        let execPrice ← if ixSl.len >= 18 then loadU64 ixSl.ptr 10 else Pure.pure 0
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        k mode qty execPrice) s = .ok () sPost) ↔
        (ep ≤ MAX_PRICE ∧
          k (s.readU8 (ixSl.ptr + 1)) (s.readU64 (ixSl.ptr + 2)) ep s = .ok () sPost) := by
      have hStep : ((do
          let mode ← loadU8 ixSl.ptr 1
          let qty ← loadU64 ixSl.ptr 2
          let execPrice ← if ixSl.len >= 18 then loadU64 ixSl.ptr 10 else Pure.pure 0
          SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
          k mode qty execPrice) s) =
          (SolanaM.require (decide (ep ≤ MAX_PRICE)) PErr.invalidParams >>= fun _ =>
            k (s.readU8 (ixSl.ptr + 1)) (s.readU64 (ixSl.ptr + 2)) ep) s := by
        dsimp only [ep]
        by_cases h18 : ixSl.len ≥ 18
        · simp only [h18, ↓reduceIte]
          rfl
        · simp only [h18, ↓reduceIte]
          rfl
      rw [hStep]
      dsimp only [Bind.bind, SolanaM.bind, SolanaM.require]
      by_cases h : ep ≤ MAX_PRICE
      · simp [h, SolanaM.pure]
      · simp [h, SolanaM.fail]
    rw [hTailRhs]
    simp only [cur, hQry]
    constructor
    · intro ⟨⟨_, _⟩, _, ⟨rfl, hEqP, h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4,
          hD1, hD2, hD4, hO2, hO4, hEp⟩, hRun⟩
      rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
      exact ⟨h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4, hD1, hD2, hD4, hO2, hO4, hEp, hRun⟩
    · intro ⟨h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4, hD1, hD2, hD4, hO2, hO4, hEp, hRun⟩
      exact ⟨(s.readU64 (ixSl.ptr + 2), ep), s,
        ⟨rfl, rfl, h3, h5, hW0, hW1, hW2, hW4, hNe, hC0, hC1, hC2, hC4, hD1, hD2, hD4, hO2, hO4, hEp⟩, hRun⟩
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, decide_eq_false hIx10,
      Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

/-- **Op 11 (`Trade`) Exact Equivalence** on valid serialized Agave inputs. -/
theorem handleTradeDsl_iff_old {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {s sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hMem : s.mem = (serializeTx c ms sg ix p).mem) :
    Impl.handleTradeDsl ACC_MEM_LO s = .ok () sPost ↔
      handleTrade ACC_MEM_LO s = .ok () sPost := by
  rw [handleTradeDsl_eq_spec]
  unfold tradeSpec handleTrade
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix p hB)
  have hSetup : ∀ (hk : 6 ≤ (txAccSpecs c ms sg).length),
      UInt64.ofNat (txAccSpecs c ms sg).length - 6 = UInt64.ofNat ((txAccSpecs c ms sg).length - 6) ∧
      (if UInt64.ofNat (txAccSpecs c ms sg).length > 6 then
          UInt64.ofNat (txAccSpecs c ms sg).length - 6 else 0) =
        UInt64.ofNat ((txAccSpecs c ms sg).length - 6) := by
    intro hk
    have hLenLt := hv.lenLt64
    have hGe6 : (6 : UInt64) ≤ UInt64.ofNat (txAccSpecs c ms sg).length :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt]
        exact hk)
    have hSub : UInt64.ofNat (txAccSpecs c ms sg).length - 6 =
        UInt64.ofNat ((txAccSpecs c ms sg).length - 6) :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le _ _ hGe6]
        simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt,
          Nat.mod_eq_of_lt (by omega : (txAccSpecs c ms sg).length - 6 < 2 ^ 64)])
    refine ⟨hSub, ?_⟩
    by_cases hGt : UInt64.ofNat (txAccSpecs c ms sg).length > 6
    · simp [hGt, hSub]
    · have hEq6 : (txAccSpecs c ms sg).length = 6 := by
        have hlt := UInt64.lt_iff_toNat_lt (a := 6) (b := UInt64.ofNat (txAccSpecs c ms sg).length)
        have h6n : (6 : UInt64).toNat = 6 := rfl
        rw [h6n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt] at hlt
        have hNotLt : ¬ (6 < (txAccSpecs c ms sg).length) := fun h => hGt (hlt.mpr h)
        omega
      simp [hEq6]
  have hRes5Ok : ∀ (hk : 6 ≤ (txAccSpecs c ms sg).length) (ownerS : AccountView),
      ResolvedSlotOk ACC_MEM_LO (txAccSpecs c ms sg) hk trade6Roles 5 ownerS →
      AccountView.resolveDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) 3
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) PErr.aliasedAccounts s = .ok ownerS s := by
    intro hk ownerS hS5
    simp only [ResolvedSlotOk, trade6Roles] at hS5
    rcases hS5 with ⟨rfl, hNd⟩ | ⟨_, rfl, _, hD, hI⟩
    · have hS := hv.slotsValid (5 : Fin 6).val (by omega)
      simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hS
      have hM : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) = ABI.nonDupMarker := hS.1
      dsimp only [AccountView.resolveDup, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, Pure.pure]
      simp [hM, SolanaM.pure]
      rfl
    · have hS := hv.slotsValid (5 : Fin 6).val (by omega)
      simp only [ValidAccSlot, hD, ↓reduceIte] at hS
      have hM : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) =
          ((txAccSpecs c ms sg)[5]'(by omega)).dupIdx := hS.1
      have hIdx : ((txAccSpecs c ms sg)[5]'(by omega)).dupIdx = 3 := hI
      have h3ne : (3 : UInt8) ≠ ABI.nonDupMarker := by decide
      dsimp only [AccountView.resolveDup, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, Pure.pure]
      simp [hM, hIdx, h3ne, SolanaM.require, SolanaM.bind, SolanaM.pure]
  have hNdOk : ∀ (hk : 6 ≤ (txAccSpecs c ms sg).length)
      (hNd5 : ∀ k (hkl : k < 5), ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false)
      (k : Nat) (hkl : k < 5),
      AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) PErr.aliasedAccounts s = .ok () s := by
    intro hk hNd5 k hkl
    have hS := hv.slotsValid k (by omega)
    simp only [ValidAccSlot, hNd5 k hkl, Bool.false_eq_true, ↓reduceIte] at hS
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hS.1, rfl⟩
  have hUnpack : ∀ r t, TradePrefixAccs.unpack ACC_MEM_LO s = .ok r t ↔
      (t = s ∧ ∃ (hk : 6 ≤ (txAccSpecs c ms sg).length) (ownerS : AccountView),
        (∀ k (hkl : k < 5), ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false) ∧
        ResolvedSlotOk ACC_MEM_LO (txAccSpecs c ms sg) hk trade6Roles 5 ownerS ∧
        r = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1,
          accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3,
          accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4, ownerS,
          { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size },
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)) := by
    intro r t
    unfold TradePrefixAccs.unpack
    constructor
    · intro h
      rcases (bind_ok_iff ..).mp h with ⟨⟨_, _, _, _, _, _, _, _⟩, t0, hP6, hR0⟩
      obtain ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hP6
      dsimp only at hR0
      obtain ⟨⟨⟩, t1, h0, hR1⟩ := (bind_ok_iff ..).mp hR0
      obtain ⟨hM0, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h0
      obtain ⟨⟨⟩, t2, h1, hR2⟩ := (bind_ok_iff ..).mp hR1
      obtain ⟨hM1, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h1
      obtain ⟨⟨⟩, t3, h2, hR3⟩ := (bind_ok_iff ..).mp hR2
      obtain ⟨hM2, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h2
      obtain ⟨⟨⟩, t4, h3, hR4⟩ := (bind_ok_iff ..).mp hR3
      obtain ⟨hM3, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h3
      obtain ⟨⟨⟩, t5, h4, hR5⟩ := (bind_ok_iff ..).mp hR4
      obtain ⟨hM4, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp h4
      obtain ⟨ownerS, t6, h5, hRet⟩ := (bind_ok_iff ..).mp hR5
      obtain ⟨rfl, hC5⟩ := hv.resolveDup_ok (k := 5) (by omega) h5
      obtain ⟨hEqR, hEqT⟩ := (pure_ok_iff ..).mp hRet
      have hNd : ∀ k (hkl : k < 5), ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false := by
        intro k hkl
        match k with
        | 0 => exact nonDup_of_marker_on_validInput hv (by omega) hM0
        | 1 => exact nonDup_of_marker_on_validInput hv (by omega) hM1
        | 2 => exact nonDup_of_marker_on_validInput hv (by omega) hM2
        | 3 => exact nonDup_of_marker_on_validInput hv (by omega) hM3
        | 4 => exact nonDup_of_marker_on_validInput hv (by omega) hM4
      have hS5 : ResolvedSlotOk ACC_MEM_LO (txAccSpecs c ms sg) hk trade6Roles 5 ownerS := by
        simp only [ResolvedSlotOk, trade6Roles]
        exact hC5.elim Or.inl fun ⟨h1, h2, h3⟩ => Or.inr ⟨by omega, h1, hNd 3 (by decide), h2, h3⟩
      exact ⟨hEqT, hk, ownerS, hNd, hS5, hEqR⟩
    · intro ⟨ht, hk, ownerS, hNd5, hS5, hr⟩
      cases ht
      cases hr
      have hNdL (k : Nat) (hkl : k < 5) :
          LeanSVM.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) PErr.aliasedAccounts s = .ok () s :=
        hNdOk hk hNd5 k hkl
      have hBind : ∀ {α β : Type} (m : SolanaM α) (a : α) (f : α → SolanaM β),
          m s = .ok a s → (m >>= f) s = f a s := fun m a f hm => by
        simp only [Bind.bind, SolanaM.bind, hm]
      rw [hBind _ _ _ (hv.parse6_valid hk)]
      dsimp only
      have hRes5L : AccountView.resolveDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) (UInt8.ofNat 3)
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) PErr.aliasedAccounts s = .ok ownerS s :=
        hRes5Ok hk ownerS hS5
      rw [hBind _ _ _ (hNdL 0 (by decide)), hBind _ _ _ (hNdL 1 (by decide)),
        hBind _ _ _ (hNdL 2 (by decide)), hBind _ _ _ (hNdL 3 (by decide)),
        hBind _ _ _ (hNdL 4 (by decide)), hBind _ _ _ hRes5L]
      rfl
  have hPrefixL : ∀ (cont : (Fin 6 → AccountView) → Ptr → UInt64 → IxData → Ptr → SolanaM Unit),
      withPrefixWithDup 6 trade6Roles ACC_MEM_LO PErr.aliasedAccounts cont s = .ok () sPost ↔
      ∃ (hk : 6 ≤ (txAccSpecs c ms sg).length) (ownerS : AccountView),
        (∀ k (hkl : k < 5), ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false) ∧
        ResolvedSlotOk ACC_MEM_LO (txAccSpecs c ms sg) hk trade6Roles 5 ownerS ∧
        cont (fun i => match i.val with
          | 0 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
          | 1 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
          | 2 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
          | 3 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3
          | 4 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4
          | _ => ownerS)
          (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6)
          (UInt64.ofNat ((txAccSpecs c ms sg).length - 6))
          { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size }
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) s = .ok () sPost := by
    intro cont
    constructor
    · intro h
      obtain ⟨hk, accs, hSlots, _, hCont⟩ := withPrefixWithDup_ok (by decide) trade6Roles_wf hv h
      have hDist : ∀ i : Fin 6, i.val < 5 →
          accs i = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val ∧
          ((txAccSpecs c ms sg)[i.val]'(by omega)).isDup = false := by
        intro i hi
        have hSi := hSlots i
        have hr : trade6Roles i = .distinct := by
          rcases i with ⟨_ | _ | _ | _ | _ | _ | i, _⟩
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · simp at hi
          · dsimp at hi
            omega
        simpa only [ResolvedSlotOk, hr] using hSi
      have hAccsEq : accs = fun i : Fin 6 =>
          match i.val with
          | 0 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
          | 1 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
          | 2 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
          | 3 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3
          | 4 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4
          | _ => accs 5 := by
        funext i
        rcases i with ⟨_ | _ | _ | _ | _ | _ | i, hi⟩
        · exact (hDist ⟨0, by decide⟩ (by decide)).1
        · exact (hDist ⟨1, by decide⟩ (by decide)).1
        · exact (hDist ⟨2, by decide⟩ (by decide)).1
        · exact (hDist ⟨3, by decide⟩ (by decide)).1
        · exact (hDist ⟨4, by decide⟩ (by decide)).1
        · rfl
        · omega
      refine ⟨hk, accs 5, fun k hkl => (hDist ⟨k, by omega⟩ hkl).2, hSlots 5, ?_⟩
      rw [← hAccsEq]
      exact hCont
    · intro ⟨hk, ownerS, hNd5, hS5, hCont⟩
      unfold withPrefixWithDup
      have hLenLt := hv.lenLt64
      have hGe6 : decide (UInt64.ofNat (txAccSpecs c ms sg).length ≥ UInt64.ofNat 6) = true := by
        rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hLenLt]
        exact hk
      have hSub : UInt64.ofNat (txAccSpecs c ms sg).length - UInt64.ofNat 6 =
          UInt64.ofNat ((txAccSpecs c ms sg).length - 6) := (hSetup hk).1
      have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := by
        cases (txAccSpecs c ms sg)
        · exact (UInt64.add_zero _).symm
        · exact (UInt64.add_zero _).symm
      have hNum : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat (txAccSpecs c ms sg).length) s :=
        congrArg (fun v => SvmStep.ok v s) hv.numAccsEq
      have hIxRd : rawLoadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) s = .ok (UInt64.ofNat ix.size) s :=
        congrArg (fun v => SvmStep.ok v s) hv.ixLenEq
      have hFun : (fun j : Fin 6 =>
          if j.val = 5 then ownerS
          else if j.val = 4 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4
          else if j.val = 3 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3
          else if j.val = 2 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
          else if j.val = 1 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
          else if j.val = 0 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
          else 0) =
          fun i : Fin 6 => match i.val with
            | 0 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
            | 1 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
            | 2 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
            | 3 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3
            | 4 => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4
            | _ => ownerS := by
        funext i
        rcases i with ⟨_ | _ | _ | _ | _ | _ | i, hi⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
      have hBindStep : ∀ {α β : Type} (m : SolanaM α) (a : α) (f : α → SolanaM β),
          m s = .ok a s → (m >>= f) s = f a s := fun m a f hm => by
        simp only [Bind.bind, SolanaM.bind, hm]
      have hReq6Ok : SolanaM.require (decide (UInt64.ofNat (txAccSpecs c ms sg).length ≥ UInt64.ofNat 6))
          Err.notEnoughAccountKeys s = .ok () s := by
        dsimp only [SolanaM.require]
        rw [hGe6]
        rfl
      rw [hBindStep _ _ _ hNum, hBindStep _ _ _ hReq6Ok, hFirst]
      have hNdR : ∀ (k : Nat) (hkl : k < 5) (acc : Fin 6 → AccountView),
          resolveRole trade6Roles (fun j => if j.val = k then accPtr ACC_MEM_LO (txAccSpecs c ms sg) k else acc j)
            PErr.aliasedAccounts ⟨k, by omega⟩ s = .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) s := by
        intro k hkl acc
        have hr : trade6Roles ⟨k, by omega⟩ = .distinct := by
          rcases k with _ | _ | _ | _ | _ | _
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · omega
        simp only [resolveRole, hr, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
          hNdOk hk hNd5 k hkl]
      rw [walkDupPrefix, hBindStep _ _ _ (hNdR 0 (by decide) _),
        hBindStep _ _ _ (hv.nextCursor_at (k := 0) (by omega))]
      rw [walkDupPrefix, hBindStep _ _ _ (hNdR 1 (by decide) _),
        hBindStep _ _ _ (hv.nextCursor_at (k := 1) (by omega))]
      rw [walkDupPrefix, hBindStep _ _ _ (hNdR 2 (by decide) _),
        hBindStep _ _ _ (hv.nextCursor_at (k := 2) (by omega))]
      rw [walkDupPrefix, hBindStep _ _ _ (hNdR 3 (by decide) _),
        hBindStep _ _ _ (hv.nextCursor_at (k := 3) (by omega))]
      rw [walkDupPrefix, hBindStep _ _ _ (hNdR 4 (by decide) _),
        hBindStep _ _ _ (hv.nextCursor_at (k := 4) (by omega))]
      have hRes5R : resolveRole trade6Roles
          (fun j : Fin 6 =>
            if j.val = 5 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5
            else if j.val = 4 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4
            else if j.val = 3 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3
            else if j.val = 2 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2
            else if j.val = 1 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1
            else if j.val = 0 then accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
            else 0)
          PErr.aliasedAccounts ⟨5, by decide⟩ s = .ok ownerS s := by
        simp only [resolveRole, trade6Roles, show (3 : Nat) < 6 by decide, ↓reduceDIte,
          show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 4 by decide, ↓reduceIte]
        exact hRes5Ok hk ownerS hS5
      rw [walkDupPrefix, hBindStep _ _ _ hRes5R,
        hBindStep _ _ _ (hv.nextCursor_at (k := 5) (by omega)), walkDupPrefix]
      rw [hSub, hBindStep _ _ _ (hv.skipAccounts_valid 6 hk), hBindStep _ _ _ hIxRd, hFun]
      exact hCont
  rw [hPrefixL, bind_ok_iff]
  simp only [hUnpack]
  have hNum : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat (txAccSpecs c ms sg).length) s :=
    congrArg (fun v => SvmStep.ok v s) hv.numAccsEq
  have hStageTail : ∀ (hk : 6 ≤ (txAccSpecs c ms sg).length) (k : UInt64 → UInt64 → SolanaM Unit),
      ((do
        let nAccs ← numAccounts ACC_MEM_LO
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then do
            let ownerSRaw ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
            AccountView.nextCursor ownerSRaw
          else Pure.pure 0
        k trailStart trailCnt) s =
        k (if UInt64.ofNat ((txAccSpecs c ms sg).length - 6) > 0 then
            nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6 else 0)
          (UInt64.ofNat ((txAccSpecs c ms sg).length - 6)) s) := by
    intro hk k
    have hTc := (hSetup hk).2
    have hBind : ∀ {α β : Type} (m : SolanaM α) (a : α) (f : α → SolanaM β),
        m s = .ok a s → (m >>= f) s = f a s := fun m a f hm => by
      simp only [Bind.bind, SolanaM.bind, hm]
    rw [hBind _ _ _ hNum]
    dsimp only
    rw [hTc]
    by_cases hPos : UInt64.ofNat ((txAccSpecs c ms sg).length - 6) > 0
    · simp only [hPos, ↓reduceIte]
      rw [hBind _ _ _ (hv.nextCursor_at (k := 4) (by omega)),
        hBind _ _ _ (hv.nextCursor_at (k := 5) (by omega))]
    · simp only [hPos, ↓reduceIte]
      rfl
  have hStageEq : ∀ (hk : 6 ≤ (txAccSpecs c ms sg).length) (dex mkt pflL pflS : AccountView)
      (pid : Ptr) (mode : UInt8) (qty execPrice : UInt64),
      pflS = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4 →
      ((do
        let nAccs ← numAccounts ACC_MEM_LO
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then do
            let ownerSRaw ← AccountView.nextCursor pflS
            AccountView.nextCursor ownerSRaw
          else Pure.pure 0
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr mkt)
        storeU64 args 8 mode.toUInt64
        storeU8 args 9 1
        storeU64 args 16 qty
        storeU64 args 24 execPrice
        storeU64 args 32 freshCtx
        if mode == 4 then
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
        else
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args) s =
        tradeDispatchBody dex mkt pflL pflS pid (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6)
          (UInt64.ofNat ((txAccSpecs c ms sg).length - 6)) mode qty execPrice s) := by
    intro hk dex mkt pflL pflS pid mode qty execPrice hpS
    cases hpS
    unfold tradeDispatchBody
    exact hStageTail hk fun trailStart trailCnt => do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mkt)
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if mode == 4 then
        tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) args
      else
        tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) args
  have hRw : ∀ (ownerS : AccountView) (f g : UInt8 → UInt64 → UInt64 → SolanaM Unit),
      (∀ m q e, f m q e s = g m q e s) →
      (do
        SolanaM.require (UInt64.ofNat ix.size >= 10) Err.invalidInstructionData
        requireSigner (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)
        requireSigner ownerS
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
        requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) PErr.aliasedAccounts
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          Dex.size MAGIC_DEX PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          Market.size MAGIC_MARKET PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        Market.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_owner (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)) PErr.ownerMismatch
        PortfolioHeader.require_owner (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4))
          (AccountView.keyPtr ownerS) PErr.ownerMismatch
        let mode ← loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 1
        let qty ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 2
        let execPrice ← if UInt64.ofNat ix.size >= 18 then
            loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 10
          else Pure.pure 0
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        f mode qty execPrice) s = .ok () sPost →
      (do
        SolanaM.require (UInt64.ofNat ix.size >= 10) Err.invalidInstructionData
        requireSigner (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)
        requireSigner ownerS
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
        requireWritable (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
        requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) PErr.aliasedAccounts
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          Dex.size MAGIC_DEX PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          Market.size MAGIC_MARKET PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        Market.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) PErr.dexMismatch
        PortfolioHeader.require_owner (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)) PErr.ownerMismatch
        PortfolioHeader.require_owner (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4))
          (AccountView.keyPtr ownerS) PErr.ownerMismatch
        let mode ← loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 1
        let qty ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 2
        let execPrice ← if UInt64.ofNat ix.size >= 18 then
            loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 10
          else Pure.pure 0
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        g mode qty execPrice) s = .ok () sPost := by
    intro ownerS f g hfg hRun
    have hRo10 : ∀ t, SolanaM.require (decide (UInt64.ofNat ix.size ≥ 10))
        Err.invalidInstructionData s = .ok () t → t = s :=
      fun t h => ((require_ok_iff ..).mp h).2
    rw [ro_check_ok_iff hRo10,
      ro_check_ok_iff (requireSigner_ro _ s), ro_check_ok_iff (requireSigner_ro _ s),
      ro_check_ok_iff (requireWritable_ro _ s), ro_check_ok_iff (requireWritable_ro _ s),
      ro_check_ok_iff (requireWritable_ro _ s), ro_check_ok_iff (requireWritable_ro _ s),
      ro_check_ok_iff (requireKeyNe_ro _ _ _ s),
      ro_check_ok_iff (checkOwnedMagic_ro _ _ _ _ _ s),
      ro_check_ok_iff (checkOwnedMagic_ro _ _ _ _ _ s),
      ro_check_ok_iff (checkOwnedMagic_ro _ _ _ _ _ s),
      ro_check_ok_iff (checkOwnedMagic_ro _ _ _ _ _ s)] at hRun ⊢
    dsimp only [Market.require_dex, PortfolioHeader.require_dex, PortfolioHeader.require_owner] at hRun ⊢
    rw [ro_check_ok_iff (requireKeyEq_ro _ _ _ s), ro_check_ok_iff (requireKeyEq_ro _ _ _ s),
      ro_check_ok_iff (requireKeyEq_ro _ _ _ s), ro_check_ok_iff (requireKeyEq_ro _ _ _ s),
      ro_check_ok_iff (requireKeyEq_ro _ _ _ s)] at hRun ⊢
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, hTail⟩ := hRun
    refine ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ?_⟩
    by_cases h18 : UInt64.ofNat ix.size ≥ 18
    · simp only [h18, ↓reduceIte] at hTail ⊢
      change (SolanaM.require (decide (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10) ≤ MAX_PRICE))
          PErr.invalidParams >>= fun _ =>
          f (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10))) s = .ok () sPost at hTail
      change (SolanaM.require (decide (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10) ≤ MAX_PRICE))
          PErr.invalidParams >>= fun _ =>
          g (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10))) s = .ok () sPost
      rw [ro_check_ok_iff (fun t h => ((require_ok_iff ..).mp h).2)] at hTail ⊢
      exact ⟨hTail.1, (hfg _ _ _).symm.trans hTail.2⟩
    · simp only [h18, ↓reduceIte] at hTail ⊢
      change (SolanaM.require (decide ((0 : UInt64) ≤ MAX_PRICE)) PErr.invalidParams >>= fun _ =>
          f (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2)) 0) s = .ok () sPost at hTail
      change (SolanaM.require (decide ((0 : UInt64) ≤ MAX_PRICE)) PErr.invalidParams >>= fun _ =>
          g (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1))
            (s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2)) 0) s = .ok () sPost
      rw [ro_check_ok_iff (fun t h => ((require_ok_iff ..).mp h).2)] at hTail ⊢
      exact ⟨hTail.1, (hfg _ _ _).symm.trans hTail.2⟩
  constructor
  · intro ⟨hk, ownerS, hNd5, hS5, hCont⟩
    refine ⟨_, s, ⟨rfl, hk, ownerS, hNd5, hS5, rfl⟩, ?_⟩
    have hEq := (tradeTail_iff (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) ownerS
      { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size }
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      (tradeDispatchBody (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
        (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6)
        (UInt64.ofNat ((txAccSpecs c ms sg).length - 6)))
      s sPost).mp hCont
    exact hRw ownerS _ _ (fun m q e => (hStageEq hk _ _ _ _ _ m q e rfl).symm) hEq
  · intro ⟨_, _, ⟨rfl, hk, ownerS, hNd5, hS5, rfl⟩, hCont⟩
    refine ⟨hk, ownerS, hNd5, hS5, ?_⟩
    exact (tradeTail_iff (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) ownerS
      { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size }
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      (tradeDispatchBody (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
        (nthCursorAt ACC_MEM_LO (txAccSpecs c ms sg) 6)
        (UInt64.ofNat ((txAccSpecs c ms sg).length - 6)))
      s sPost).mpr
      (hRw ownerS _ _ (fun m q e => hStageEq hk _ _ _ _ _ m q e rfl) hCont)

/-- Forward-only corollary for Op 11 (`Trade`). -/
theorem handleTradeDsl_ok_imp_old {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {s sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hMem : s.mem = (serializeTx c ms sg ix p).mem)
    (h : Impl.handleTradeDsl ACC_MEM_LO s = .ok () sPost) :
    handleTrade ACC_MEM_LO s = .ok () sPost :=
  (handleTradeDsl_iff_old hB hMem).mp h

end Percolator.Verify.TypedTradeDslBridge
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeDslBridge."
