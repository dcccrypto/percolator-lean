/- Account, invariant, and ledger preservation for the eight simple handlers. -/
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedCoreExactRules
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Verify.TypedVaultWire
namespace Percolator.Verify.TypedSimpleWire
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs
open Percolator.Core.Kernels.Specs (PFrame)
open Percolator.Core.Kernels.Specs.InvMkt (KeepsInv sweepResolvedDust_preserves_inv)
open Percolator.Verify.TypedVaultWire
  (DirtyOK stepFacts_core dirtyOK_market_upd dirtyOK_market dirtyOK_portfolio_upd spl_eq_of_data_eq
   not_mkt not_pfl not_retired)
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto LeanSVM.Verify.SymExec
open LeanSVM.Verify.AgaveAuto
/-! ## 1. `CpiHandlerFree` Bridge & Shared `AccountDb` Preservation Helpers -/
/-- A primitive commutes with a handler swap when its result and state do. -/
private theorem cpiFree_step {α : Type} (m : SolanaM α)
    (swap : ∀ s h, m {s with cpiHandler := h} = (match m s with
      | .ok v t => .ok v {t with cpiHandler := h}
      | .err e t => .err e {t with cpiHandler := h}) := by
      intros
      rfl) : CpiHandlerFree m := by
  intro h s t v run
  rw [swap, run]
private theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  exact (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩
private theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : CpiHandlerFree a)
    (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  split
  · exact ha
  · exact hb
private theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split
  · exact ha _
  · exact hb _
private theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α} (ht : CpiHandlerFree t)
    (he : CpiHandlerFree e) : CpiHandlerFree (if c then t else e) := by
  cases c
  · exact he
  · exact ht
private theorem writeU64_with_cpi (s : SvmState) (p v : UInt64) (h2 : VerifyCpiHandler) :
    ({ s with cpiHandler := h2 }).writeU64 p v = { s.writeU64 p v with cpiHandler := h2 } := by
  rfl
private theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) := by
  apply cpiFree_step
  intro s handler
  unfold sysGetClock
  split
  · rfl
  split
  · rfl
  · simp only [writeU64_with_cpi]
private theorem bool_rec_split {P : Prop} {α : Type} (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α) (b
    : Bool) (hb : b.Reflects P) (Q : α → Prop) (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) : Q (Bool.rec (motive := fun x
    => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb
private theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) := by
  refine cpiFree_bind (CpiHandlerFreeSpec.require (R := fun _ => False) ..).1 fun _ => ?_
  refine cpiFree_cond _ (cpiFree_step (pure _)) (cpiFree_ite _ (cpiFree_step (pure _)) ?_)
  refine cpiFree_bind (cpiFree_step (stackAlloc 8)) fun ptr => cpiFree_bind ?_ fun _ => cpiFree_step (rawLoadU64 ptr)
  apply bool_rec_split (Q := CpiHandlerFree)
  · exact fun _ => cpiFree_bind (CpiHandlerFreeSpec.require (R := fun _ => False) ..).1 fun _ =>
      cpiFree_step (rawStoreU64 _ _)
  · exact fun _ => cpiFree_step (rawStoreU64 _ _)
private theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  (CpiHandlerFreeSpec.require (R := fun _ => False) c e).1
private theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) :
    CpiHandlerFree (Input.skipAccounts cursor rem) := by
  induction cursor, rem using Input.skipAccounts.induct with
  | case1 cursor =>
    rw [Input.skipAccounts, dite_eq_left rfl]
    exact cpiFree_step (pure _)
  | case2 cursor remaining more ih =>
    rw [Input.skipAccounts, dite_eq_right more]
    exact cpiFree_bind (cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ =>
      cpiFree_ite _ (cpiFree_bind (cpiFree_step (rawLoadU64 _)) fun _ => cpiFree_step (pure _))
        (cpiFree_step (pure _))) ih
private theorem cpiFree_zeroWords (base offset nWords : UInt64) :
    CpiHandlerFree (CPI.zeroWords base offset nWords) := by
  induction offset, nWords using CPI.zeroWords.induct with
  | case1 _ _ zero =>
    rw [CPI.zeroWords, dite_eq_left zero]
    exact cpiFree_step (pure _)
  | case2 _ _ more ih =>
    rw [CPI.zeroWords, dite_eq_right more]
    exact cpiFree_bind (cpiFree_step (rawStoreU64 _ _)) fun _ => ih
private theorem cpiFree_zeroWordsLoop (nWords : UInt64) (base off : Ptr) :
    CpiHandlerFree (Percolator.Core.Kernels.zeroWordsLoop base off nWords) :=
  Percolator.Core.Kernels.Specs.zeroWordsLoop_eq base nWords.toNat off nWords rfl ▸ cpiFree_zeroWords base off nWords
private theorem cpiFree_checkAllLegsFlatLoop (pflData idx : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  induction idx using Percolator.Core.Kernels.checkAllLegsFlatLoop.induct pflData with
  | case1 _ done =>
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop, dite_eq_left done]
    exact cpiFree_step (pure _)
  | case2 _ more ih =>
    rw [Percolator.Core.Kernels.checkAllLegsFlatLoop, dite_eq_right more]
    exact cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ => cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ =>
      cpiFree_bind (cpiFree_require _ _) fun _ => ih
private theorem cpiFree_findLegLoop (pflData mid idx : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.findLegLoop pflData mid idx) := by
  induction idx using Percolator.Core.Kernels.findLegLoop.induct pflData with
  | case1 _ done =>
    rw [Percolator.Core.Kernels.findLegLoop, dite_eq_left done]
    exact cpiFree_step (pure _)
  | case2 _ more ih =>
    rw [Percolator.Core.Kernels.findLegLoop, dite_eq_right more]
    exact cpiFree_bind (cpiFree_step (rawLoadU8 _)) fun _ =>
      cpiFree_ite _ (cpiFree_bind (cpiFree_step (rawLoadU64 _)) fun _ =>
        cpiFree_ite _ (cpiFree_step (pure _)) ih) ih
open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
local elab "prove_cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond),
    (``sysGetClock, ``cpiFree_sysGetClock), (``Math.mulDiv64, ``cpiFree_mulDiv64),
    (``Input.skipAccounts, ``cpiFree_skipAccounts), (``CPI.zeroWords, ``cpiFree_zeroWords),
    (``Percolator.Core.Kernels.zeroWordsLoop, ``cpiFree_zeroWordsLoop),
    (``Percolator.Core.Kernels.findLegLoop, ``cpiFree_findLegLoop),
    (``Percolator.Core.Kernels.mulDiv64Sat, `Percolator.Verify.TypedSimpleWire.cpiFree_mulDiv64Sat),
    (``Percolator.Core.Kernels.creditSatGain, `Percolator.Verify.TypedSimpleWire.cpiFree_creditSatGain),
    (``Percolator.Core.Kernels.mulDiv64CeilSat, `Percolator.Verify.TypedSimpleWire.cpiFree_mulDiv64CeilSat),
    (``Percolator.Core.Kernels.creditMarketFromLoser, `Percolator.Verify.TypedSimpleWire.cpiFree_creditMarketFromLoser),
    (``Percolator.Core.Kernels.realizeFrontedPnl, `Percolator.Verify.TypedSimpleWire.cpiFree_realizeFrontedPnl),
    (``Percolator.Core.Kernels.realizeWinnerPnl, `Percolator.Verify.TypedSimpleWire.cpiFree_realizeWinnerPnl),
    (``Percolator.Core.Kernels.writeOffShortfall, `Percolator.Verify.TypedSimpleWire.cpiFree_writeOffShortfall),
    (``Percolator.Core.Kernels.settleFirewallLoss, `Percolator.Verify.TypedSimpleWire.cpiFree_settleFirewallLoss),
    (``Percolator.Core.Kernels.syncLegMargins, `Percolator.Verify.TypedSimpleWire.cpiFree_syncLegMargins),
    (``Percolator.Core.Kernels.settleAndRefreshLeg, `Percolator.Verify.TypedSimpleWire.cpiFree_settleAndRefreshLeg),
    (``Percolator.Core.Kernels.checkAllLegsFlatLoop, ``cpiFree_checkAllLegsFlatLoop)]
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        solve fuel (← goal.intro1P).2
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if #[``Pure.pure, ``SolanaM.pure, ``SolanaM.fail, ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64,
            ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64, ``stackAlloc].contains
            (program.getAppFn.constName?.getD .anonymous) then
          let step ← mkAppM ``cpiFree_step #[program]
          let law ← whnf (← inferType step).bindingDomain!
          let commutes ← forallTelescope law fun xs eq => do
            mkLambdaFVars xs (← mkEqRefl eq.appArg!)
          goal.assign (mkApp step commutes)
          return
        let env ← getEnv
        if let some (_, rule) := rules.find? (fun r =>
            program.getAppFn.isConstOf r.1 && env.contains r.2) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 300 goal
    return []
private theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost :
    SvmState) (h2 : VerifyCpiHandler) (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey →
    Option ChainAcct) : commitAcctsGo allMetas allSpecs { sPost with cpiHandler := h2 } idx ms ss acc =
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil => rfl
  | cons m ms ih =>
    cases ss with
    | nil => rfl
    | cons spec ss =>
      unfold commitAcctsGo
      split
      · exact ih (idx + 1) ss _
      · exact ih (idx + 1) ss _
/-- A CPI-free handler obligation only needs the default-handler serialization. -/
private theorem pres_of_cpiFree {w : TypedWorld} {o : LiveOp} (hm : ∀ i, CpiHandlerFree (o.handler i)) (h : ∀ c metas
    signers ix t, AgaveTxBounds c metas signers ix → w.Inv c → o.handler ACC_MEM_LO (serializeTx c metas signers ix
    w.progId) = .ok () t → StepFacts w (.live o) c (commitTx c metas signers t)) : HandlerPres w o := by
  intro c metas signers ix _ sPost hB hInv _ _ _ hRun _
  have same : commitTx c metas signers {sPost with cpiHandler := defaultCpiHandler} =
      commitTx c metas signers sPost := by
    unfold commitTx
    dsimp only
    congr 1
    exact commitAcctsGo_with_cpi _ _ sPost defaultCpiHandler _ _ _ _
  exact same ▸ h c metas signers ix _ hB hInv (hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun)
/-! ## 2. Generic `AccountDb` / `StepFacts` Preservation Helpers -/
section Serialization
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas m : List TxAccMeta} {signers sg : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n k : Nat} {sPost t : SvmState}
theorem acctOrEmpty_some_eq {c : AccountDb} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := AgaveAuto.acctOrEmpty_eq_of_lookup h
theorem acct_eq (b : TxSlotBundle c metas signers ix p n) {i : Fin n} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a :=
  acctOrEmpty_some_eq h
/-- The account frame needed by `stepFacts_core`: clean keys retain their owner and data, and a newly materialized
    clean key has an empty account. -/
structure AccountFrame (c c' : AccountDb) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ a', c'.accts k = some a' →
    a'.owner = Pubkey.zero ∧ a'.data.size = 0
theorem accountFrame_of_avoid {D : Pubkey → Prop} {W : UInt64 → Prop} (hB :
    AgaveTxBounds c metas signers ix) (hMem : MemStackOr (serializeTx c metas signers ix p) sPost W) (hDisj :
    SlotsAvoid c metas signers D W) : AccountFrame c (commitTx c metas signers sPost) D := by
  have frame : AgaveAuto.AccountFrame c (commitTx c metas signers sPost) D := by svm_agave_close
  exact ⟨fun k a clean old => by
    obtain ⟨a', lookup, owner, bytes, _⟩ := frame.present k a clean old
    exact ⟨a', lookup, owner, bytes⟩, frame.absent⟩
private def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance
private def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d2 → DexBucketsConserved d1)
private theorem AccountFrame.dex_preserved {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop} (h :
    AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩
private theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct} (hd : c.accts w.dexKey =
    some d) (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d') (hF : DexPresFields (dexOf d') (dexOf
    d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2 hc, hF.2.1, hF.2.2.2.1⟩
/-- `StepFacts` for a commit whose writes `W` avoid every slot outside the dirty keys `D`. -/
private theorem stepFacts_of_avoid {W : UInt64 → Prop} (D :
    Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c) (hMem : MemStackOr (serializeTx c metas
    signers ix w.progId) sPost W) (hDisj : SlotsAvoid c metas signers D W) (hVault : ¬ D w.vaultKey) (hDex : D
    w.dexKey → DexAccountPres w c (commitTx c metas signers sPost)) (hDirty : ∀ k, D k → DirtyOK w c (commitTx c metas
    signers sPost) k) : StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have clean := accountFrame_of_avoid hB hMem hDisj
  refine stepFacts_core hInv D clean.present clean.absent hDirty ?_
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex clean.dex_preserved d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount⟩ := spl_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩
private theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_some_eq hdA)).trans hDl.2.1)
private theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_some_eq hvA)).trans hVi.2.1)
private theorem stepFacts_slot {b : TxSlotBundle c metas
    signers ix w.progId n} {i : Fin n} {old : ChainAcct} {sz : UInt64} (hInv : w.Inv c) (hold : c.accts (b.key i) =
    some old) (hSz : old.data.size = sz.toNat) (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val])) (hDirty
    : DirtyOK w c (commitTx c metas signers sPost) (b.key i)) (hD : sz.toNat ≠ Dex.size.toNat := by decide) (hV :
    sz.toNat ≠ 165 := by decide) : StepFacts w (.live o) c (commitTx c metas signers sPost) :=
  stepFacts_of_avoid (· = b.key i) b.hB hInv hFrame
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hV))
    (absurd · (ne_dex hInv (acctOrEmpty_some_eq hold ▸ hSz ▸ hD))) fun _ h => h ▸ hDirty
theorem inDirtyDataSlots_sub (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (nd : b.nonDup i = true) {sz : UInt64} {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct
    i).data.size) {x : UInt64} (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x := by
  refine ⟨i, hi, nd, ?_⟩
  unfold inSpan inSpanNat at *
  omega
theorem in_slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {dirty : List Nat} {x : UInt64} (nd : b.nonDup i = true) (hi : i.val ∈ dirty) (h :
    c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) (hx : inSpan (b.dataPtr i.val) sz x) :
    b.inDirtyDataSlots dirty x :=
  inDirtyDataSlots_sub b nd hi (Nat.le_of_eq (acct_eq b h ▸ hs).symm) hx
/-- The dex slot `i` (fields kept) and a market-sized slot `j`, both rewritten in place. -/
private theorem stepFacts_dexMkt {b : TxSlotBundle c metas
    signers ix w.progId n} {i j : Fin n} {d m : ChainAcct} (hInv : w.Inv c) (ni : b.nonDup i = true) (nj : b.nonDup j
    = true) (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true) (hd : c.accts
    (b.key i) = some d) (hm : c.accts (b.key j) = some m) (hDl : IsDexAcct w.progId d) (sm : m.data.size =
    Market.size.toNat) (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan
    (b.dataPtr j.val) Market.size x))
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d)) (hMkt : ∀ m',
    (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner → m'.data.size = m.data.size →
    mktOf m' = Market.read sPost (b.dataPtr j.val) → DirtyOK w c (commitTx c metas signers sPost) (b.key j)) :
    StepFacts w (.live o) c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd hDl.2.1) (in_slot_dirty nj (by simp) hm sm)
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) := by
    have fields : DexPresFields (dexOf d') (dexOf d) := by
      change DexPresFields (Dex.readBytes d'.data) (dexOf d)
      rw [hR]
      exact hF key.symm
    exact dexAccountPres_of (key ▸ hd) (key ▸ hd') ⟨hO.trans hDl.1, hS.trans hDl.2.1, fields.1.trans hDl.2.2⟩ fields
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_some_eq hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide)))
    (fun h => h.elim dex
      (absurd · (ne_dex hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR')
private theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs :
    a.data.size = sz.toNat) (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots
    [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs
theorem pureOwnedCM (a : AccountView) (p n : UInt64) : PureM (checkOwned a p n) :=
  PeelFrameAuto.pureM_checkOwned a p n
/-- `requireWritable`, `checkOwned` and `checkUninitErr` on a slot: a present, owned, zero-magic account. -/
theorem fresh_slot (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size
    : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState} (h : (AccountView.requireWritable (b.slotPtr
    i.val) >>= fun _ => checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr (b.slotPtr i.val)
    err >>= fun _ => AccountView.lamports (b.slotPtr i.val) >>= fun lam => SolanaM.require (lam != 0) Err.accountNotRentExempt) b.sPre = .ok () t) : t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧ ∃ a, c.accts (b.key i) = some a ∧
    a.owner = p ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧ SpanValid (b.dataPtr i.val) size :=
  freshChecked (hCpi := defaultCpiHandler) b nd min4 h
/-! ## 3. Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/
theorem startWindDown_pres (w : TypedWorld) : HandlerPres w .startWindDown :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, -, -, ⟨a, ha, hO, hS, hR⟩, -⟩ := (startWindDown_effect hB hRun).1
    exact stepFacts_slot hInv b.mkt_some b.mkt_size
      (slot_dirty (b.allNonDup 0) b.mkt_some b.mkt_size ((startWindDown_effect hB hRun).2 b))
      (dirtyOK_market_upd hInv b.mkt_some ha (hO.trans b.mkt_owner.symm) (hS.trans b.mkt_size.symm)
        b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN})) (fun _ =>
          ⟨rfl, rfl, rfl, fun h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hs =>
            absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩⟩) hR)
theorem initPortfolio_pres (w : TypedWorld) : HandlerPres w .initPortfolio :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, _⟩ := (initPortfolio_effect hB hRun).1
    obtain ⟨old, hold, hOldSz, hMag0, hMem⟩ := (initPortfolio_effect hB hRun).2 b
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 1) hold hOldSz hMem)
      (DirtyOK.of_lookups hold haPost (absurd · (not_mkt hSz)) (fun _ _ => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag0)))
    unfold PflMmExact TypedChainComposition.legSum pflOf legOf
    rw [hHdr]
    refine (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [hLegs j (List.mem_range.mp hj)]
    rfl
theorem setPortfolioMatcher_pres (w : TypedWorld) : HandlerPres w .setPortfolioMatcher :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ metas _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
      (setPortfolioMatcher_effect hB hRun).1
    obtain ⟨old', hold', hOwn, hOldSz, hMag, hMem⟩ := (setPortfolioMatcher_effect hB hRun).2 b
    cases hold.symm.trans hold'
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 0) hold hOldSz hMem) ?_
    have size := hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
    apply dirtyOK_portfolio_upd hInv hold haPost (hSz.trans size.symm) hOwn size hMag
      (au := fun f => {f with matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero})
      (fun _ => ⟨rfl, rfl⟩) hHdrPost
    intro j hj
    have bound : j < portfolioLayout.count.toNat := hj
    rw [← portfolioLayout.slotListBytes_getElem aPost.data bound,
      ← portfolioLayout.slotListBytes_getElem old.data bound]
    simp only [hSlotsPost]
/-! ## 4. Op 4 (`updateOracle`) -/
/-- What `dirtyOK_market` needs of a rewritten market record `m'` with predecessor `m`. -/
private def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')
private theorem keep_of_oracle_rules {pre post : Market} {s : SvmState} {ix : LeanSVM.ByteSlice}
    (rules : TypedCoreExactRules.OracleRules s ix pre post) : MktKeep post pre := by
  have framed := congrArg (fun m => { m with premiumEwma := pre.premiumEwma }) rules.2.2.2.2.2.2.2.2.2.2
  exact (congrArg (MktKeep post) framed).mp ⟨rfl, rfl, rfl, id⟩
theorem oracleRules (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p)
    (hv : SpanValid b.mktData Market.size) (run : handleUpdateOracle ACC_MEM_LO b.tx.sPre = .ok () t) :
    TypedCoreExactRules.OracleRules b.tx.sPre ⟨afterAccsPtr ACC_MEM_LO b.tx.specs + 8, UInt64.ofNat ix.size⟩
      (Market.read b.tx.sPre b.mktData) (Market.read t b.mktData) := by
  obtain ⟨_, _, _, _, parsed, rules⟩ := TypedCoreExactRules.handleUpdateOracle_funding_and_snap
    ACC_MEM_LO (serializeTx c metas signers ix p) t
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) (show STACK_MEM_HI - 40 ≠ 0 by decide) run
  obtain ⟨_, _, rfl, _, rfl, _⟩ := Lifecycle.UpdateOracleAccs.unpack_sound b.tx.hB parsed
  exact rules hv b.tx.ixSpanValid
theorem updateOracle_pres (w : TypedWorld) : HandlerPres w .updateOracle :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun c metas signers ix t hB hInv hRun => by
    have eff := oracle_effect hB hRun
    obtain ⟨b, old, hOld, -⟩ := eff.1
    obtain ⟨hOwn, size, hMag, hWrt, hv, writes⟩ := eff.2 b old hOld
    have keep := keep_of_oracle_rules (oracleRules b hv hRun)
    have hFrame := slot_dirty (b.allNonDup 0) hOld size writes
    let post := commitTx c metas signers t
    let wire : TxCommitAuto.ChainWireEnv c w.progId handleUpdateOracle metas signers ix 2 post :=
      ⟨b.tx, t, hRun, rfl⟩
    have nd := b.allNonDup 0
    have read := TxCommitAuto.commit_mem_to_acct wire ⟨hFrame⟩ (j := 0) nd (Or.inl hWrt)
    obtain rfl : b.tx.acct 0 = old := acct_eq b.tx hOld
    have fit := Nat.le_of_eq size.symm
    have hRead := read.struct (svm_codec Market) fit
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_slot hInv hOld size hFrame
      (dirtyOK_market hOld (TxCommitAuto.commit_lookup wire nd hWrt) read.owner_eq read.data_size_eq
        ⟨hOwn, size, hMag⟩ ?_ (hMk _ _ hOld ⟨hOwn, size, hMag⟩))
    exact (congr (congrArg MktKeep hRead) (Market.readBytes_eq_read_pre b.tx nd fit)).mpr keep
/-! ## 5. Op 19 `closeAccount_pres` -/
theorem lamports_disj_inSlotHeaderOrData (b : TxSlotBundle c metas signers ix p k) {i
    : Fin k} (ndi : b.nonDup i = true) (j : Nat) (hj : j < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by
    rw [txAccSpecs_length]
    exact hj)).isDup = false) : ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO
    (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ inSpan (b.slotPtr i.val +
    ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  rw [u64_add_toNat_noWrap (by omega)] at hLam
  by_cases hEq : i.val = j
  · subst hEq
    unfold inSlotHeaderOrData inSpanNat AccountView.dataPtr at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  · have hFullJ := inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix p b.hB hj hndj).2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj with h | h
    · omega
    · omega
theorem lamports_avoid (b : TxSlotBundle c metas signers ix p n)
    {i : Fin n} (canonical : b.nonDup i = true) {D : Pubkey → Prop} :
    SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) :=
  fun j hj nd _ => lamports_disj_inSlotHeaderOrData b canonical j hj nd
private theorem closeAndCommit (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (hInv : w.Inv c) (hWrt : metaIsWritable metas b.accKey = true)
    (wj : metaIsWritable metas (b.tx.key b.destCanon) = true) (ne : b.accKey ≠ b.destKey)
    (hOwnPre : (b.tx.acct 0).owner = w.progId) (closeSize : UInt64)
    (hSzVal : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = closeSize)
    (size : closeSize = PflOff.size ∨ closeSize = Market.size)
    (hRun : closeProgram b.tx 0 b.destCanon closeSize b.tx.sPre = .ok () t) :
    StepFacts w (.live .closeAccount) c (commitTx c metas signers t) := by
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [hSzVal] at info
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := info.symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    TypedVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj distinct hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := FrameAuto.slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  have hCase := size.imp (fun pf => hs.trans (congrArg UInt64.toNat pf)) (fun pf => hs.trans (congrArg UInt64.toNat pf))
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  exact stepFacts_of_avoid (· = b.accKey) b.tx.hB hInv (hFr0.trans_union hLam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
      ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))
    (ne_vault hInv (hCase.elim (· ▸ by decide) (· ▸ by decide)))
    (absurd · (ne_dex hInv (hCase.elim (· ▸ by decide) (· ▸ by decide))))
    fun _ h => h ▸
      DirtyOK.of_lookups hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
        (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ _ => Or.inr hRet) fun _ => hRet
theorem closeAccount_pres (w : TypedWorld) : HandlerPres w .closeAccount :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ bounds hInv run => by
    obtain ⟨b, _, ne, _, wi, wj, own, sz, kind, len, _, tail⟩ := closeAccount_effect bounds run
    exact closeAndCommit b hInv wi wj ne own sz len kind tail
/-! ## 6. Op 16 `resolveMarket_pres` -/
private theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m) (hL : m'.adlLong =
    m.adlLong) (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps) (hI : m'.insFronted = 0) (hN :
    m'.resolvedNum = min a d) (hD : m'.resolvedDen = d) : MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD, UInt64ArithAuto.toNat_min]
  exact Nat.min_le_right _ _
private theorem resolve_sweep (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix w.progId)
    (pf : PFrame b.dexData b.mktData STACK_MEM_HI) (inv : w.Inv c) {d m : ChainAcct} {s4 : SvmState}
    (hd : c.accts b.dexKey = some d) (hm : c.accts b.mktKey = some m) (hMkt : IsMktAcct w.progId m)
    (linked : (mktOf m).dex = b.dexKey) (hFr : MemStackOr b.tx.sPre s4 (inSpan b.mktData Market.size))
    (dexPre : Dex.read s4 b.dexData = dexOf d) {num den : UInt64}
    (rf4 : Market.read s4 b.mktData = { mktOf m with
      resolvedNum := min num den
      resolvedDen := den, status := STATUS_RESOLVED, insFronted := 0 })
    (run : Core.Kernels.sweepResolvedDust b.dexData b.mktData s4 = .ok () t) :
    MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      (b.dexKey = w.dexKey → DexPresFields (Dex.read t b.dexData) (dexOf d)) ∧
      (Market.read t b.mktData).dex = (mktOf m).dex ∧
      ((mktOf m).dex = w.dexKey → MktKeep (Market.read t b.mktData) (mktOf m)) := by
  have ident := (TypedTradeWire1.sweepResolvedDust_id pf run).1
  have marketMagic : (Market.read t b.mktData).magic = (mktOf m).magic := by
    rw [ident.2.1, rf4]
  have marketDex : (Market.read t b.mktData).dex = (mktOf m).dex := by
    rw [ident.2.2.1, rf4]
  have touched : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((TypedTradeWire1.sweepResolvedDust_frame pf run).weaken fun _ h =>
      h.imp (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide)))
  have preserve (key : b.dexKey = w.dexKey) :
      KeepsInv (dexOf d) (Market.read s4 b.mktData) (Dex.read t b.dexData) (Market.read t b.mktData) := by
    obtain ⟨dA, -, hD, -, -, conserved, -, -, -, -, -, -, hMarket, -⟩ := id inv
    have hC : DexBucketsConserved (dexOf d) :=
      Option.some.inj (hD.symm.trans (key ▸ hd)) ▸ conserved
    have next : MktGlobalInv (Market.read s4 b.mktData) := by
      rw [rf4]
      exact mktGlobalInv_resolved (hMarket _ _ hm hMkt (linked.trans key)) rfl rfl rfl rfl rfl rfl
    obtain ⟨_, _, readback, facts⟩ := sweepResolvedDust_preserves_inv (pf.leg (i := 0) (by decide))
      s4 t dexPre rfl rfl rfl next hC run
    simpa only [readback.rd, readback.rm] using facts
  refine ⟨touched, ?_, marketDex, ?_⟩
  · intro key
    obtain ⟨-, -, mint, vault, balance, conserved⟩ := preserve key
    exact ⟨ident.1.trans (congrArg Dex.magic dexPre), mint, vault, balance, fun _ => conserved⟩
  · intro key
    obtain ⟨global, frozen, -⟩ := preserve (linked.symm.trans key)
    rw [rf4] at frozen
    exact ⟨marketDex, frozen, marketMagic, fun _ => global⟩
theorem resolveMarket_pres (w : TypedWorld) : HandlerPres w .resolveMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, d, m, mid, hd, hm, hDl, hMkt, linked, pf, hFr, dexPre, rf4, run⟩ :=
      (resolveMarket_effect hB hRun).2
    obtain ⟨hMem, hDexF, link, keep⟩ := resolve_sweep b pf hInv hd hm hMkt linked hFr dexPre rf4 run
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    refine stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl
      hMkt.2.1 hMem hDexF fun _ hm' hO hS hR => ?_
    by_cases tracked : (mktOf m).dex = w.dexKey
    · exact dirtyOK_market hm hm' hO hS hMkt (hR ▸ keep tracked) (hMk _ _ hm hMkt)
    · exact DirtyOK.of_lookups hm hm' (fun _ key => (tracked ((congrArg Market.dex hR).trans link ▸ key)).elim)
        (fun pfl _ => absurd pfl (not_pfl (hS.trans hMkt.2.1))) (fun _ key => (tracked key).elim)
        (absurd · (not_retired hMkt.2.2))
/-! ## 7. Op 2 `createMarket_pres` -/
private theorem marketBirthInv {s : SvmState} {ix : LeanSVM.ByteSlice} {m : Market}
    (birth : TypedCoreExactRules.BirthRules s ix m) : MktGlobalInv m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, front, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, status, long, short, -, -, -, -, -, -, -, -, ins, -⟩ := birth
  exact ⟨UInt64.le_of_eq long, UInt64.le_of_eq short, front, Or.inr ins, fun _ => ins,
    fun resolved => absurd (status.symm.trans resolved) (by decide)⟩
theorem createMarket_pres (w : TypedWorld) : HandlerPres w .createMarket :=
  pres_of_cpiFree (fun _ => by prove_cpi_free) fun _ _ _ _ _ bounds inv run => by
    obtain ⟨b, d, m, hd, hm, isDex, size, magic, wd, wm, frame, dex, _, vm, _⟩ := createMarket_effect bounds run
    obtain ⟨_, _, _, _, _, _, parse, rules⟩ := TypedCoreExactRules.handleCreateMarket_birth_rules _ _ _
      (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) run
    obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds parse
    exact stepFacts_dexMkt inv (b.allNonDup 0) (b.allNonDup 1) wd wm hd hm isDex size frame
      (fun _ => dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩)
      fun _ hm' _ hS hR => DirtyOK.of_lookups hm hm' (fun _ _ => hR ▸ marketBirthInv (rules vm))
        (absurd · (not_pfl (hS.trans size))) (fun h => absurd (h.2.2.symm.trans magic) (by decide))
        (absurd · (not_retired magic))
/-! ## 8. Op 0 `initDex_pres` (system transfer / allocate / assign and token `InitializeAccount3` CPIs) -/
theorem pureM_unpack_initDex (i : Ptr) : PureM (Lifecycle.InitDexAccs.unpack i) := by
  exact PureM.bind (PureM.parseStrict6 i _) fun _ => PureM.pure _
theorem pureUninitCM (a : AccountView) (e : UInt64) : PureM (checkUninitErr a e) :=
  PeelFrameAuto.pureM_checkUninitErr a e
theorem core_checkTokenProg_ok {tokProg : AccountView} {s s' : SvmState}
    (h : Percolator.Core.Kernels.checkTokenProg tokProg s = .ok () s') :
    (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) ∧ s' = s :=
  (TypedVaultSpecs.kernel_checkToken_iff tokProg s s').mp h
theorem withinSlot_full {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {base
    size x : Ptr} (h : WithinSlot b i base size) (hx : inSpan base size x) : inSlotFull (b.slotPtr i.val) (b.acct
    i).data.size x := by
  unfold WithinSlot slotSize inSpan inSlotFull inSpanNat at *
  omega
/-- Convert a slot-subspan certificate to membership in the complete serialized slot. -/
theorem slot_contains_span {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {base size x : Ptr}
    (inside : WithinSlot b i base size) (hit : inSpan base size x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := withinSlot_full inside hit
theorem cpiFree_unpack_initDex (i : Ptr) : CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  prove_cpi_free
theorem cpiFree_requireWritable (a : AccountView) : CpiHandlerFree (AccountView.requireWritable a) := by
  prove_cpi_free
theorem cpiFree_checkFresh (a : AccountView) (p n : UInt64) : CpiHandlerFree (AccountView.requireWritable a
    >>= fun _ => checkOwned a p n >>= fun _ => checkUninitErr a >>= fun _ => AccountView.lamports a >>= fun lam => SolanaM.require (lam != 0) Err.accountNotRentExempt) := by
  prove_cpi_free
private theorem fresh_vault_dirty {w : TypedWorld} {c post : AccountDb} {key : Pubkey} {token : ChainAcct}
    (oldEmpty : ∀ a, c.accts key = some a → a.data.size = 0)
    (lookup : post.accts key = some token) (size : token.data.size ≤ 165) : DirtyOK w c post key where
  mkt _ h hm _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hm.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  pfl _ h hp _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hp.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  fmkt a h hm _ := absurd hm (not_mkt (sz := 0) (oldEmpty a h))
  fret a h hr := absurd (oldEmpty a h ▸ hr.2.1) (by decide)
theorem core_checkSysProg_ok {sysProg : AccountView} {s s' : SvmState} (h :
    Percolator.Core.Kernels.checkSysProg sysProg s = .ok () s') : accKey s sysProg = systemProgId ∧ s' = s :=
  (checkSystemProgWithErr_ok_iff sysProg PErr.invalidSysProg s s').mp h
private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h
local notation "vaultW " b:max => fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  TxSlotBundle.inDirtySlots b [3] x
private theorem initDex_finish (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId) (hInv : w.Inv c)
    {old : ChainAcct} (hd : c.accts b.dexKey = some old) (sd : old.data.size = Dex.size.toNat)
    (oldMagic : byteArrayReadU32 old.data 0 = 0) (hWrtD : metaIsWritable metas b.dexKey = true)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (vaultSize : (b.tx.acct 3).data.size = 0)
    {s4 : SvmState} (len : s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165)
    (W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx)) (header : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88)
    (tail : MemStackOr s4 sPost (inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size)) :
    StepFacts w (.live .initDex) c (commitTx c metas signers sPost) := by
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩
    (header.trans tailHead)).1
  have full := (slot_dirty (nd 0) hd sd tail).weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have tailVault := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1
  have same := tailVault.readU64 (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2
    (vaultSize ▸ by decide)
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 := same.symm ▸ len
  have hFrame := (W4.trans tail).weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let v : Fin 6 := 3
  have hdPostSz := read.data_size_eq.trans (congrArg (·.data.size) (acct_eq b.tx hd))
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some (readChainAcctFromSlot sPost
      b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable) :=
    commitTx_writable_at_slot c metas signers sPost hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
      (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact UInt64.le_iff_toNat_le.mp hDLPostV
  have hv0 {a} (h : c.accts b.vaultPdaKey = some a) : a.data.size = (0 : UInt64).toNat :=
    acct_eq b.tx (i := v) h ▸ vaultSize
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨_, -, hdA, hDl, -⟩ := id hInv
    exact fun e => absurd (((Option.some.inj ((e ▸ hdA).symm.trans hd)) ▸ hDl.2.2).symm.trans oldMagic) (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidDex : SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => in_slot_dirty (nd 0) (List.mem_singleton_self 0) hd sd hx
  have avoidVaultDirty : SlotsAvoid c metas signers dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx) fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have dex : DirtyOK w c (commitTx c metas signers sPost) b.dexKey :=
    DirtyOK.sized hd read.lookup (sd ▸ by decide) (hdPostSz.trans sd ▸ by decide) (hdPostSz.trans sd ▸ by decide)
      (absurd · (not_retired oldMagic))
  have vault : DirtyOK w c (commitTx c metas signers sPost) b.vaultPdaKey :=
    fresh_vault_dirty (fun _ h => hv0 h) hvPost hvPostSz
  have hvD := ne_vault hInv (show (b.tx.acct 0).data.size ≠ 165 from (acct_eq b.tx hd ▸ sd) ▸ by decide)
  have hvV := ne_vault hInv (show (b.tx.acct v).data.size ≠ 165 from vaultSize ▸ by decide)
  have hdV := ne_dex hInv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from vaultSize ▸ by decide)
  refine stepFacts_of_avoid (o := .initDex) dirty b.tx.hB hInv hFrame
    (AgaveAuto.SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (avoidDex.union avoidVaultDirty))
    (fun h => h.elim hvD hvV) (fun h => h.elim (absurd · hDNeDex) (absurd · hdV)) ?_
  exact fun _ h => h.elim (· ▸ dex) (· ▸ vault)
theorem initDex_pres (w : TypedWorld) : HandlerPres w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol h22 _ hRun _
  obtain ⟨b, _, _, _, old, s4, hd, sd, magic, wd, wv, vsz, len, frame, header, tail⟩ :=
    initDex_effect hB hPol (Or.inr ⟨w.hProgNe2022, h22⟩) (pre_ok (cpiFree_unpack_initDex _)) hRun
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  exact initDex_finish b hInv hd sd magic wd wv vsz len
    (frame.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, withinSlot_full inside hit⟩) header tail
theorem cpiFree_mulDiv64Sat (a b c : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.mulDiv64Sat a b c) := by
  prove_cpi_free
private theorem cpiFree_gain_tail (m total pnl gain : UInt64) :
    CpiHandlerFree (do
      Market.set_totalPosPnl m (total + gain)
      pure (pnl + gain)) := by
  prove_cpi_free

theorem cpiFree_creditSatGain (a b c : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.creditSatGain a b c) := by
  unfold Percolator.Core.Kernels.creditSatGain
  exact cpiFree_bind (cpiFree_step (rawLoadU64 _)) fun total =>
    cpiFree_gain_tail a total b (Percolator.Core.Kernels.satAddGain c b total)
theorem cpiFree_mulDiv64CeilSat (a b c : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.mulDiv64CeilSat a b c) := by
  prove_cpi_free
theorem cpiFree_creditMarketFromLoser (d m cap : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.creditMarketFromLoser d m cap) := by
  prove_cpi_free
theorem cpiFree_realizeFrontedPnl (d m p pnl pool total avail : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.realizeFrontedPnl d m p pnl pool total avail) := by
  prove_cpi_free
theorem cpiFree_realizeWinnerPnl (d m p pnl : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.realizeWinnerPnl d m p pnl) := by
  prove_cpi_free
theorem cpiFree_writeOffShortfall (d m sf : UInt64) (bankrupt : Bool) :
    CpiHandlerFree (Percolator.Core.Kernels.writeOffShortfall d m sf bankrupt) := by
  prove_cpi_free
theorem cpiFree_settleFirewallLoss (d m p lp pnl loss : UInt64) (bankrupt : Bool) :
    CpiHandlerFree (Percolator.Core.Kernels.settleFirewallLoss d m p lp pnl loss bankrupt) := by
  prove_cpi_free
theorem cpiFree_syncLegMargins (m p idx slot : UInt64) :
    CpiHandlerFree (Percolator.Core.Kernels.syncLegMargins m p idx slot) := by
  prove_cpi_free
theorem cpiFree_settleAndRefreshLeg (d m p idx slot : UInt64) (bankrupt : Bool) :
    CpiHandlerFree (Percolator.Core.Kernels.settleAndRefreshLeg d m p idx slot bankrupt) := by
  prove_cpi_free

/-- Permissionless portfolio credits never invoke CPI. -/
theorem cpiFree_credit {o : LiveOp} (scope : o = .refreshLeg ∨ o = .claimResolved) :
    CpiHandlerFree (o.handler ACC_MEM_LO) := by
  rcases scope with rfl | rfl
  all_goals prove_cpi_free

/-- CPI-free successful runs have the same committed accounts under the default handler. -/
theorem cpiFree_default_run {m : SolanaM Unit} {c metas sg ix p hCpi post}
    (free : CpiHandlerFree m)
    (run : m (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    ∃ t, m (serializeTx c metas sg ix p) = .ok () t ∧
      commitTx c metas sg t = commitTx c metas sg post := by
  refine ⟨{post with cpiHandler := defaultCpiHandler}, free defaultCpiHandler _ _ () run, ?_⟩
  unfold commitTx
  dsimp only
  congr 1
  exact commitAcctsGo_with_cpi _ _ post defaultCpiHandler _ _ _ _

/-- Successful CPI-free simple operations can be checked using the default serialization. -/
theorem simple_default_run {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (scope : o ∈ [.createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher])
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) = .ok () post) :
    ∃ t, o.handler ACC_MEM_LO (serializeTx c metas sg ix p) = .ok () t ∧
      commitTx c metas sg t = commitTx c metas sg post := by
  have free : CpiHandlerFree (o.handler ACC_MEM_LO) := by
    cases o
    all_goals simp_all
    all_goals prove_cpi_free
  refine ⟨{post with cpiHandler := defaultCpiHandler}, free defaultCpiHandler _ _ () run, ?_⟩
  unfold commitTx
  dsimp only
  congr 1
  exact commitAcctsGo_with_cpi _ _ post defaultCpiHandler _ _ _ _

/-- The pure initialization unpacker also commutes with CPI-handler replacement. -/
theorem initDex_unpack_default {c metas sg ix p hCpi v}
    (run : Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas sg ix p hCpi) =
      .ok v (serializeTxWithCpi c metas sg ix p hCpi)) :
    Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas sg ix p) =
      .ok v (serializeTx c metas sg ix p) := pre_ok (cpiFree_unpack_initDex _) run

/-! ## 8b. Private compatibility shims for `TypedGenesisReachable` (`wire%`) -/
theorem disj_of_inDirtyDataSlots (b : TxSlotBundle c metas signers ix p k) (DirtyKeys
    : Pubkey → Prop) {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) : SlotsAvoid c metas
    signers DirtyKeys (b.inDirtyDataSlots dirty) :=
  SlotsAvoid.of_dirtyDataSlots (b := b) hKey
theorem disj_of_inDirtySlots (b : TxSlotBundle c metas signers ix p k) (DirtyKeys :
    Pubkey → Prop) {dirty : List Nat} (hKey : ∀ i : Fin k, i.val ∈ dirty → DirtyKeys (b.key i)) : SlotsAvoid c metas
    signers DirtyKeys (b.inDirtySlots dirty) :=
  SlotsAvoid.of_dirtySlots (b := b) hKey
theorem readPubkey_eq_of_disj_W {s1 s2 : SvmState} {pk : Ptr} {W : UInt64 → Prop} (hv : SpanValid pk 32) (hMem
    : MemStackOr s1 s2 W) (hD : ∀ x, inSpan pk 32 x → ¬ W x) : readPubkey s2 pk = readPubkey s1 pk :=
  hMem.readPubkey_disjoint hv hD
/-! ## 9. Master `SimpleOpsPres` Wire & Kernel-Purity Axiom Verification -/
end Serialization
/-- All 8 `Percolator.Core.SimpleOps` handlers preserve `TypedWorld.Inv`, `TypedWorld.Frozen`, and the ledger
    inequality `S + V' ≤ S' + V` (with zero SPL outflow) unconditionally over compiled `Percolator.Core.dispatch`
    (`CpiPolicyAgave` + `AgaveTxBounds`). -/
theorem simpleOpsPres (w : TypedWorld) : SimpleOpsPres w where
  initDex := initDex_pres w
  createMarket := createMarket_pres w
  updateOracle := updateOracle_pres w
  initPortfolio := initPortfolio_pres w
  startWindDown := startWindDown_pres w
  resolveMarket := resolveMarket_pres w
  closeAccount := closeAccount_pres w
  setPortfolioMatcher := setPortfolioMatcher_pres w
#print axioms simpleOpsPres
end Percolator.Verify.TypedSimpleWire
