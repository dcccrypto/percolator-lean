/-
  Percolator.Verify.PromiseCoreWaveHandlersSimple — simple Core handlers:
  opcodes 0 (`InitDex`), 2 (`CreateMarket`), 4 (`UpdateOracle`), 5 (`InitPortfolio`), 14 (`StartWindDown`),
  16 (`ResolveMarket`), 19 (`CloseAccount`), and 22 (`SetPortfolioMatcher`).
  Proves `pres_of_cpiFree`, `stepFacts_of_avoid`, `stepFacts_slot`, `stepFacts_dexMkt`, `ResolveRel`,
  all 8 `*_both` handlers, `SimpleAuth`, and `simple_auth_spec`.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.AbstractGovernanceSpecsCore

namespace Percolator.Verify.PromiseCoreWaveHandlersSimple
open LeanSVM LeanSVM.Verify
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractGovernanceSpecs
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open Percolator.Core.Kernels.Specs (BufRel DexBucketsEq DexBucketsRel InsRel)
open Percolator.Verify.PromiseCoreWaveHandlersTrade (sweep_keeps)

/-! ## 1. CPI-free lift and ops 14, 5, 22 -/
theorem cpiFree_flat (pflData idx : UInt64) : CpiHandlerFree (Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  induction idx using Core.Kernels.checkAllLegsFlatLoop.induct pflData with
  | case1 _ done =>
    rw [Core.Kernels.checkAllLegsFlatLoop, dite_eq_left done]
    cpi_free
  | case2 _ more ih =>
    rw [Core.Kernels.checkAllLegsFlatLoop, dite_eq_right more]
    exact cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (by cpi_free) fun _ => ih
theorem cpiFree_log64 (a b c d e : UInt64) : CpiHandlerFree (log64 a b c d e) := by
  intro h2 s s' v h
  unfold log64 at h ⊢
  cases h
  rfl
theorem cpiFree_query_ite {ι α : Type} {l : Nat} (c : Bool) (qT qF : Query ι l α) (p : Query.Cursor ι)
    (hT : CpiHandlerFree (qT.run p)) (hF : CpiHandlerFree (qF.run p)) :
    CpiHandlerFree ((if c then qT else qF).run p) := by
  cases c
  · exact hF
  · exact hT
/-- `cpi_free`, descending by hand to the zeroing and leg-scan loops it has no rule for. -/
macro "cpi_free_loops" : tactic => `(tactic| repeat' first
  | exact (LinkedCpiAuto.SwapCpiFree.zeroWords _ _ _).to_cpiHandlerFree
  | exact cpiFree_flat _ _
  | exact cpiFree_log64 _ _ _ _ _
  | cpi_free
  | apply cpiFree_query_ite
  | apply cpiFree_bind | apply cpiFree_ite | apply cpiFree_dite | apply cpiFree_cond
  | (intro x
     cases x))
theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (h2 : VerifyCpiHandler) (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) :
    commitAcctsGo allMetas allSpecs { sPost with cpiHandler := h2 } idx ms ss acc =
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil => rfl
  | cons _ ms ih =>
    cases ss with
    | nil => rfl
    | cons _ ss =>
      unfold commitAcctsGo
      split
      all_goals exact ih ..
/-- A CPI-free handler obligation only needs the default-handler serialization. -/
theorem pres_of_cpiFree {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp}
    (hm : ∀ i, CpiHandlerFree (o.handler i)) (h : ∀ c metas signers ix t, CoreTxCtx w c metas signers ix →
      o.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t →
      StepBoth (DexBucketsRel (opDexOk ix o)) R w (opKept ix o) o c (commitTx c metas signers t)) :
    HandlerBoth R w o := by
  intro c metas signers ix _ sPost hB hInv _ _ _ hRun scope
  have same : commitTx c metas signers {sPost with cpiHandler := defaultCpiHandler} =
      commitTx c metas signers sPost := by
    simp only [commitTx, commitAcctsGo_with_cpi]
  exact same ▸ h c metas signers ix _ ⟨hB, hInv, scope.funds.existing⟩
    (hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun)
section Serialization
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey} {n : Nat} {sPost : SvmState}
  {φ : Type} {F : Market → φ}
def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA → (dexOf dA).vaultPda = w.vaultKey →
    DexBucketsConserved (dexOf dA) → ∃ dA', post.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧ (dexOf dA').vaultBalance = (dexOf dA).vaultBalance
def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧ d1.vaultPda = d2.vaultPda ∧
  d1.vaultBalance = d2.vaultBalance ∧ (DexBucketsConserved d2 → DexBucketsConserved d1)
theorem dexAccountPres_of_frame {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop}
    (h : AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData, -⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩
theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct} (hd : c.accts w.dexKey = some d)
    (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d')
    (hF : DexPresFields (dexOf d') (dexOf d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2 hc, hF.2.1, hF.2.2.2.1⟩
/-- Lift the account frame and the effects at the dirty keys to the tracked invariants. -/
theorem stepFacts_of_avoid (D : Pubkey → Prop) (hInv : w.Inv c)
    (clean : CreditFrame c (commitTx c metas signers sPost) D)
    (clear : o ≠ .initDex → ∀ k, D k → ∀ a, (commitTx c metas signers sPost).accts k = some a → ¬ NativeAccount a)
    (hVault : ¬ D w.vaultKey)
    {Q : Dex → Dex → Prop} (hQ : ∀ d, Q d d)
    (hDex : D w.dexKey → DexAccountPres w c (commitTx c metas signers sPost) ∧
      DexsRel Q w.progId w.dexKey c (commitTx c metas signers sPost))
    (hDirty : ∀ k, D k → DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) k)
    {R : Market → Market → Prop} (hR : ∀ M, R M M)
    (hRel : ∀ k, D k → ∀ a a', c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a → IsMktAcct w.progId a' → R (mktOf a) (mktOf a'))
    (hBuf : ∀ k, D k → ∀ a a', c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a → IsMktAcct w.progId a' → BufRel (mktOf a) (mktOf a')) :
    StepBoth Q R w F o c (commitTx c metas signers sPost) := by
  have keep : ∀ k a, ¬ D k → c.accts k = some a → ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data :=
    fun k a nk old => (clean.present k a nk old).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨stepFacts_core hInv D keep clean.absent hDirty ?_, .of_dirty hR D keep hRel,
    .of_dirty (fun _ => .refl) D keep hBuf, fun d1 d2 hd1 hd2 h1 h2 => ?_,
    fun direct => clean.accounting (clear direct.2.1)⟩
  · intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hClose hBacked
    obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
      Classical.byCases (fun h => (hDex h).1) (dexAccountPres_of_frame clean.toAccountFrame) d hd hDl hPda hConserved
    obtain ⟨v', hv', hOwner', hData, -⟩ := clean.present _ _ hVault hv
    obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount, hClose'⟩ := spl_eq_of_data_eq hOwner' hData
    exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
      hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate, hClose'.trans hClose,
      by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
      fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩
  · by_cases hk : D w.dexKey
    · exact (hDex hk).2 d1 d2 hd1 hd2 h1 h2
    · obtain ⟨d', hd', -, bytes⟩ := keep _ _ hk hd1
      cases Option.some.inj (hd'.symm.trans hd2)
      simpa only [dexOf, bytes] using hQ _
theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hdA)).trans hDl.2.1)
theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hvA)).trans hVi.2.1)
theorem stepFacts_slot {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n} {old : ChainAcct}
    {sz : UInt64} (ctx : CoreTxCtx w c metas signers ix) (hold : c.accts (b.key i) = some old)
    (hSz : old.data.size = sz.toNat) {result : ChainAcct}
    (new : (commitTx c metas signers sPost).accts (b.key i) = some result) (size : result.data.size = sz.toNat)
    (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val]))
    (hDirty : DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key i))
    {Q : Dex → Dex → Prop} (hQ : ∀ D, Q D D) {R : Market → Market → Prop} (hR : ∀ M, R M M)
    (hRel : ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' → IsMktAcct w.progId old →
      R (mktOf old) (mktOf a'))
    (hBuf : ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' → IsMktAcct w.progId old →
      BufRel (mktOf old) (mktOf a'))
    (hD : sz.toNat ≠ Dex.size.toNat := by decide)
    (hV : sz.toNat ≠ 165 := by decide) : StepBoth Q R w F o c (commitTx c metas signers sPost) := by
  have ofAt {S : Market → Market → Prop}
      (f : ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' → IsMktAcct w.progId old →
        S (mktOf old) (mktOf a'))
      (k : Pubkey) (hk : k = b.key i) (a a' : ChainAcct) (ha : c.accts k = some a)
      (ha' : (commitTx c metas signers sPost).accts k = some a') (isA : IsMktAcct w.progId a) :
      S (mktOf a) (mktOf a') := by
    subst hk
    cases Option.some.inj (hold.symm.trans ha)
    exact f a' ha' isA
  exact stepFacts_of_avoid (· = b.key i) ctx.inv
    (ctx.funded.dataCreditFrame (b := b) hFrame fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (fun _ k eq => eq ▸ NativeAccount.exclude new (size ▸ hV))
    (ne_vault ctx.inv (acctOrEmpty_eq_of_lookup hold ▸ hSz ▸ hV)) hQ
    (absurd · (ne_dex ctx.inv (acctOrEmpty_eq_of_lookup hold ▸ hSz ▸ hD))) (fun _ h => h ▸ hDirty) hR
    (fun k hk a a' ha ha' isA _ => ofAt hRel k hk a a' ha ha' isA)
    fun k hk a a' ha ha' isA _ => ofAt hBuf k hk a a' ha ha' isA
/-- The dex slot `i` (fields kept) and a market-sized slot `j`, both rewritten in place. -/
theorem stepFacts_dexMkt {b : TxSlotBundle c metas signers ix w.progId n} {i j : Fin n} {d m : ChainAcct}
    (ctx : CoreTxCtx w c metas signers ix) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (hDl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (hFrame : MemStackOr b.sPre sPost fun x => inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val)
      Market.size x)
    {Q : Dex → Dex → Prop} (hQ : ∀ D, Q D D)
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d) ∧
      Q (dexOf d) (Dex.read sPost (b.dataPtr i.val)))
    (hMkt : ∀ m', (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner →
      m'.data.size = m.data.size → mktOf m' = Market.read sPost (b.dataPtr j.val) →
      DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key j))
    {R : Market → Market → Prop} (hRefl : ∀ M, R M M)
    (hRel : IsMktAcct w.progId m → R (mktOf m) (Market.read sPost (b.dataPtr j.val)))
    (hBuf : IsMktAcct w.progId m → BufRel (mktOf m) (Market.read sPost (b.dataPtr j.val))) :
    StepBoth Q R w F o c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (slotDirty b ni (by simp) (acctFit b hd hDl.2.1)) (slotDirty b nj (by simp) (acctFit b hm sm))
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
    (ctx.funded _ wi _ hd)
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
    (ctx.funded _ wj _ hm)
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) ∧
      DexsRel Q w.progId w.dexKey c (commitTx c metas signers sPost) := by
    have fields := hF key.symm
    have fx : DexPresFields (dexOf d') (dexOf d) := (show dexOf d' = _ from hR) ▸ fields.1
    refine ⟨dexAccountPres_of (key ▸ hd) (key ▸ hd') ⟨hO.trans hDl.1, hS.trans hDl.2.1, fx.1.trans hDl.2.2⟩ fx,
      fun d1 d2 h1 h2 _ _ => ?_⟩
    cases Option.some.inj ((key ▸ hd).symm.trans h1)
    cases Option.some.inj ((key ▸ hd').symm.trans h2)
    exact (show dexOf d' = _ from hR) ▸ fields.2
  have liftM {S : Market → Market → Prop}
      (hS : IsMktAcct w.progId m → S (mktOf m) (Market.read sPost (b.dataPtr j.val)))
      {k} (h : k = b.key i ∨ k = b.key j) {a a'} (ha : c.accts k = some a)
      (ha' : (commitTx c metas signers sPost).accts k = some a') (isA : IsMktAcct w.progId a) :
      S (mktOf a) (mktOf a') := by
    rcases h with rfl | rfl
    · cases Option.some.inj (hd.symm.trans ha)
      exact absurd (hDl.2.1.symm.trans isA.2.1) (by decide)
    · cases Option.some.inj (hm.symm.trans ha)
      cases Option.some.inj (hm'.symm.trans ha')
      exact (show mktOf m' = _ from hR') ▸ hS isA
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) ctx.inv
    (ctx.funded.dataCreditFrame (b := b) hDirty fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun _ _ h => h.elim (· ▸ NativeAccount.exclude hd' (hS.trans hDl.2.1 ▸ by decide))
      (· ▸ NativeAccount.exclude hm' (hS'.trans sm ▸ by decide)))
    (fun h => h.elim (ne_vault ctx.inv (acctOrEmpty_eq_of_lookup hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault ctx.inv (acctOrEmpty_eq_of_lookup hm ▸ sm ▸ by decide)))
    hQ (fun h => h.elim dex (absurd · (ne_dex ctx.inv (acctOrEmpty_eq_of_lookup hm ▸ sm ▸ by decide))))
    (fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR'))
    hRefl (fun _ h _ _ ha ha' isA _ => liftM hRel h ha ha' isA) fun _ h _ _ ha ha' isA _ => liftM hBuf h ha ha' isA
theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a : ChainAcct} {sz : UInt64}
    {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  hW.weaken fun _ => slotDirty b nd (List.mem_singleton_self _) (acctFit b h hs)
/-! ### Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/
/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, frozen fields, magic and inv. -/
theorem dirtyOK_market_upd {w : TypedWorld} {canRetire : Bool} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : w.Inv c) {φ : Type} {F : Market → φ}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hO : post.owner = pre.owner)
    (hsz : post.data.size = pre.data.size) (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET) {au : Market → Market}
    (hAu : ∀ m, MktKeep F (au m) m)
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w F canRetire c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  exact dirtyOK_market hPre hPost hO hsz hIs (hm ▸ hAu (mktOf pre)) (hMk k pre hPre hIs)
theorem startWindDown_both (w : TypedWorld) : HandlerBoth InsRel w .startWindDown :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ ctx hRun => by
    obtain ⟨b, act, -, ⟨a, ha, hO, hS, hR⟩, -⟩ := (startWindDown_effect ctx.bounds ctx.funded hRun).1
    refine stepFacts_slot ctx b.mkt_some b.mkt_size ha hS
      (slot_dirty (b.allNonDup 0) b.mkt_some b.mkt_size ((startWindDown_effect ctx.bounds ctx.funded hRun).2 b))
      (dirtyOK_market_upd ctx.inv b.mkt_some ha (hO.trans b.mkt_owner.symm) (hS.trans b.mkt_size.symm)
        b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN})) (fun _ => ⟨rfl, rfl, rfl,
          fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            fun hs => absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩, rfl⟩) hR)
      (fun _ => .ofEq rfl) (fun _ => .refl)
      (fun a' ha' _ => (Option.some.inj (ha.symm.trans ha') ▸ (show mktOf a = _ from hR)) ▸
        .setStatus (fun e => absurd (act.symm.trans e) (by decide)) (by decide))
      fun a' ha' _ => by
        cases Option.some.inj (ha.symm.trans ha')
        rw [(show mktOf a = _ from hR)]
        exact ⟨fun e => absurd (act.symm.trans e) (by decide), .inl (.inr ⟨act, rfl⟩), rfl,
          fun _ => ⟨Nat.le_refl _, by
            dsimp only [mktOf]
            rw [UInt64.sub_self, UInt64.add_zero]⟩,
          fun hr => absurd (by exact hr : STATUS_WINDDOWN = STATUS_RESOLVED) (by decide)⟩
theorem initPortfolio_both (w : TypedWorld) : HandlerBoth InsRel w .initPortfolio :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ ctx hRun => by
    obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, -⟩ := (initPortfolio_effect ctx.bounds ctx.funded hRun).1
    obtain ⟨old, hold, hOldSz, hMag0, hMem⟩ := (initPortfolio_effect ctx.bounds ctx.funded hRun).2 b
    refine stepFacts_slot ctx hold hOldSz haPost hSz
      (slot_dirty (b.allNonDup 1) hold hOldSz hMem)
      (DirtyOK.of_lookups hold haPost (absurd · (not_mkt hSz)) (fun _ _ => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag0))) (fun _ => .ofEq rfl) (fun _ => .refl)
      (fun _ _ isA => absurd isA (not_mkt hOldSz)) fun _ _ isA => absurd isA (not_mkt hOldSz)
    have hZeroSum (f : Leg → UInt64) : TypedChainComposition.legSum f aPost = 0 := by
      unfold TypedChainComposition.legSum legOf
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [hLegs j (List.mem_range.mp hj)]
      rfl
    refine ⟨?_, ?_, ?_, fun j hj _ => ?_⟩
    · unfold PflMmExact pflOf
      rw [hHdr, hZeroSum]
      rfl
    · unfold pflOf
      rw [hHdr, hZeroSum]
      rfl
    · unfold pflOf
      rw [hHdr, hZeroSum]
      rfl
    · unfold legOf
      rw [hLegs j hj]
      exact ⟨rfl, rfl, rfl⟩
theorem setPortfolioMatcher_both (w : TypedWorld) : HandlerBoth InsRel w .setPortfolioMatcher :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ metas _ _ _ ctx hRun => by
    obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
      (setPortfolioMatcher_effect ctx.bounds ctx.funded hRun).1
    obtain ⟨old', hold', hOwn, hOldSz, hMag, hMem⟩ := (setPortfolioMatcher_effect ctx.bounds ctx.funded hRun).2 b
    cases hold.symm.trans hold'
    refine stepFacts_slot ctx hold hOldSz haPost hSz
      (slot_dirty (b.allNonDup 0) hold hOldSz hMem) ?_ (fun _ => .ofEq rfl)
      (fun _ => .refl) (fun _ _ isA => absurd isA (not_mkt hOldSz)) fun _ _ isA => absurd isA (not_mkt hOldSz)
    have size := hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
    exact dirtyOK_portfolio_upd ctx.inv hold haPost (hSz.trans size.symm) hOwn size hMag
      (au := fun f => {f with matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero})
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hHdrPost fun j hj => by
        rw [← portfolioLayout.slotListBytes_getElem aPost.data hj,
          ← portfolioLayout.slotListBytes_getElem old.data hj]
        simp only [hSlotsPost]
end Serialization

/-! ## 2. Ops 19 and 0 -/
open Percolator.TypedAccounts
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto

section Serialization
variable {w : TypedWorld} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n k : Nat} {sPost t : SvmState} {φ : Type} {F : Market → φ}
theorem lamports_disj_inSlotHeaderOrData (b : TxSlotBundle c metas signers ix p k) {i : Fin k}
    (ndi : b.nonDup i = true) (j : Nat) (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false) :
    ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have ⟨h8, h40, h72, h80, h88⟩ : (8 : UInt64).toNat = 8 ∧ (40 : UInt64).toNat = 40 ∧
      ABI.accLamportsOffset.toNat = 72 ∧ (80 : UInt64).toNat = 80 ∧ ABI.accDataOffset.toNat = 88 := by decide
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
    all_goals omega
theorem lamports_avoid (b : TxSlotBundle c metas signers ix p n)
    {i : Fin n} (canonical : b.nonDup i = true) {D : Pubkey → Prop} :
    SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) :=
  fun j hj nd _ => lamports_disj_inSlotHeaderOrData b canonical j hj nd
theorem withinSlot_full {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {base size x : Ptr}
    (h : WithinSlot b i base size) (hx : inSpan base size x) : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  unfold WithinSlot slotSize inSpan inSlotFull inSpanNat at *
  omega
private theorem lamports_full {b : TxSlotBundle c metas signers ix p n} {i : Fin n} (nd : b.nonDup i = true)
    {x : Ptr} (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x :=
  withinSlot_full (slot_subspan nd (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])) hx
theorem closeAndCommit (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (ctx : CoreTxCtx w c metas signers ix) (hWrt : metaIsWritable metas b.accKey = true)
    (wj : metaIsWritable metas (b.tx.key b.destCanon) = true) (ne : b.accKey ≠ b.destKey)
    (closeSize : UInt64)
    (hSzVal : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = closeSize)
    (size : closeSize = PflOff.size ∨ closeSize = Market.size)
    (hRun : closeProgram b.tx 0 b.destCanon closeSize b.tx.sPre = .ok () t) :
    StepBoth (DexBucketsRel (opDexOk ix .closeAccount)) InsRel w F .closeAccount c (commitTx c metas signers t) := by
  have fit8 : 8 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := by
    change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
    rw [hSzVal] at info
    exact info.symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  obtain ⟨closed, _, hFr0, hLam, -⟩ := closeTail b.tx ni nj
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) hWrt wj hSzVal (Nat.le_of_eq hs.symm)
    fit8 b.dest_canon_key hRun
  have hCase := size.imp (fun pf => hs.trans (congrArg UInt64.toNat pf)) (fun pf => hs.trans (congrArg UInt64.toNat pf))
  have src : (b.tx.acct 0).lamports ≠ 0 := ctx.funded.slot hWrt hold
  have pos : 0 < (b.tx.acct 0).lamports.toNat :=
    Nat.pos_of_ne_zero fun zero => src (UInt64.toNat_inj.mp zero)
  have credit : ∃ z, (commitTx c metas signers t).accts (b.tx.key b.destCanon) = some z ∧
      (b.tx.acct b.destCanon).lamports.toNat ≤ z.lamports.toNat := by
    unfold TxSlotBundle.acct
    rw [b.dest_canon_key]
    obtain ⟨a, dest, sum⟩ := closed.dest (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))
    exact ⟨a, dest, sum ▸ Nat.le_add_left _ _⟩
  have clean : CreditFrame c (commitTx c metas signers t) (· = b.accKey) := by
    refine ctx.funded.creditFrame (b := b.tx) (slots := [0, b.destCanon.val]) (hFr0.trans_union hLam)
      ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
        congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
        ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni))) ?_ ?_
    · rintro _ (⟨i, mem, nd, hit⟩ | hit | hit)
      · exact b.tx.inDirtyDataSlots_sub_inDirtySlots ⟨i, by simp [List.mem_singleton.mp mem], nd, hit⟩
      · exact ⟨_, by simp, nj, lamports_full nj hit⟩
      · exact ⟨_, by simp, ni, lamports_full ni hit⟩
    · intro i hi
      exact (List.mem_cons.mp hi).imp (congrArg b.tx.key ∘ Fin.ext)
        (fun eq => (Fin.ext (List.mem_singleton.mp eq) : i = b.destCanon) ▸ credit)
  have deleted {k} (h : k = b.accKey) : (commitTx c metas signers t).accts k = none := h ▸ closed.1
  exact stepFacts_of_avoid (· = b.accKey) ctx.inv clean
    (fun _ _ eq _ hz => nomatch (deleted eq).symm.trans hz)
    (ne_vault ctx.inv (hCase.elim (· ▸ by decide) (· ▸ by decide))) (fun _ => .ofEq rfl)
    (absurd · (ne_dex ctx.inv (hCase.elim (· ▸ by decide) (· ▸ by decide))))
    (fun _ h => DirtyOK.deleted (deleted h)) (fun _ => .refl)
    (fun _ h _ _ _ ha => nomatch (deleted h).symm.trans ha)
    fun _ h _ _ _ ha => nomatch (deleted h).symm.trans ha
theorem closeAccount_both (w : TypedWorld) : HandlerBoth InsRel w .closeAccount :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ ctx run => by
    obtain ⟨b, _, ne, _, wi, wj, _, sz, kind, len, _, tail⟩ := closeAccount_effect ctx.bounds run
    exact closeAndCommit b ctx wi wj ne sz len kind tail
/-! ### Op 0 (`initDex`) -/
theorem cpiFree_unpack_initDex (i : Ptr) : CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  cpi_free_loops
theorem fresh_vault_dirty {w : TypedWorld} {canRetire : Bool} {c post : AccountDb} {key : Pubkey}
    (empty : (c.acctOrEmpty key).data.size = 0)
    (small : ∀ a, post.accts key = some a → a.data.size ≤ 165) : DirtyOK w F canRetire c post key := by
  have old {a} (h : c.accts key = some a) : a.data.size = (0 : UInt64).toNat := acctOrEmpty_eq_of_lookup h ▸ empty
  exact ⟨fun a h hm => absurd hm.2.1 (Nat.ne_of_lt (Nat.lt_of_le_of_lt (small a h) (by decide))),
    fun a h hp => absurd hp.2.1 (Nat.ne_of_lt (Nat.lt_of_le_of_lt (small a h) (by decide))),
    fun _ _ h hm => absurd hm (not_mkt (old h)), fun _ _ h hr => absurd (old h ▸ hr.2.1) (by decide),
    fun _ _ h hm => absurd hm (not_mkt (old h))⟩
theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h
def vaultW (b : TxSlotBundle c metas signers ix p 6) (x : Ptr) : Prop :=
  (b.acct 1).data.size = 0 ∧ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.inDirtySlots [3] x
theorem initDex_finish (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId)
    (ctx : CoreTxCtx w c metas signers ix) {old : ChainAcct} (hd : c.accts b.dexKey = some old)
    (sd : old.data.size = Dex.size.toNat) (oldMagic : byteArrayReadU32 old.data 0 = 0)
    (hWrtD : metaIsWritable metas b.dexKey = true)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (vaultSize : (b.tx.acct 3).data.size = 0)
    {s4 : SvmState} (len : s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165)
    (W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx)) (header : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88)
    (tail : MemStackOr s4 sPost (inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size)) :
    StepBoth (DexBucketsRel (opDexOk ix .initDex)) InsRel w F .initDex c (commitTx c metas signers sPost) := by
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := tail.accMemUnchanged
    ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    fun x hx hit =>
      (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 :=
    (readback_of_header ⟨nd 0, hWrtD⟩ (ctx.funded.slot hWrtD hd) (header.trans tailHead)).1
  have full := (slot_dirty (nd 0) hd sd tail).weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := ((b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1).readU64 (off := ABI.accDataLenOffset)
    (b.tx.slot_spanValid (nd 3)).2 (vaultSize ▸ by decide)
  unfold vaultW at W4
  have hFrame := W4.trans_union tail
  let v : Fin 6 := 3
  let fresh : Pubkey → Prop := fun k => (k = b.vaultPdaKey ∨ k = b.adminKey) ∧ (c.acctOrEmpty k).data.size = 0
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ fresh k
  let touched : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoid : SlotsAvoid c metas signers touched (fun x => (vaultW b.tx) x ∨ inSpan b.dexData Dex.size x) := by
    refine AgaveAuto.SlotsAvoid.union (AgaveAuto.SlotsAvoid.union
      ((lamports_avoid b.tx (nd 1)).mono fun _ h => h.2)
      (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun _ hi =>
        Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))) ?_
    exact (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun _ hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => slotDirty b.tx (nd 0) (List.mem_singleton_self 0) (acctFit b.tx hd sd) hx
  have small {k} (hk : fresh k) (a : ChainAcct) (ha : (commitTx c metas signers sPost).accts k = some a) :
      a.data.size ≤ 165 := by
    rcases hk with ⟨rfl | rfl, empty⟩
    · obtain ⟨_, rfl⟩ := commitTx_writable_at_slot_some c metas signers sPost hWrtV
        (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl (b.tx.hNonDup v (nd v)) ha
      rw [readChainAcctFromSlot_size]
      exact UInt64.le_iff_toNat_le.mp (same.symm ▸ len)
    · have clean : ¬ touched b.adminKey :=
        fun h => h.elim (b.tx.key_ne (by decide) (nd 1) (nd 0)) (b.tx.key_ne (by decide) (nd 1) (nd 3))
      refine commitTx_preserves_universal_acct_pred (fun k a => k = b.adminKey → a.data.size ≤ 165)
        (fun _ _ _ h => h) (fun _ _ _ => Nat.zero_le _) c metas signers ix w.progId defaultCpiHandler
        sPost (fun x => vaultW b.tx x ∨ inSpan b.dexData Dex.size x) b.tx.hB ?_ ?_ ?_ _ _ ha rfl
      · rintro _ a ha rfl
        exact Nat.le_trans (Nat.le_of_eq (acctOrEmpty_eq_of_lookup ha ▸ empty)) (Nat.zero_le _)
      · exact fun x hx no => hFrame x (not_or.mpr
          ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx), no⟩)
      · rintro _ j hj key nd _ ⟨x, hx, hw⟩ rfl
        exact (avoid j hj nd (key ▸ clean) x (key ▸ hx) hw).elim
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨_, -, hdA, hDl, -⟩ := id ctx.inv
    exact fun e => absurd (((Option.some.inj ((e ▸ hdA).symm.trans hd)) ▸ hDl.2.2).symm.trans oldMagic) (by decide)
  have hdPostSz := read.data_size_eq.trans (congrArg (·.data.size) (accountEq b.tx hd))
  have dex := DirtyOK.sized (w := w) (F := F) (canRetire := false) hd read.lookup (sd ▸ by decide)
    (hdPostSz.trans sd ▸ by decide) (hdPostSz.trans sd ▸ by decide) (absurd · (not_retired oldMagic))
  let slots := 0 :: 3 :: (if (b.tx.acct 1).data.size = 0 then [1] else [])
  have clean : CreditFrame c (commitTx c metas signers sPost) dirty := by
    refine ctx.funded.creditFrame (b := b.tx) (slots := slots) hFrame
      (fun j hj nd no => avoid j hj nd fun h => no (h.imp_right fun key => ⟨Or.inl key, key ▸ vaultSize⟩)) ?_ ?_
    · rintro x ((⟨empty, hit⟩ | ⟨i, mem, nd, hit⟩) | hit)
      · exact ⟨1, by simp [slots, empty], nd 1, lamports_full (nd 1) hit⟩
      · exact ⟨i, by simp [slots, List.mem_singleton.mp mem], nd, hit⟩
      · exact ⟨0, by simp [slots], nd 0, withinSlot_full (slot_data_span (nd 0)
          (Nat.le_add_right_of_le (acctFit b.tx hd sd))) hit⟩
    · intro i mem
      simp only [slots, List.mem_cons] at mem
      rcases mem with eq | eq | last
      · exact Or.inl (Or.inl (congrArg b.tx.key (Fin.ext eq)))
      · cases (Fin.ext eq : i = 3)
        exact Or.inl (Or.inr ⟨Or.inl rfl, vaultSize⟩)
      · split at last
        · rename_i empty
          cases (Fin.ext (List.mem_singleton.mp last) : i = 1)
          exact Or.inl (Or.inr ⟨Or.inr rfl, empty⟩)
        · cases last
  have notMkt {R' : Prop} {k : Pubkey} (hk : dirty k) {a : ChainAcct}
      (ha : c.accts k = some a) (isA : IsMktAcct w.progId a) : R' :=
    hk.elim (fun h => absurd (isA.2.2.symm.trans (Option.some.inj (hd.symm.trans (h ▸ ha)) ▸ oldMagic)) (by decide))
      fun h => absurd ((acctOrEmpty_eq_of_lookup ha ▸ h.2).symm.trans isA.2.1) (by decide)
  exact stepFacts_of_avoid (o := .initDex) dirty ctx.inv clean (fun ne => (ne rfl).elim)
    (fun h => h.elim (ne_vault ctx.inv (show (b.tx.acct 0).data.size ≠ 165 from (accountEq b.tx hd ▸ sd) ▸ by decide))
      (fun h => ne_vault ctx.inv (h.2 ▸ by decide) rfl))
    (fun _ => .ofEq rfl) (fun h => h.elim (absurd · hDNeDex)
      (fun h => (ne_dex ctx.inv (h.2 ▸ by decide) rfl).elim))
    (fun _ h => h.elim (· ▸ dex) (fun hk => fresh_vault_dirty hk.2 (small hk))) (fun _ => .refl)
    (fun _ h _ _ ha _ isA _ => notMkt h ha isA) fun _ h _ _ ha _ isA _ => notMkt h ha isA
theorem initDex_both (w : TypedWorld) : HandlerBoth InsRel w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol h22 _ hRun scope
  obtain ⟨b, _, _, _, old, s4, hd, sd, magic, wd, wv, vsz, len, frame, header, tail⟩ :=
    initDex_effect hB hPol (Or.inr h22) (pre_ok (cpiFree_unpack_initDex _)) hRun
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  refine initDex_finish b ⟨hB, hInv, scope.funds.existing⟩ hd sd magic wd wv vsz len ?_ header tail
  unfold vaultW
  exact frame.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, withinSlot_full inside hit⟩

end Serialization

/-! ## 3. Ops 16, 4, 2 -/
open Percolator.Core.SimpleOps LeanSVM.Verify.SymExec
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs

local instance (b n : UInt64) : Decidable (SpanValid b n) := inferInstanceAs (Decidable (_ ∧ _))
local instance (a n b k : UInt64) : Decidable (spansDisjoint a n b k) := inferInstanceAs (Decidable (_ ∨ _))
/-- The sweep writes only inside the DEX and market records: two runs of `sweep_keeps` over disjoint dummy
    portfolio spans below the account region leave no other byte in both walls. -/
theorem sweep_frame {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (dm : spansDisjoint d Dex.size m Market.size) (hd : STACK_MEM_HI.toNat + 4096 ≤ d.toNat)
    (hm : STACK_MEM_HI.toNat + 4096 ≤ m.toNat) {s t : SvmState} (h : sweepResolvedDust d m s = .ok () t) :
    MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  have fr (p l : Ptr) (vp : SpanValid p PortfolioHeader.size) (vl : SpanValid l Leg.size)
      (hp : p.toNat + PortfolioHeader.size.toNat ≤ STACK_MEM_HI.toNat + 4096)
      (hl : l.toNat + Leg.size.toNat ≤ STACK_MEM_HI.toNat + 4096)
      (pl : spansDisjoint p PortfolioHeader.size l Leg.size) : Frame d m p l :=
    ⟨vd, vm, vp, vl, dm, .inr (Nat.le_trans hp hd), .inr (Nat.le_trans hl hd), .inr (Nat.le_trans hp hm),
      .inr (Nat.le_trans hl hm), pl⟩
  have f1 := fr STACK_MEM_HI (STACK_MEM_HI + 1024) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := fr (STACK_MEM_HI + 2048) (STACK_MEM_HI + 3072) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, c1, -⟩ := sweep_keeps f1 Ctx.init h
  obtain ⟨_, _, c2, -⟩ := sweep_keeps f2 Ctx.init h
  intro x hx
  have out {p l : Ptr} (f : Frame d m p l) (w : Wall d m p l x) :
      inSpan p PortfolioHeader.size x ∨ inSpan l Leg.size x := by
    rcases w with a | a | a | a
    · exact (hx (.inr (.inl (inFieldSpans_inSpan f.vd (by decide) a)))).elim
    · exact (hx (.inr (.inr (inFieldSpans_inSpan f.vm (by decide) a)))).elim
    · exact .inl (inFieldSpans_inSpan f.vp (by decide) a)
    · exact .inr (inFieldSpans_inSpan f.vl (by decide) a)
  refine Classical.byCases (fun w1 : Wall d m _ _ x => c2.w x fun bad => bad.elim (hx ∘ .inl) fun w2 => by
    rcases out f1 w1 with a | a
    all_goals rcases out f2 w2 with b | b
    all_goals exact not_inSpan_of_spansDisjoint (by decide) a b) fun w1 => c1.w x fun bad => bad.elim (hx ∘ .inl) w1
theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m) (hL : m'.adlLong = m.adlLong)
    (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps) (hI : m'.insFronted = 0)
    (hN : m'.resolvedNum = min a d) (hD : m'.resolvedDen = d) : MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD, UInt64ArithAuto.toNat_min]
  exact Nat.min_le_right _ _
/-- What `ResolveMarket` does to a market: nothing to its insurance ledger (`InsRel`), or it leaves it `RESOLVED`
    with exact `BufResolvedSweepM` routing and `insurance` not lowered while an insurance authority is set. -/
def ResolveRel (M M' : Market) : Prop :=
  InsRel M M' ∨ (BufResolvedSweepM M M' ∧ (M.insuranceAuth ≠ Pubkey.zero → M.insurance.toNat ≤ M'.insurance.toNat))
private theorem resolveDustSweepPure_eq_spec (d : Dex) (m : Market) :
    resolveDustSweepPure d m = dustSweepSpec (decide (m.insuranceAuth ≠ Pubkey.zero))
      (decide (m.bufferAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m := rfl
private theorem resolveDustSweep_pres (d : Dex) (m : Market) :
    let r := resolveDustSweepPure d m
    r.1.magic = d.magic ∧ r.1.quoteMint = d.quoteMint ∧ r.1.vaultPda = d.vaultPda ∧
    r.1.vaultBalance = d.vaultBalance ∧
    r.2.magic = m.magic ∧ r.2.dex = m.dex ∧ mktFrozenFields r.2 = mktFrozenFields m ∧
    keptOf true true false r.2 = keptOf true true false m ∧ r.2.bufferAuth = m.bufferAuth ∧
    r.2.status = m.status ∧ r.2.insFronted = 0 ∧ r.2.totalPosPnl = m.totalPosPnl ∧
    r.2.adlLong = m.adlLong ∧ r.2.adlShort = m.adlShort ∧ r.2.maxFrontBps = m.maxFrontBps ∧
    r.2.resolvedNum = m.resolvedNum ∧ r.2.resolvedDen = m.resolvedDen := by
  have h1 : ∀ (hi hr : Bool) (d0 : Dex) (m0 : Market),
      let r := stageResidual hi hr d0 m0
      r.1.magic = d0.magic ∧ r.1.quoteMint = d0.quoteMint ∧ r.1.vaultPda = d0.vaultPda ∧
      r.1.vaultBalance = d0.vaultBalance ∧ r.2.magic = m0.magic ∧ r.2.dex = m0.dex ∧
      mktFrozenFields r.2 = mktFrozenFields m0 ∧
      keptOf true true false r.2 = keptOf true true false m0 ∧
      r.2.bufferAuth = m0.bufferAuth ∧ r.2.status = m0.status ∧ r.2.totalPosPnl = m0.totalPosPnl ∧
      r.2.adlLong = m0.adlLong ∧ r.2.adlShort = m0.adlShort ∧ r.2.maxFrontBps = m0.maxFrontBps ∧
      r.2.resolvedNum = m0.resolvedNum ∧ r.2.resolvedDen = m0.resolvedDen := by
    intro hi hr d0 m0
    dsimp only
    unfold stageResidual
    by_cases hRp : m0.realizedPool > 0
    · cases hi
      all_goals cases hr
      all_goals simp only [hRp, Bool.false_eq_true, ↓reduceIte, true_and, and_true, and_self]
      all_goals exact ⟨rfl, rfl⟩
    · simp only [hRp, ↓reduceIte, and_self]
  have h2 : ∀ (hi hr : Bool) (d0 : Dex) (m0 : Market),
      let r := stageOrphanIns hi hr d0 m0
      r.1.magic = d0.magic ∧ r.1.quoteMint = d0.quoteMint ∧ r.1.vaultPda = d0.vaultPda ∧
      r.1.vaultBalance = d0.vaultBalance ∧ r.2.magic = m0.magic ∧ r.2.dex = m0.dex ∧
      mktFrozenFields r.2 = mktFrozenFields m0 ∧
      keptOf true true false r.2 = keptOf true true false m0 ∧
      r.2.bufferAuth = m0.bufferAuth ∧ r.2.status = m0.status ∧ r.2.insFronted = 0 ∧
      r.2.totalPosPnl = m0.totalPosPnl ∧ r.2.adlLong = m0.adlLong ∧ r.2.adlShort = m0.adlShort ∧
      r.2.maxFrontBps = m0.maxFrontBps ∧ r.2.resolvedNum = m0.resolvedNum ∧ r.2.resolvedDen = m0.resolvedDen := by
    intro hi hr d0 m0
    dsimp only
    unfold stageOrphanIns
    cases hi
    · cases hr
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases hI : m0.insurance > 0
        all_goals simp only [hI, Bool.not_false, Bool.true_and, ↓reduceIte, true_and, and_true, and_self]
        all_goals exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3 : ∀ (hi hb hr : Bool) (d0 : Dex) (m0 : Market),
      let r := stageOrphanBuf hi hb hr d0 m0
      r.1.magic = d0.magic ∧ r.1.quoteMint = d0.quoteMint ∧ r.1.vaultPda = d0.vaultPda ∧
      r.1.vaultBalance = d0.vaultBalance ∧ r.2.magic = m0.magic ∧ r.2.dex = m0.dex ∧
      mktFrozenFields r.2 = mktFrozenFields m0 ∧
      keptOf true true false r.2 = keptOf true true false m0 ∧
      r.2.bufferAuth = m0.bufferAuth ∧ r.2.status = m0.status ∧ r.2.insFronted = m0.insFronted ∧
      r.2.totalPosPnl = m0.totalPosPnl ∧ r.2.adlLong = m0.adlLong ∧ r.2.adlShort = m0.adlShort ∧
      r.2.maxFrontBps = m0.maxFrontBps ∧ r.2.resolvedNum = m0.resolvedNum ∧ r.2.resolvedDen = m0.resolvedDen := by
    intro hi hb hr d0 m0
    dsimp only
    unfold stageOrphanBuf
    by_cases hB : m0.buffer > 0
    · cases hi
      all_goals cases hb
      all_goals cases hr
      all_goals simp only [hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, decide_true, ↓reduceIte, true_and, and_true, and_self]
      all_goals exact ⟨rfl, rfl⟩
    · simp only [hB, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [resolveDustSweepPure_eq_spec]
  unfold dustSweepSpec
  dsimp only
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
    h1 (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ :=
    h2 (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero))
      (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).1
      (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ :=
    h3 (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.bufferAuth ≠ Pubkey.zero))
      (decide (m.rewardRecipient ≠ Pubkey.zero))
      (stageOrphanIns (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero))
        (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).1
        (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).2).1
      (stageOrphanIns (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero))
        (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).1
        (stageResidual (decide (m.insuranceAuth ≠ Pubkey.zero)) (decide (m.rewardRecipient ≠ Pubkey.zero)) d m).2).2
  exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3), c4.trans (b4.trans a4),
    c5.trans (b5.trans a5), c6.trans (b6.trans a6), c7.trans (b7.trans a7), c8.trans (b8.trans a8),
    c9.trans (b9.trans a9), c10.trans (b10.trans a10), c11.trans b11, c12.trans (b12.trans a11),
    c13.trans (b13.trans a12), c14.trans (b14.trans a13), c15.trans (b15.trans a14),
    c16.trans (b16.trans a15), c17.trans (b17.trans a16)⟩
private theorem resolveDustSweep_trace {ix : ByteArray} {d0 : Dex} {m0 : Market}
    (hB : ResolveSweepBounds d0 m0) :
    let mMid : Market := { m0 with
      status := STATUS_RESOLVED, insFronted := 0,
      resolvedNum := min m0.realizedPool 0, resolvedDen := 0 }
    DexTrace (opDexOk ix .resolveMarket) d0 (resolveDustSweepPure d0 mMid).1 := by
  have hOk : opDexOk ix .resolveMarket .sweep := by
    simp [opDexOk]
  have hStep : ∀ {a b : Dex}, DexStep .sweep a b → DexTrace (opDexOk ix .resolveMarket) a b :=
    fun s => .snoc (.refl _) ⟨.sweep, hOk, s⟩
  have hTrans : ∀ {a b c : Dex}, DexTrace (opDexOk ix .resolveMarket) a b →
      DexTrace (opDexOk ix .resolveMarket) b c → DexTrace (opDexOk ix .resolveMarket) a c := by
    intro a b c h1 h2
    induction h2 with
    | refl => exact h1
    | snoc _ s ih => exact .snoc ih s
  obtain ⟨h1, h3, h5, h6, h8, h9, h11, h13⟩ := hB
  dsimp only
  let mMid : Market := { m0 with
    status := STATUS_RESOLVED, insFronted := 0,
    resolvedNum := min m0.realizedPool 0, resolvedDen := 0 }
  change DexTrace _ _ (resolveDustSweepPure d0 mMid).1
  rw [resolveDustSweepPure_eq_spec]
  unfold dustSweepSpec
  change DexTrace _ _ (stageOrphanBuf (decide (m0.insuranceAuth ≠ Pubkey.zero))
    (decide (m0.bufferAuth ≠ Pubkey.zero)) (decide (m0.rewardRecipient ≠ Pubkey.zero)) _ _).1
  generalize decide (m0.insuranceAuth ≠ Pubkey.zero) = hi at h3 h5 h6 h8 h9 h11 h13 ⊢
  generalize decide (m0.bufferAuth ≠ Pubkey.zero) = hb at h9 h11 h13 ⊢
  generalize decide (m0.rewardRecipient ≠ Pubkey.zero) = hr at h3 h5 h6 h8 h9 h11 h13 ⊢
  have hS1 : DexTrace (opDexOk ix .resolveMarket) d0 (stageResidual hi hr d0 mMid).1 := by
    unfold stageResidual
    by_cases hRp : mMid.realizedPool > 0
    · have hRp' : 0 < m0.realizedPool.toNat := UInt64.lt_iff_toNat_lt.mp hRp
      cases hi
      all_goals cases hr
      all_goals simp only [hRp, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.not_true,
        Bool.not_false, Bool.true_and, Bool.false_and] at h3 h5 ⊢
      · exact hStep (.sweepDustToIns _ hRp' h1 h3)
      · exact hStep (.sweepDustToFee _ hRp' h1 h5)
      · exact hStep (.sweepDustToIns _ hRp' h1 h3)
      · exact hStep (.sweepDustToIns _ hRp' h1 h3)
    · simp only [hRp, ↓reduceIte]
      exact .refl _
  let r1 := stageResidual hi hr d0 mMid
  have hS2 : DexTrace (opDexOk ix .resolveMarket) r1.1 (stageOrphanIns hi hr r1.1 r1.2).1 := by
    unfold stageOrphanIns
    cases hi
    · cases hr
      · simp
        exact .refl _
      · have hR1Ins : r1.2.insurance = m0.insurance := by
          dsimp only [r1, stageResidual]
          by_cases hRp : mMid.realizedPool > 0
          all_goals simp [hRp, mMid]
        have hR1tIns : r1.1.totalInsurance = d0.totalInsurance := by
          dsimp only [r1, stageResidual]
          by_cases hRp : mMid.realizedPool > 0
          all_goals simp [hRp]
        have hR1tRew : r1.1.totalRewards = d0.totalRewards + m0.realizedPool := by
          dsimp only [r1, stageResidual]
          by_cases hRp : mMid.realizedPool > 0
          · simp [hRp, mMid]
          · have hZ : m0.realizedPool = 0 := UInt64.toNat_inj.mp (by
              have h0 : ¬ (0 < m0.realizedPool.toNat) := fun hp => hRp (UInt64.lt_iff_toNat_lt.mpr hp)
              have hz : (0 : UInt64).toNat = 0 := rfl
              omega)
            simp [hRp, hZ]
        simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, UInt64.add_zero] at h6 h8 ⊢
        by_cases hMi : r1.2.insurance > 0
        · simp only [hMi, ↓reduceIte]
          rw [hR1Ins] at hMi ⊢
          exact hStep (.sweepOrphanIns _ (UInt64.lt_iff_toNat_lt.mp hMi) (hR1tIns ▸ h6) (hR1tRew ▸ h8))
        · simp only [hMi, ↓reduceIte]
          exact .refl _
    · simp
      exact .refl _
  let r2 := stageOrphanIns hi hr r1.1 r1.2
  have hS3 : DexTrace (opDexOk ix .resolveMarket) r2.1 (stageOrphanBuf hi hb hr r2.1 r2.2).1 := by
    have hBufEq : r2.2.buffer = m0.buffer := by
      dsimp only [r2, stageOrphanIns, r1, stageResidual]
      cases hi
      all_goals cases hr
      all_goals by_cases hRp : mMid.realizedPool > 0
      all_goals simp only [hRp, mMid, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      all_goals try split
      all_goals rfl
    have hTBufEq : r2.1.totalBuffer = d0.totalBuffer := by
      dsimp only [r2, stageOrphanIns, r1, stageResidual]
      cases hi
      all_goals cases hr
      all_goals by_cases hRp : mMid.realizedPool > 0
      all_goals simp only [hRp, mMid, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      all_goals try split
      all_goals rfl
    have hTInsRew : r2.1.totalInsurance =
          d0.totalInsurance + (if (hi || !hr) = true then m0.realizedPool else 0) -
          (if (!hi && hr) = true then m0.insurance + (if (hi || !hr) = true then m0.realizedPool else 0) else 0) ∧
        r2.1.totalRewards =
          d0.totalRewards + (if (!hi && hr) = true then m0.realizedPool else 0) +
          (if (!hi && hr) = true then m0.insurance + (if (hi || !hr) = true then m0.realizedPool else 0) else 0) := by
      have hZ : ∀ u : UInt64, ¬ (u > 0) → u = 0 := fun u hu => UInt64.toNat_inj.mp (by
        have h0 : ¬ (0 < u.toNat) := fun hp => hu (UInt64.lt_iff_toNat_lt.mpr hp)
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega)
      dsimp only [r2, stageOrphanIns, r1, stageResidual]
      cases hi
      · cases hr
        · by_cases hRp : mMid.realizedPool > 0
          · simp only [hRp, mMid, Bool.not_false, Bool.true_and, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, UInt64.sub_zero, and_self]
          · have hRp0 : m0.realizedPool = 0 := hZ _ hRp
            simp only [hRp, mMid, Bool.not_false, Bool.true_and, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, UInt64.sub_zero]
            rw [hRp0]
            simp only [UInt64.add_zero, and_self]
        · by_cases hRp : mMid.realizedPool > 0
          all_goals by_cases hMi : m0.insurance > 0
          all_goals simp only [hRp, hMi, mMid, Bool.not_true, Bool.not_false, Bool.true_and,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, and_self]
          · have hMi0 : m0.insurance = 0 := hZ _ hMi
            rw [hMi0]
            simp only [UInt64.add_zero, UInt64.sub_zero, and_self]
          · have hRp0 : m0.realizedPool = 0 := hZ _ hRp
            rw [hRp0]
            simp only [UInt64.add_zero, and_self]
          · have hRp0 : m0.realizedPool = 0 := hZ _ hRp
            have hMi0 : m0.insurance = 0 := hZ _ hMi
            rw [hRp0, hMi0]
            simp only [UInt64.add_zero, UInt64.sub_zero, and_self]
      · cases hr
        all_goals by_cases hRp : mMid.realizedPool > 0
        all_goals simp only [hRp, mMid, Bool.not_true, Bool.not_false, Bool.false_and,
          Bool.true_or, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, UInt64.sub_zero, and_self]
        · have hRp0 : m0.realizedPool = 0 := hZ _ hRp
          rw [hRp0]
          simp only [UInt64.add_zero, and_self]
        · have hRp0 : m0.realizedPool = 0 := hZ _ hRp
          rw [hRp0]
          simp only [UInt64.add_zero, and_self]
    unfold stageOrphanBuf
    cases hb
    · by_cases hBufP : r2.2.buffer > 0
      · have hBufM : m0.buffer > 0 := hBufEq ▸ hBufP
        have hBufP' : 0 < m0.buffer.toNat := UInt64.lt_iff_toNat_lt.mp hBufM
        cases hr
        · cases hi
          · simp
            exact .refl _
          · simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.or_true, Bool.false_eq_true, ↓reduceIte] at h9 h13 hTInsRew ⊢
            simp only [hBufEq, hBufM, decide_true, ↓reduceIte]
            exact hStep (.sweepOrphanBufToIns _ hBufP' (hTBufEq ▸ h9) (hTInsRew.1 ▸ h13))
        · simp only [Bool.not_false, Bool.true_and, Bool.true_or, ↓reduceIte] at h9 h11 ⊢
          simp only [hBufEq, hBufM, decide_true, ↓reduceIte]
          exact hStep (.sweepOrphanBufToFee _ hBufP' (hTBufEq ▸ h9) (hTInsRew.2 ▸ h11))
      · simp [hBufP]
        exact .refl _
    · simp
      exact .refl _
  exact hTrans (hTrans hS1 hS2) hS3
theorem resolveMarket_both (w : TypedWorld) : HandlerBoth ResolveRel w .resolveMarket :=
  pres_of_cpiFree (fun _ => by cpi_free) fun _ _ _ ix t ctx hRun => by
    obtain ⟨b, d, m, hd, hm, hDl, hMkt, ⟨-, wdBase⟩, hMem, hEq, hBuckets, hIns, hBufLe, hBounds⟩ :=
      (resolveMarket_effect ctx.bounds ctx.funded hRun).2
    let base := mktOf m
    let midM : Market := { base with
      status := STATUS_RESOLVED, insFronted := 0,
      resolvedNum := min base.realizedPool base.totalPosPnl, resolvedDen := base.totalPosPnl }
    have hD1 : Dex.read t b.dexData =
        (if base.totalPosPnl == 0 then resolveDustSweepPure (dexOf d) midM else (dexOf d, midM)).1 :=
      congrArg Prod.fst hEq
    have hM1 : Market.read t b.mktData =
        (if base.totalPosPnl == 0 then resolveDustSweepPure (dexOf d) midM else (dexOf d, midM)).2 :=
      congrArg Prod.snd hEq
    have hP := resolveDustSweep_pres (dexOf d) midM
    have hPres : (Dex.read t b.dexData).magic = (dexOf d).magic ∧
        (Dex.read t b.dexData).quoteMint = (dexOf d).quoteMint ∧
        (Dex.read t b.dexData).vaultPda = (dexOf d).vaultPda ∧
        (Dex.read t b.dexData).vaultBalance = (dexOf d).vaultBalance ∧
        (Market.read t b.mktData).magic = base.magic ∧ (Market.read t b.mktData).dex = base.dex ∧
        mktFrozenFields (Market.read t b.mktData) = mktFrozenFields base ∧
        keptOf true true false (Market.read t b.mktData) = keptOf true true false base ∧
        (Market.read t b.mktData).bufferAuth = base.bufferAuth ∧
        (Market.read t b.mktData).status = STATUS_RESOLVED ∧ (Market.read t b.mktData).insFronted = 0 ∧
        (Market.read t b.mktData).totalPosPnl = base.totalPosPnl ∧
        (Market.read t b.mktData).adlLong = base.adlLong ∧ (Market.read t b.mktData).adlShort = base.adlShort ∧
        (Market.read t b.mktData).maxFrontBps = base.maxFrontBps ∧
        (Market.read t b.mktData).resolvedNum = min base.realizedPool base.totalPosPnl ∧
        (Market.read t b.mktData).resolvedDen = base.totalPosPnl := by
      rw [hD1, hM1]
      by_cases h0 : (base.totalPosPnl == 0) = true
      · simp only [h0, ↓reduceIte]
        exact hP
      · simp only [h0]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4, m1, m2, m3, m4, m5, stRes, front0, hTot, m6, m7, m8, m9, m10⟩ := hPres
    have dexF : DexPresFields (Dex.read t b.dexData) (dexOf d) :=
      ⟨e1, e2, e3, e4, fun hC => by
        unfold DexBucketsConserved at hC ⊢
        rw [hBuckets, e4]
        exact hC⟩
    have hTrace : DexTrace (opDexOk ix .resolveMarket) (dexOf d) (Dex.read t b.dexData) := by
      rw [hD1]
      by_cases h0 : base.totalPosPnl = 0
      · simp only [h0, BEq.rfl, ↓reduceIte]
        have hMid0 : midM = { base with
          status := STATUS_RESOLVED, insFronted := 0,
          resolvedNum := min base.realizedPool 0, resolvedDen := 0 } := by
          simp [midM, h0]
        rw [hMid0]
        exact resolveDustSweep_trace (hBounds h0)
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        exact .refl _
    have mktK : MktKeep (keptOf true true false) (Market.read t b.mktData) base :=
      ⟨m2, m3, m1, fun h => mktGlobalInv_resolved h m6 m7 m8 front0 m9 m10, m4⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id ctx.inv
    have hSweep : BufResolvedSweepM base (Market.read t b.mktData) := by
      refine ⟨.inl wdBase, stRes, fun _ => by simp [front0], hBufLe, hTot ▸ Nat.le_refl _, ?_⟩
      have hPre : bufPreSweepM base (Market.read t b.mktData) = midM := by
        dsimp only [bufPreSweepM]
        rw [ite_eq_left wdBase]
      rw [hPre]
      change _ = if midM.totalPosPnl = 0 then _ else midM
      rw [hM1]
      by_cases h0 : base.totalPosPnl = 0
      · have h0' : midM.totalPosPnl = 0 := h0
        simp only [h0, h0', BEq.rfl, ↓reduceIte, resolveDustSweepPure_eq_spec]
        exact PromiseCoreWaveHandlersTrade.dustSweepSpec_indep _ _ _ _ _ _
      · have h0' : midM.totalPosPnl ≠ 0 := h0
        simp only [beq_false_of_ne h0, Bool.false_eq_true, h0', ↓reduceIte]
    refine stepFacts_dexMkt ctx (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl hMkt.2.1
      hMem (fun _ => .ofEq rfl) (fun _ => ⟨dexF, .ofTrace hTrace⟩)
      (fun _ hm' hO hS hR => dirtyOK_market hm hm' hO hS hMkt (hR ▸ mktK) (hMk _ _ hm hMkt))
      (fun _ => .inl .refl)
      (fun _ => .inr ⟨hSweep, hIns⟩)
      fun _ => ⟨fun h => absurd wdBase (h ▸ by decide), .inr ⟨wdBase, stRes⟩,
        m5, fun h => absurd stRes h, fun _ => .inr hSweep⟩
section
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
theorem oracle_keep {m : Ptr} {s t : SvmState} (hv : SpanValid m Market.size)
    (hW : StructMemWrites m oracleSpans s t) :
    MktKeep (keptOf false true true) (Market.read t m) (Market.read s m) ∧
      InsRel (Market.read s m) (Market.read t m) ∧ BufRel (Market.read s m) (Market.read t m) := by
  have fit : ∀ g ∈ oracleSpans, g.off.toNat + g.size.toNat ≤ Market.size.toNat := by decide
  have r8 := fun off h d => StructMemWrites.readU8_of_disj (off := off) hW hv h fit d
  have r16 := fun off h d => StructMemWrites.readU16_of_disj (off := off) hW hv h fit d
  have r32 := fun off h d => StructMemWrites.readU32_of_disj (off := off) hW hv h fit d
  have r64 := fun off h d => StructMemWrites.readU64_of_disj (off := off) hW hv h fit d
  have rPk := fun off h d => StructMemWrites.readPubkey_of_disj (off := off) hW hv h fit d
  refine ⟨?_, .ofEq ?_, .ofEq ?_⟩
  all_goals simp (disch := decide) only [MktKeep, keptOf, mktFrozenFields, mktAuthKeys, marketRules, MktGlobalInv,
    Market.read, r8, r16, r32, r64, rPk, and_self, imp_self, Bool.false_eq_true, ↓reduceIte]
theorem updateOracle_both (w : TypedWorld) : HandlerBoth InsRel w .updateOracle :=
  pres_of_cpiFree (fun _ => by cpi_free) fun _ _ _ _ _ ctx hRun => by
    obtain ⟨b, old, hOld, -⟩ := (oracle_effect ctx.bounds hRun).1
    obtain ⟨hOwn, size, hMag, hWrt, hv, writes⟩ := (oracle_effect ctx.bounds hRun).2 b old hOld
    have nd := b.allNonDup 0
    have hFrame := slot_dirty nd hOld size (writes.to_memStackOr.weaken fun _ => inFieldSpans_inSpan hv (by decide))
    obtain ⟨m', hm', hO, hS, -, hR⟩ := Market.readBytes_commitTx b.tx rfl hFrame nd hOld (size ▸ Nat.le_refl _) hWrt
      (ctx.funded _ hWrt _ hOld)
    have pre : mktOf old = Market.read b.tx.sPre b.mktData :=
      accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx nd (accountEq b.tx hOld ▸ Nat.le_of_eq size.symm)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id ctx.inv
    have keep := oracle_keep hv writes
    refine stepFacts_slot ctx hOld size hm' (hS.trans size) hFrame
      (dirtyOK_market hOld hm' hO hS ⟨hOwn, size, hMag⟩ ?_
      (hMk _ _ hOld ⟨hOwn, size, hMag⟩)) (fun _ => .ofEq rfl) (fun _ => .refl)
      (fun a' ha' _ => by
        cases Option.some.inj (hm'.symm.trans ha')
        exact (show mktOf m' = _ from hR) ▸ pre ▸ keep.2.1)
      fun a' ha' _ => by
        cases Option.some.inj (hm'.symm.trans ha')
        exact (show mktOf m' = _ from hR) ▸ pre ▸ keep.2.2
    · rw [show mktOf m' = _ from hR, pre]
      exact keep.1
theorem pubkeyCopy_written {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : ∃ k, t = writePubkey s dst k := by
  cases h
  exact ⟨⟨_, _, _, _⟩, rfl⟩
theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    jp () s = .ok r s' := by
  split at h
  · obtain ⟨-, h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, -, h⟩ := bind_pureM_ok hb h
    obtain ⟨-, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact h
  · exact h
theorem createMarket_birth (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        (Market.read s' (AccountView.dataPtr mkt)).adlShort = ADL_ONE ∧
        (Market.read s' (AccountView.dataPtr mkt)).insFronted = 0 ∧
        (Market.read s' (AccountView.dataPtr mkt)).maxFrontBps.toNat ≤ BPS_DEN.toNat) := by
  rw [CreateMarketDslSpec.handleCreateMarket_eq] at h
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack4 input _).pureM fun _ => PureM.pure _) h
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, fun hv => ?_⟩
  obtain ⟨⟨⟩, s1, hVal, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSpLo, hSpHi⟩ :=
    CreateMarketDslSpec.createMarketValidate_spec _ _ _ _ _ _ _ _ (by omega) hHi hVal
  obtain ⟨⟨⟩, s2, hInit, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, hFrontBnd, _, hAdlS, _, hFronted, _⟩ :=
    CreateMarketDslSpec.createMarketInit_spec _ _ _ _ _ _ _ _ hv (by omega) (Nat.le_trans hSpHi hHi) hInit
  have optPres : ∀ {off src : Ptr} {c : Prop} [Decidable c] {st1 st2 : SvmState},
      off.toNat + 32 ≤ Market.size.toNat →
      (off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff) →
      ((Market.read st1 mkt.dataPtr).adlShort = ADL_ONE ∧ (Market.read st1 mkt.dataPtr).insFronted = 0 ∧
        (Market.read st1 mkt.dataPtr).maxFrontBps.toNat ≤ BPS_DEN.toNat) →
      (if c then pubkeyCopy (mkt.dataPtr + off) src else pure ()) st1 = .ok () st2 →
      ((Market.read st2 mkt.dataPtr).adlShort = ADL_ONE ∧ (Market.read st2 mkt.dataPtr).insFronted = 0 ∧
        (Market.read st2 mkt.dataPtr).maxFrontBps.toNat ≤ BPS_DEN.toNat) := by
    intro off src c _ st1 st2 fit hb prev hOp
    split at hOp
    · have hTail : StructMemWrites mkt.dataPtr [⟨off, 32⟩] st1 st2 :=
        (PeelFrameAuto.pubkeyCopy_memStackOr (hv.field_noWrap fit).2.1 hOp).weaken fun x hx =>
          ⟨⟨off, 32⟩, List.Mem.head _, hx⟩
      rcases hb with rfl | rfl | rfl
      all_goals
        refine ⟨(StructMemWrites.readU64_of_disj hTail hv (by decide) (by decide) (by decide)).trans prev.1,
          (StructMemWrites.readU64_of_disj hTail hv (by decide) (by decide) (by decide)).trans prev.2.1, ?_⟩
        rw [show (Market.read st2 mkt.dataPtr).maxFrontBps = (Market.read st1 mkt.dataPtr).maxFrontBps from
          StructMemWrites.readU16_of_disj hTail hv (by decide) (by decide) (by decide)]
        exact prev.2.2
    · exact ((pure_ok_iff ..).mp hOp).2 ▸ prev
  dsimp only [Market.copy_rewardRecipient, Market.copy_insuranceAuth, Market.copy_bufferAuth] at h
  obtain ⟨u1, h1, h⟩ := KernelSpecs.do_if_jp_ok h
  have p1 := optPres (by decide) (Or.inl rfl) ⟨hAdlS, hFronted, hFrontBnd⟩ h1
  obtain ⟨u2, h2, h⟩ := KernelSpecs.do_if_jp_ok h
  have p2 := optPres (by decide) (Or.inr (Or.inl rfl)) p1 h2
  exact optPres (by decide) (Or.inr (Or.inr rfl)) p2 h
theorem createMarket_both (w : TypedWorld) : HandlerBoth InsRel w .createMarket :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ ctx run => by
    obtain ⟨b, _, _, hd, hm, isDex, size, magic, wd, wm, frame, dex, _, vm, born⟩ := createMarket_effect ctx.bounds run
    obtain ⟨_, _, _, _, _, _, parse, rules⟩ := createMarket_birth _ _ _ (show 400 ≤ STACK_MEM_HI.toNat by decide)
      (Nat.le_refl _) run
    obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound ctx.bounds parse
    obtain ⟨short, fronted, front⟩ := rules vm
    simp only [mktFields, Prod.mk.injEq] at born
    refine stepFacts_dexMkt ctx (b.allNonDup 0) (b.allNonDup 1) wd wm hd hm isDex size frame
      (fun _ => .ofEq rfl) (fun _ => ⟨dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩, .ofEq (by
        change DexBucketsEq _ (Dex.read _ b.dexData)
        rw [dex]
        rfl)⟩)
      (fun _ hm' _ hS hR => DirtyOK.of_lookups hm hm' (fun _ _ => hR ▸ ⟨UInt64.le_of_eq born.2.2.1,
          UInt64.le_of_eq short, front, Or.inr fronted, fun _ => fronted,
          fun r => absurd (born.2.1.symm.trans r) (by decide)⟩)
        (absurd · (not_pfl (hS.trans size))) (fun h => absurd (h.2.2.symm.trans magic) (by decide))
        (absurd · (not_retired magic))) (fun _ => .refl) (fun isM => absurd (isM.2.2.symm.trans magic) (by decide))
      fun isM => absurd (isM.2.2.symm.trans magic) (by decide)
/-- Per-opcode state, signer, and authorizing-record obligations proved by all 8 compiled simple handlers. -/
def SimpleAuth (w : TypedWorld) (o : LiveOp) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) : Prop :=
  match o with
  | .initDex => slotKey ms 1 ∈ sg
  | .createMarket => (∃ d, c.accts (slotKey ms 0) = some d ∧ IsDexAcct w.progId d) ∧
      (∃ m, c.accts (slotKey ms 1) = some m ∧ m.data.size = Market.size.toNat ∧ byteArrayReadU32 m.data 0 = 0)
  | .updateOracle => ∃ m, c.accts (slotKey ms 0) = some m ∧ IsMktAcct w.progId m ∧
      (mktOf m).oracleAuth = slotKey ms 1 ∧ slotKey ms 1 ∈ sg
  | .initPortfolio => slotKey ms 2 ∈ sg
  | .startWindDown => ∃ m, c.accts (slotKey ms 0) = some m ∧ IsMktAcct w.progId m ∧
      (mktOf m).status = STATUS_ACTIVE ∧ (mktOf m).lastOracleSlot ≤ c.slot ∧
      (mktOf m).maxStaleness < c.slot - (mktOf m).lastOracleSlot
  | .resolveMarket => (∃ d, c.accts (slotKey ms 0) = some d ∧ IsDexAcct w.progId d) ∧
      ∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧ (mktOf m).dex = slotKey ms 0 ∧
      (mktOf m).status = STATUS_WINDDOWN ∧ (mktOf m).oiLong = 0 ∧ (mktOf m).oiShort = 0 ∧
      (mktOf m).activeLegs = 0
  | .closeAccount => slotKey ms 1 ∈ sg ∧ ∃ a, c.accts (slotKey ms 0) = some a ∧ a.owner = w.progId ∧
      (a.data.size = PflOff.size.toNat ∨ a.data.size = Market.size.toNat) ∧
      (((pflOf a).magic = MAGIC_PORTFOLIO ∧ (pflOf a).owner = slotKey ms 1) ∨
       ((mktOf a).magic = MAGIC_MARKET ∧ (mktOf a).status = STATUS_RESOLVED))
  | .setPortfolioMatcher => ∃ p, c.accts (slotKey ms 0) = some p ∧ IsPflAcct w.progId p ∧
      (pflOf p).owner = slotKey ms 1 ∧ slotKey ms 1 ∈ sg
  | _ => False
theorem to_default {α : Type} {m : SolanaM α} (hm : CpiHandlerFree m)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    {a : α} {s' : SvmState} (h : m (serializeTxWithCpi c ms sg ix pid hCpi) = .ok a s') :
    m (serializeTx c ms sg ix pid) = .ok a { s' with cpiHandler := defaultCpiHandler } :=
  (by simp [serializeTxWithCpi, serializeTx] :
    { serializeTxWithCpi c ms sg ix pid hCpi with cpiHandler := defaultCpiHandler } = serializeTx c ms sg ix pid) ▸
    hm defaultCpiHandler _ s' a h
/-- On a successful serialized update, both price and funding are bounded using the old market. -/
theorem core_dispatch_funding_cap {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (op : byteArrayRead ix 0 = IxOp.updateOracle)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ old, c.accts (slotKey metas 0) = some old ∧ IsMktAcct p old ∧
      (mktOf old).oracleAuth ∈ signers ∧ (mktOf old).status = STATUS_ACTIVE ∧
      (mktOf old).lastOracleSlot < c.slot ∧ 0 < byteArrayReadU64 ix 1 ∧ byteArrayReadU64 ix 1 ≤ MAX_PRICE ∧
      OracleBudget (mktOf old) c.slot ix := by
  obtain ⟨o, code, h⟩ := routeOK bounds run
  have selected : o = .updateOracle := by
    have eq := code.symm.trans op
    revert eq
    cases o
    all_goals decide
  subst o
  have effect := oracle_effect bounds (to_default (by cpi_free : CpiHandlerFree (handleUpdateOracle ACC_MEM_LO)) h)
  obtain ⟨b, old, hOld, auth, sig, active, newer, _, _, pos, cap, price, budget⟩ := effect.1
  obtain ⟨own, size, magic, -⟩ := effect.2 b old hOld
  exact ⟨old, slotKey_eq b.tx (i := 0) ▸ hOld, ⟨own, size, magic⟩, auth ▸ sig, active, newer,
    price ▸ pos, price ▸ cap, budget⟩

/-- Every simple handler enforces its `SimpleAuth` signer & authorizing-record check on success. -/
theorem simple_auth_spec (w : TypedWorld) (o : LiveOp) (ho : isSimpleOp o = true ∨ o = .resolveMarket)
    {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (hB : AgaveTxBounds c ms sg ix) (funded : ExistingFunded c ms)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () sPost) :
    SimpleAuth w o c ms sg := by
  cases o
  case initDex =>
    obtain ⟨b, sig, -⟩ := initDex_effect hB hPol (Or.inr h22) (pre_ok (cpiFree_unpack_initDex _)) hRun
    exact show slotKey ms 1 ∈ sg from (slotKey_eq b.tx (i := 1) : slotKey ms 1 = b.adminKey).symm ▸ sig
  case createMarket =>
    obtain ⟨b, d, m, hd, hm, isDex, hSz, hUn, -⟩ := createMarket_effect hB
      (to_default (by cpi_free_loops : CpiHandlerFree (handleCreateMarket ACC_MEM_LO)) hRun)
    exact ⟨⟨d, slotKey_eq b.tx (i := 0) ▸ hd, isDex⟩, ⟨m, slotKey_eq b.tx (i := 1) ▸ hm, hSz, hUn⟩⟩
  case updateOracle =>
    have hD := to_default (by cpi_free : CpiHandlerFree (handleUpdateOracle ACC_MEM_LO)) hRun
    obtain ⟨b, old, hOld, eqK, sig, -⟩ := (oracle_effect hB hD).1
    obtain ⟨hOwn, hSz, hMag, -⟩ := (oracle_effect hB hD).2 b old hOld
    exact ⟨old, slotKey_eq b.tx (i := 0) ▸ hOld, ⟨hOwn, hSz, hMag⟩,
      slotKey_eq b.tx (i := 1) ▸ eqK, slotKey_eq b.tx (i := 1) ▸ sig⟩
  case initPortfolio =>
    obtain ⟨b, sig, -⟩ := (initPortfolio_effect hB funded
      (to_default (by cpi_free_loops : CpiHandlerFree (handleInitPortfolio ACC_MEM_LO)) hRun)).1
    exact show slotKey ms 2 ∈ sg from (slotKey_eq b.tx (i := 2) : slotKey ms 2 = b.ownerKey).symm ▸ sig
  case startWindDown =>
    obtain ⟨b, act, stale, -⟩ := (startWindDown_effect hB funded
      (to_default (by cpi_free_loops : CpiHandlerFree (handleStartWindDown ACC_MEM_LO)) hRun)).1
    change (if c.slot ≥ (mktOf b.mktAcct).lastOracleSlot then c.slot - (mktOf b.mktAcct).lastOracleSlot else 0) >
      (mktOf b.mktAcct).maxStaleness at stale
    split at stale
    · exact ⟨b.mktAcct, slotKey_eq b.tx (i := 0) ▸ b.mkt_some, ⟨b.mkt_owner, b.mkt_size, b.mkt_magic⟩,
        act, ‹_›, stale⟩
    · exact absurd (UInt64.lt_iff_toNat_lt.mp stale) (Nat.not_lt_zero _)
  case resolveMarket =>
    have hD := to_default (by cpi_free : CpiHandlerFree (handleResolveMarket ACC_MEM_LO)) hRun
    obtain ⟨b₁, d₁, m₁, hd₁, hm₁, hDex, hWd, hOl, hOs, -, -, hLegs, -⟩ := (resolveMarket_effect hB funded hD).1
    obtain ⟨b₂, d₂, m₂, hd₂, hm₂, hIsD, hIsM, -⟩ := (resolveMarket_effect hB funded hD).2
    have e0 : b₁.dexKey = b₂.dexKey := (slotKey_eq b₁.tx (i := 0)).symm.trans (slotKey_eq b₂.tx (i := 0))
    have e1 : b₁.mktKey = b₂.mktKey := (slotKey_eq b₁.tx (i := 1)).symm.trans (slotKey_eq b₂.tx (i := 1))
    cases Option.some.inj (hd₁.symm.trans (e0 ▸ hd₂))
    cases Option.some.inj (hm₁.symm.trans (e1 ▸ hm₂))
    exact ⟨⟨d₁, slotKey_eq b₁.tx (i := 0) ▸ hd₁, hIsD⟩, m₁, slotKey_eq b₁.tx (i := 1) ▸ hm₁, hIsM,
      slotKey_eq b₁.tx (i := 0) ▸ hDex, hWd, hOl, hOs, hLegs⟩
  case closeAccount =>
    obtain ⟨b, sig, _, guards, -, -, own, sz, kind, len, -, -⟩ :=
      closeAccount_effect hB (to_default (by cpi_free_loops : CpiHandlerFree (handleCloseAccount ACC_MEM_LO)) hRun)
    have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := []) (s := b.tx.sPre)
      (MemStackOr.refl _ _) b.acc_nonDup
    have hs : (b.tx.acct 0).data.size = sz.toNat := info.symm.trans (congrArg UInt64.toNat len)
    have hold : c.accts b.accKey = some (b.tx.acct 0) := AbstractVaultSpecs.present_of_data_size_pos
      (hs ▸ kind.elim (· ▸ by decide) (· ▸ by decide))
    have hG : ((pflOf (b.tx.acct 0)).magic = MAGIC_PORTFOLIO ∧ (pflOf (b.tx.acct 0)).owner = slotKey ms 1) ∨
        ((mktOf (b.tx.acct 0)).magic = MAGIC_MARKET ∧ (mktOf (b.tx.acct 0)).status = STATUS_RESOLVED) := by
      have ho : c.acctOrEmpty b.accKey = b.tx.acct 0 := by simp [Chain.acctOrEmpty, hold]
      have ha1 : b.authorityKey = slotKey ms 1 := (slotKey_eq b.tx (i := 1)).symm
      simpa only [ho, ha1, pflOf, mktOf] using guards
    exact ⟨slotKey_eq b.tx (i := 1) ▸ sig, b.tx.acct 0, slotKey_eq b.tx (i := 0) ▸ hold, own,
      kind.imp (fun h => hs.trans (congrArg UInt64.toNat h)) (fun h => hs.trans (congrArg UInt64.toNat h)), hG⟩
  case setPortfolioMatcher =>
    have hD := to_default (by cpi_free_loops : CpiHandlerFree (handleSetPortfolioMatcher ACC_MEM_LO)) hRun
    obtain ⟨b, old, hOld, eqK, sig, -⟩ := (setPortfolioMatcher_effect hB funded hD).1
    obtain ⟨old', hOld', hOwn, hSz, hMag, -⟩ := (setPortfolioMatcher_effect hB funded hD).2 b
    cases Option.some.inj (hOld.symm.trans hOld')
    exact ⟨old, slotKey_eq b.tx (i := 0) ▸ hOld, ⟨hOwn, hSz.trans (by decide), hMag⟩,
      slotKey_eq b.tx (i := 1) ▸ eqK, slotKey_eq b.tx (i := 1) ▸ sig⟩
  all_goals exact ho.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
end
end Percolator.Verify.PromiseCoreWaveHandlersSimple
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersSimple."
