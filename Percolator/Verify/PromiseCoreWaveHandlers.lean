import LeanSVM.Verify.AccountFunding
/-
  Percolator.Verify.PromiseCoreWaveHandlers — Shared kit for `#200` G1 (`WaveHandlers`) and the foreign-account
  frame of `Core.dispatch` (all 21 live opcodes). Proves `dirtyOK_market`, `dirtyOK_portfolio_upd`, `stepFacts_core`,
  `postGen_markets`, `postGen_foreign`, `commitTx_readonly_kept`, `handler_foreign_kept`,
  `core_dispatch_token_foreign_kept`, and `core_dispatch_foreign_kept`.
  Defines `keptOf`, `opKept`, `opDexOk`, `MktKept`, `StepKept`, `HandlerKept`, `MktsRel`, `DexsRel`, `StepBoth`,
  and `HandlerBoth` (used by `PromiseCoreWaveHandlersSimple`, `Vault`, `Trade`, `TradeCore`, `TradeMatcher`, `Liq`).
  Boundary: outside slots 3–5 on token-moving ops, only read-only foreign keys are framed here.
-/
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractKernelSpecsCtx

namespace Percolator.Verify.PromiseCoreWaveHandlers

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels.Specs (BufRel DexOp DexStep DexTrace DexBucketsEq DexBucketsRel)

/-! ### `StepFacts` from per-key certificates -/
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
theorem not_mkt {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ Market.size.toNat := by decide) : ¬ IsMktAcct p a := fun hm => hne (h ▸ hm.2.1)
theorem not_pfl {p : Pubkey} {a : ChainAcct} {sz : UInt64} (h : a.data.size = sz.toNat)
    (hne : sz.toNat ≠ portfolioLayout.totalSize.toNat := by decide) : ¬ IsPflAcct p a := fun hp => hne (h ▸ hp.2.1)
theorem not_retired {p : Pubkey} {a : ChainAcct} {m : UInt32} (h : byteArrayReadU32 a.data 0 = m)
    (hne : m ≠ MAGIC_CLOSED := by decide) : ¬ IsRetiredAcct p a := fun hr => hne (h ▸ hr.2.2)
/-- One present data slot rewritten in place. -/
theorem spl_eq_of_data_eq {a a' : ChainAcct} (hO : a'.owner = a.owner) (hD : a'.data = a.data) :
    (a'.isInitSplTokenV1 ↔ a.isInitSplTokenV1) ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount ∧ a'.splCloseAuthOpt = a.splCloseAuthOpt := by
  simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splDelegateOpt, ChainAcct.splAmount, ChainAcct.splCloseAuthOpt, hO, hD, and_self]
/-- The four oracle fields of a `Market`. Only opcode 4 (`UpdateOracle`) changes them. -/
def oracleF (m : Market) : UInt64 × UInt64 × UInt64 × UInt64 := (m.markPrice, m.lastOracleSlot, m.kLong, m.kShort)
/-- The oracle fields, `cumBadDebtPaid` and `buffer` of a `Market`, each present only when selected. -/
abbrev Kept : Type := Option (UInt64 × UInt64 × UInt64 × UInt64) × Option UInt64 × Option UInt64
/-- The `Market` fields selected by three flags: the oracle fields, `cumBadDebtPaid`, `buffer`. -/
def keptOf (orc bad buf : Bool) (m : Market) : Kept :=
  (if orc then some (oracleF m) else none, if bad then some m.cumBadDebtPaid else none,
    if buf then some m.buffer else none)
/-- Every account that is an initialised `pid`-owned `Market` in `c` is in `c'` either still such a `Market` with
    the same `F`, or retired or deleted only when `canRetire` is true. No DEX link is required of the market. -/
def MktKept {α : Type} (pid : Pubkey) (F : Market → α) (canRetire : Bool) (c c' : AccountDb) : Prop :=
  ∀ k, (canRetire = true → c'.accts k ≠ none) → ∀ a, c.accts k = some a → IsMktAcct pid a →
    ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct pid a' ∧ F (mktOf a') = F (mktOf a)) ∨ (canRetire = true ∧ IsRetiredAcct pid a'))
/-- `StepFacts` of a live step together with `MktKept` for `F` and `canRetire = (o == .closeAccount)`. -/
def StepKept {α : Type} (w : TypedWorld) (F : Market → α) (o : LiveOp) (c c' : AccountDb) : Prop :=
  StepFacts w (.live o) c c' ∧ MktKept w.progId F (o == .closeAccount) c c'
/-- The `Market` fields opcode `o` keeps. Opcode 4 (`UpdateOracle`) alone drops the oracle fields, opcode 13
    (`ClearDeadLeg`) drops `cumBadDebtPaid` and `buffer`, opcodes 16, 17, 24 and 25 drop `buffer`, and opcode 12
    (`Liquidate`) keeps `cumBadDebtPaid` and `buffer` exactly when its mode byte `ix[1]` is 1 (takeover). -/
def opKept (ix : ByteArray) : LiveOp → Market → Kept
  | .updateOracle => keptOf false true true
  | .liquidate => keptOf true (byteArrayRead ix 1 == 1) (byteArrayRead ix 1 == 1)
  | .clearDeadLeg => keptOf true false false
  | .resolveMarket | .claimResolved | .depositBuffer | .withdrawBuffer => keptOf true true false
  | _ => keptOf true true true
/-- `HandlerPres` with `StepFacts` strengthened to `StepKept` for the fields `opKept ix o`. -/
def HandlerKept (w : TypedWorld) (o : LiveOp) : Prop :=
  HandlerPost w o fun _ _ ix => StepKept w (opKept ix o) o
theorem HandlerKept.pres {w : TypedWorld} {o : LiveOp} (h : HandlerKept w o) : HandlerPres w o :=
  fun c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope =>
    (h c metas signers ix hCpi sPost hB hInv hPol h22 hSig run hScope).1
/-- Every account that is a `pid`-owned `Market` before and after the step has its two records related by `R`. -/
def MktsRel (R : Market → Market → Prop) (pid : Pubkey) (c c' : AccountDb) : Prop :=
  ∀ k a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct pid a → IsMktAcct pid a' → R (mktOf a) (mktOf a')
/-- `StepFacts` together with the relation `R` on every market. -/
def StepRel (R : Market → Market → Prop) (w : TypedWorld) (o : LiveOp) (c c' : AccountDb) : Prop :=
  StepFacts w (.live o) c c' ∧ MktsRel R w.progId c c'
/-- `HandlerPres` with `StepRel R` in place of `StepFacts`. -/
def HandlerRel (R : Market → Market → Prop) (w : TypedWorld) (o : LiveOp) : Prop :=
  HandlerPost w o fun _ _ _ => StepRel R w o
/-- `MktsRel R` for a reflexive `R` from a step that keeps the bytes of every key outside `D` and relates the
    market records at the keys of `D`. -/
theorem MktsRel.of_dirty {R : Market → Market → Prop} (hR : ∀ M, R M M) {pid : Pubkey} {c c' : AccountDb}
    (D : Pubkey → Prop)
    (keep : ∀ k a, ¬ D k → c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (dirty : ∀ k, D k → ∀ a a', c.accts k = some a → c'.accts k = some a' → IsMktAcct pid a → IsMktAcct pid a' →
      R (mktOf a) (mktOf a')) : MktsRel R pid c c' := by
  intro k a a' ha ha' hm hm'
  by_cases hk : D k
  · exact dirty k hk a a' ha ha' hm hm'
  · obtain ⟨a2, h2, -, data⟩ := keep k a hk ha
    cases Option.some.inj (h2.symm.trans ha')
    rw [mktOf, mktOf, data]
    exact hR _
/-- The DEX internal step kinds each non-vault opcode may execute. -/
def opDexOk (ix : ByteArray) : LiveOp → DexOp → Prop
  | .resolveMarket => (· = .sweep)
  | .claimResolved => fun k => k = .pnl ∨ k = .sweep
  | .refreshLeg => fun k => k = .pnl ∨ k = .loser
  | .clearDeadLeg => fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt
  | .trade | .tradeWithMatcher => fun k => k = .fee ∨ k = .pnl ∨ k = .loser
  | .liquidate => fun k => k = .liqFee ∨ k = .pnl ∨ k = .loser ∨ (byteArrayRead ix 1 ≠ 1 ∧ k = .badDebt)
  | _ => fun _ => False

/-- The 7 simple non-vault opcodes whose DEX bucket amounts are completely unchanged. -/
def isSimpleOp : LiveOp → Bool
  | .initDex | .createMarket | .updateOracle | .initPortfolio | .startWindDown | .closeAccount
  | .setPortfolioMatcher => true
  | _ => false

/-- Relation `Q` between the pre- and post-step records of the tracked DEX at `dexKey`. -/
def DexsRel (Q : Dex → Dex → Prop) (pid dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  ∀ d d', c.accts dexKey = some d → c'.accts dexKey = some d' →
    IsDexAcct pid d → IsDexAcct pid d' → Q (dexOf d) (dexOf d')

/-- The seven token-moving opcode bytes (deposit/withdraw collateral, insurance and buffer, plus claim reward). -/
def tokenOpCodes : List UInt8 := [6, 7, 8, 9, 21, 24, 25]

/-- These handlers write Core data or refund a closed account without handing a writable slot to a callee. -/
def DirectOp (o : LiveOp) : Prop :=
  o.code ∉ tokenOpCodes ∧ o ≠ .initDex ∧ o ≠ .liquidate ∧ o ≠ .tradeWithMatcher

/-- The market and DEX relations, frozen fields and native reserve accounting for direct writes. -/
def StepBoth {α : Type} (Q : Dex → Dex → Prop) (R : Market → Market → Prop) (w : TypedWorld)
    (F : Market → α) (o : LiveOp) (c c' : AccountDb) : Prop :=
  StepKept w F o c c' ∧ MktsRel R w.progId c c' ∧ MktsRel BufRel w.progId c c' ∧
    DexsRel Q w.progId w.dexKey c c' ∧ (DirectOp o → NativeAccounting c c')
/-- `HandlerPres` strengthened to `StepKept` (`opKept ix o`), `MktsRel R`, `MktsRel BufRel`, and `opDexOk ix o`. -/
def HandlerBoth (R : Market → Market → Prop) (w : TypedWorld) (o : LiveOp) : Prop :=
  HandlerPost w o fun _ _ ix => StepBoth (DexBucketsRel (opDexOk ix o)) R w (opKept ix o) o
theorem HandlerBoth.kept {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp} (h : HandlerBoth R w o) :
    HandlerKept w o :=
  HandlerPost.map h fun _ _ _ _ _ hb => hb.1
theorem HandlerBoth.rel {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp} (h : HandlerBoth R w o) :
    HandlerRel R w o :=
  HandlerPost.map h fun _ _ _ _ _ hb => ⟨hb.1.1, hb.2.1⟩
theorem HandlerBoth.buf {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp} (h : HandlerBoth R w o) :
    HandlerRel BufRel w o :=
  HandlerPost.map h fun _ _ _ _ _ hb => ⟨hb.1.1, hb.2.2.1⟩
theorem HandlerBoth.dex {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp} (h : HandlerBoth R w o) :
    HandlerPost w o (fun _ _ ix => DexsRel (DexBucketsRel (opDexOk ix o)) w.progId w.dexKey) :=
  HandlerPost.map h fun _ _ _ _ _ hb => hb.2.2.2.1
theorem HandlerBoth.accounting {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp}
    (h : HandlerBoth R w o) (op : DirectOp o) : HandlerPost w o (fun _ _ _ => NativeAccounting) :=
  HandlerPost.map h fun _ _ _ _ _ hb => hb.2.2.2.2 op
theorem HandlerBoth.pres {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp} (h : HandlerBoth R w o) :
    HandlerPres w o := h.kept.pres
/-- Everything `StepKept` needs about one rewritten key (market / portfolio / frozen / retired / kept clauses). -/
structure DirtyOK {α : Type} (w : TypedWorld) (F : Market → α) (canRetire : Bool) (c c' : AccountDb)
    (k : Pubkey) : Prop where
  mkt : ∀ a', c'.accts k = some a' → IsMktAcct w.progId a' → (mktOf a').dex = w.dexKey → MktGlobalInv (mktOf a')
  pfl : ∀ a', c'.accts k = some a' → IsPflAcct w.progId a' → (pflOf a').dex = w.dexKey →
    PflMmExact a' ∧ PflMarginExact a'
  fmkt : c'.accts k ≠ none →
    ∀ a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey → ∃ a', c'.accts k = some a' ∧
      ((IsMktAcct w.progId a' ∧ (mktOf a').dex = w.dexKey ∧ mktFrozenFields (mktOf a') = mktFrozenFields (mktOf a))
        ∨ IsRetiredAcct w.progId a')
  fret : c'.accts k ≠ none →
    ∀ a, c.accts k = some a → IsRetiredAcct w.progId a → ∃ a', c'.accts k = some a' ∧ IsRetiredAcct w.progId a'
  keep : (canRetire = true → c'.accts k ≠ none) →
    ∀ a, c.accts k = some a → IsMktAcct w.progId a → ∃ a', c'.accts k = some a' ∧
    ((IsMktAcct w.progId a' ∧ F (mktOf a') = F (mktOf a)) ∨ (canRetire = true ∧ IsRetiredAcct w.progId a'))
/-- Only the close opcode can delete the market itself. -/
theorem DirtyOK.deleted {α : Type} {w : TypedWorld} {F : Market → α} {c post : AccountDb}
    {k : Pubkey} (gone : post.accts k = none) : DirtyOK w F true c post k :=
  ⟨fun _ h => (nomatch gone.symm.trans h), fun _ h => (nomatch gone.symm.trans h),
    fun h => (h gone).elim, fun h => (h gone).elim, fun h => (h rfl gone).elim⟩
/-- Specialize the invariant obligations to the accounts identified by their database lookups. -/
theorem DirtyOK.of_lookups {α : Type} {w : TypedWorld} {F : Market → α} {canRetire : Bool}
    {c postDb : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (old : c.accts k = some pre) (new : postDb.accts k = some post)
    (market : IsMktAcct w.progId post → (mktOf post).dex = w.dexKey → MktGlobalInv (mktOf post))
    (portfolio : IsPflAcct w.progId post → (pflOf post).dex = w.dexKey →
      PflMmExact post ∧ PflMarginExact post)
    (frozen : IsMktAcct w.progId pre → (IsMktAcct w.progId post ∧ F (mktOf post) = F (mktOf pre) ∧
      ((mktOf pre).dex = w.dexKey →
        (mktOf post).dex = w.dexKey ∧ mktFrozenFields (mktOf post) = mktFrozenFields (mktOf pre))) ∨
      (canRetire = true ∧ IsRetiredAcct w.progId post))
    (retired : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w F canRetire c postDb k := by
  refine ⟨fun _ h => Option.some.inj (new.symm.trans h) ▸ market,
    fun _ h => Option.some.inj (new.symm.trans h) ▸ portfolio, fun _ a h hm key => ?_,
    fun _ _ h hr => ⟨post, new, retired (Option.some.inj (old.symm.trans h) ▸ hr)⟩, fun _ a h hm => ?_⟩
  all_goals cases Option.some.inj (old.symm.trans h)
  · exact ⟨post, new, (frozen hm).imp (fun x => ⟨x.1, x.2.2 key⟩) And.right⟩
  · exact ⟨post, new, (frozen hm).imp_left fun x => ⟨x.1, x.2.1⟩⟩
/-- A dirty key whose pre/post accounts are not market-sized and whose post account is not portfolio-sized. -/
theorem DirtyOK.sized {α : Type} {w : TypedWorld} {F : Market → α} {canRetire : Bool} {c c' : AccountDb} {k : Pubkey}
    {pre post : ChainAcct} (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hMktPre : pre.data.size ≠ Market.size.toNat)
    (hMktPost : post.data.size ≠ Market.size.toNat) (hPflPost : post.data.size ≠ portfolioLayout.totalSize.toNat)
    (hRet : IsRetiredAcct w.progId pre → IsRetiredAcct w.progId post) : DirtyOK w F canRetire c c' k :=
  .of_lookups hPre hPost (fun hm => (hMktPost hm.2.1).elim) (fun hp => (hPflPost hp.2.1).elim)
    (fun hm => (hMktPre hm.2.1).elim) hRet
/-- Dirty-key certificate for an untouched key whose database entry (if present) kept owner and bytes. -/
theorem DirtyOK.unchanged {α : Type} {w : TypedWorld} {F : Market → α} {canRetire : Bool}
    {c c' : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hKeep : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hKeepN : c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) :
    DirtyOK w F canRetire c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  cases hk : c.accts k with
  | none =>
    exact ⟨fun a ha hm _ => ((not_mkt (sz := 0) (hKeepN hk a ha).2) hm).elim,
      fun a ha hp _ => ((not_pfl (sz := 0) (hKeepN hk a ha).2) hp).elim, by simp [hk], by simp [hk], by simp [hk]⟩
  | some a =>
    obtain ⟨a', ha', owner, data⟩ := hKeep a hk
    have legs j : legOf a' j = legOf a j := congrArg (portfolioLayout.readSlotBytes · j) data
    exact .of_lookups hk ha' (by simpa only [IsMktAcct, mktOf, owner, data] using hMk k a hk)
      (by simpa only [IsPflAcct, PflMmExact, PflMarginExact, PflFlatZero, TypedChainComposition.legSum,
        pflOf, owner, data, legs] using hPf k a hk)
      (fun hm => .inl ⟨by simpa only [IsMktAcct, mktOf, owner, data] using hm, by simp only [mktOf, data],
        fun hd => ⟨by simpa only [mktOf, data] using hd, by simp only [mktOf, data]⟩⟩)
      fun hr => by simpa only [IsRetiredAcct, owner, data] using hr
/-- **Core**: a handler rewriting only `DirtyKeys` (with `DirtyOK`) whose DEX + vault post-state matches `hDV`
    satisfies `StepKept`: `StepFacts`, and every `Market` keeps `F` or (only on `.closeAccount`) is retired. -/
theorem stepFacts_core {α : Type} {F : Market → α} (hInv : w.Inv c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isInitSplTokenV1 →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      vA.splCloseAuthOpt = 0 → (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      vA'.splCloseAuthOpt = 0 ∧ (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    StepKept w F o c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hCls, hBack, -, -⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hCls', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hCls hBack
  have checked (k : Pubkey) : DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) k := by
    by_cases hd : DirtyKeys k
    · exact hDirty k hd
    · exact DirtyOK.unchanged hInv (hOth k · hd) (hOthN k hd)
  refine ⟨?_, fun k => (checked k).keep⟩
  unfold StepFacts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hCls', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩
/-- What `dirtyOK_market` needs of a rewritten market record `m'` with predecessor `m`, for the kept fields `F`. -/
def MktKeep {α : Type} (F : Market → α) (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧
    (MktGlobalInv m → MktGlobalInv m') ∧ F m' = F m
theorem dirtyOK_market {α : Type} {w : TypedWorld} {F : Market → α} {canRetire : Bool} {c c' : AccountDb} {k : Pubkey}
    {pre post : ChainAcct} (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size) (hIs : IsMktAcct w.progId pre)
    (hKeep : MktKeep F (mktOf post) (mktOf pre))
    (hGI : (mktOf pre).dex = w.dexKey → MktGlobalInv (mktOf pre)) : DirtyOK w F canRetire c c' k :=
  .of_lookups hPre hPost (fun _ key => hKeep.2.2.2.1 (hGI (hKeep.1 ▸ key)))
    (absurd · (not_pfl (hsz.trans hIs.2.1)))
    (fun _ => Or.inl ⟨⟨hO.trans hIs.1, hsz.trans hIs.2.1, hKeep.2.2.1.trans hIs.2.2⟩, hKeep.2.2.2.2,
      fun key => ⟨hKeep.1.trans key, hKeep.2.1⟩⟩)
    (absurd · (not_retired hIs.2.2))
/-- Portfolio state slot rewritten by a typed header update `au` keeping DEX link, `totalLockedMm`, and all legs. -/
theorem dirtyOK_portfolio_upd {α : Type} {w : TypedWorld} {F : Market → α} {canRetire : Bool} {c c' : AccountDb}
    {k : Pubkey} {pre post : ChainAcct} (hInv : w.Inv c) (hPre : c.accts k = some pre)
    (hPost : c'.accts k = some post) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO) {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm ∧
      (au p).totalMm = p.totalMm ∧ (au p).totalIm = p.totalIm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    DirtyOK w F canRetire c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk, hMm, hIm⟩ := hAu (pflOf pre)
  refine .of_lookups hPre hPost (absurd · (not_mkt (hsz.trans hSize))) (fun _ hd => ?_)
    (absurd · (not_mkt hSize)) (absurd · (not_retired hMag))
  obtain ⟨hEx, hMmEx, hImEx, hFz⟩ := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
  have hSum (f : Leg → UInt64) : TypedChainComposition.legSum f post = TypedChainComposition.legSum f pre := by
    unfold TypedChainComposition.legSum
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hEq : legOf post j = legOf pre j := hLeg j (List.mem_range.mp hj)
    rw [hEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((congrArg (fun p => p.totalLockedMm.toNat) hpf).trans (congrArg UInt64.toNat hLk)).trans
      (hEx.trans (hSum _).symm)
  · exact ((congrArg (fun p => p.totalMm.toNat) hpf).trans (congrArg UInt64.toNat hMm)).trans
      (hMmEx.trans (hSum _).symm)
  · exact ((congrArg (fun p => p.totalIm.toNat) hpf).trans (congrArg UInt64.toNat hIm)).trans
      (hImEx.trans (hSum _).symm)
  · intro j hj
    have hEq : legOf post j = legOf pre j := hLeg j hj
    rw [hEq]
    exact hFz j hj
end Commit

/-! ### Foreign-account frame -/
/-- `k` is the key of transaction slot 3, 4 or 5: the counterparty token account, the quote mint and the vault
    token account that the token-moving handlers pass to the token program. -/
def CpiSlot (metas : List TxAccMeta) (k : Pubkey) : Prop :=
  ∃ (i : Nat) (h : i < metas.length), 3 ≤ i ∧ i ≤ 5 ∧ (metas[i]'h).key = k

/-- Outside the key set `W`, every account of `c` that `pid` does not own keeps its owner and its data bytes in
    `c'`, and a key absent from `c` holds at most an ownerless empty account in `c'`. -/
def ForeignKept (pid : Pubkey) (W : Pubkey → Prop) (c c' : Chain) : Prop :=
  ∀ k, ¬ W k →
    (∀ a, c.accts k = some a → a.owner ≠ pid →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)


/-- The keys whose accounts a `Core.dispatch` transaction with instruction `ix` may change without `pid` owning
    them, as far as this file proves: writable keys, narrowed to slots 3 to 5 on the token-moving opcodes. -/
def CoreWritable (metas : List TxAccMeta) (ix : ByteArray) (k : Pubkey) : Prop :=
  metaIsWritable metas k = true ∧ (byteArrayRead ix 0 ∈ tokenOpCodes → CpiSlot metas k)

/-- The seven handlers that move quote tokens through a token-program CPI (ops 6, 7, 8, 9, 21, 24, 25). -/
def TokenOp (o : LiveOp) : Prop := o.code ∈ tokenOpCodes

section Frame
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- **Markets under a vault handler.** In the vault handlers' post-state summary every pre-existing `pid`-owned
    `Market` keeps owner and size and either keeps all its bytes or is the state account (slot 1), whose typed
    record is rewritten by the state update `au`. -/
theorem postGen_markets {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas sg ix pid 7} {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7}
    {amount : UInt64} {du : Dex → Dex} {au : α → α} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi post) {k : Pubkey}
    {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (a'.data = a.data ∨ (a = b.acct 1 ∧ codec.readBytes a'.data = au (codec.readBytes a.data))) := by
  have acct (i : Fin 7) (e : k = b.key i) : b.acct i = a := by
    rw [TxSlotBundle.acct, ← e, Chain.acctOrEmpty, hOld]
  by_cases h0 : k = b.key 0
  · have := pre.dexSize
    rw [acct 0 h0, hMkt.2.1] at this
    exact absurd this (by decide)
  by_cases h1 : k = b.key 1
  · obtain ⟨a', hc, ho, hs, hr⟩ := pg.stateCommit
    rw [acct 1 h1] at ho hs hr
    exact ⟨a', h1 ▸ hc, ho, hs, .inr ⟨(acct 1 h1).symm, hr⟩⟩
  by_cases hsd : k = b.key src ∨ k = b.key dst
  · rcases pg.tokProg with spl | t22
    · have sz := hsd.elim (fun e => acct src e ▸ (pg.spl spl).srcSize) fun e => acct dst e ▸ (pg.spl spl).dstSize
      rw [hMkt.2.1] at sz
      exact absurd sz (by decide)
    · have keep (i : Fin 7) (hi : i = src ∨ i = dst) (e : k = b.key i) :
          ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        have own : (b.acct i).owner ≠ splToken2022ProgId := by
          rw [acct i e, hMkt.1]
          exact hNe22
        exact e ▸ (pg.tok22Keep t22 i hi own).1 a (e ▸ hOld)
      obtain ⟨a', hc, ho, hd⟩ := hsd.elim (keep src (.inl rfl)) (keep dst (.inr rfl))
      exact ⟨a', hc, ho, congrArg ByteArray.size hd, .inl hd⟩
  · obtain ⟨a', hc, ho, hd⟩ := pg.others k a h0 h1 (fun e => hsd (.inl e)) (fun e => hsd (.inr e)) hOld
    exact ⟨a', hc, ho, congrArg ByteArray.size hd, .inl hd⟩

/-- A vault handler's post-state summary gives `ForeignKept` (owner and data bytes on existing foreign accounts,
    ownerless empty at most on absent keys): slots 0 and 1 are `pid`-owned, outside slots 0, 1, `src`, `dst`. -/
theorem postGen_foreign {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas sg ix pid 7}
    {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (hs : 3 ≤ src.val ∧ src.val ≤ 5) (hd : 3 ≤ dst.val ∧ dst.val ≤ 5) (pre : PreGen codec b sz magic)
    (pg : PostGen codec b src dst mint amount du au hCpi post) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) := by
  intro k hW
  have ne (i : Fin 7) (hi : 3 ≤ i.val ∧ i.val ≤ 5) : k ≠ b.key i := fun e =>
    hW ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, hi.1, hi.2, e.symm⟩
  have own {i : Fin 7} (hp : c.accts (b.key i) = some (b.acct i)) (ho : (b.acct i).owner = pid) (e : k = b.key i) :
      (∀ a, c.accts k = some a → a.owner = pid) ∧ c.accts k ≠ none := by
    subst e
    exact ⟨fun a h => Option.some.inj (hp.symm.trans h) ▸ ho, fun h => nomatch hp.symm.trans h⟩
  exact ⟨fun a hOld hOwn => pg.others k a (fun e => hOwn ((own pre.dexPresent pre.dexOwner e).1 a hOld))
      (fun e => hOwn ((own pre.stPresent pre.stOwner e).1 a hOld)) (ne src hs) (ne dst hd) hOld,
    fun hNone => pg.othersNone k (fun e => (own pre.dexPresent pre.dexOwner e).2 hNone)
      (fun e => (own pre.stPresent pre.stOwner e).2 hNone) (ne src hs) (ne dst hd) hNone⟩

/-- **Commit-level frame, all opcodes.** Weakens `commitTx_not_writable_eq` into `ForeignKept` outside the
    writable keys: owner and data bytes of foreign accounts kept, absent keys at most ownerless and empty. -/
theorem commitTx_readonly_kept (pid : Pubkey) :
    ForeignKept pid (fun k => metaIsWritable metas k = true) c (commitTx c metas sg post) := by
  intro k hW
  have e := commitTx_not_writable_eq c metas sg post ((Bool.not_eq_true _).mp hW)
  exact ⟨fun a h _ => ⟨a, e.trans h, rfl, rfl⟩, fun hn a' h => nomatch hn.symm.trans (e.symm.trans h)⟩

variable (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
variable (funds : ExitViewAuto.TransferFunds c metas)
include hB hPol hNe22 funds

/-- Token-moving handlers keep foreign accounts (`ForeignKept pid (CpiSlot metas)` outside slots 3–5). -/
theorem handler_foreign_kept (o : LiveOp) (ho : TokenOp o)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) := by
  cases o
  case depositCollateral =>
    obtain ⟨_, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case withdrawCollateral =>
    obtain ⟨_, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 funds .empty run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case depositInsurance =>
    obtain ⟨_, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg
  case withdrawInsurance =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg
  case claimReward =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg.1
  case depositBuffer =>
    obtain ⟨_, -, -, -, -, -, pre, pg⟩ := handleDepositBuffer_gen hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg
  case withdrawBuffer =>
    obtain ⟨_, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 funds run
    exact postGen_foreign (by decide) (by decide) pre pg
  all_goals exact absurd ho (by decide : ¬ _ ∈ tokenOpCodes)

/-- `Core.dispatch` foreign-account frame for `tokenOpCodes`: `ForeignKept` outside slots 3–5. -/
theorem core_dispatch_token_foreign_kept
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (hop : byteArrayRead ix 0 ∈ tokenOpCodes) :
    ForeignKept pid (CpiSlot metas) c (commitTx c metas sg post) :=
  let ⟨op, hc, hH⟩ := routeOK hB run
  handler_foreign_kept hB hPol hNe22 funds op (show op.code ∈ tokenOpCodes from hc ▸ hop) hH

/-- `Core.dispatch` foreign-account frame across all 21 opcodes (`ForeignKept pid (CoreWritable metas ix)`). -/
theorem core_dispatch_foreign_kept
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ForeignKept pid (CoreWritable metas ix) c (commitTx c metas sg post) := fun k hW => by
  by_cases wr : metaIsWritable metas k = true
  · by_cases hop : byteArrayRead ix 0 ∈ tokenOpCodes
    · exact core_dispatch_token_foreign_kept hB hPol hNe22 funds run hop k fun hk => hW ⟨wr, fun _ => hk⟩
    · exact (hW ⟨wr, fun h => (hop h).elim⟩).elim
  · exact commitTx_readonly_kept pid k wr
end Frame

/-- Bundled transaction bounds, global invariant, and existing-account funding for Core wave handlers. -/
structure CoreTxCtx (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers ix
  inv : w.Inv c
  funded : ExitViewAuto.ExistingFunded c metas

/-- Slot key at index `j` of transaction account metas (or `Pubkey.zero` when out of bounds). -/
def slotKey (ms : List TxAccMeta) (j : Nat) : Pubkey :=
  (ms[j]?).map TxAccMeta.key |>.getD Pubkey.zero

theorem slotKey_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix pid k) {i : Fin k} :
    slotKey metas i.val = b.key i := by
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  simp only [slotKey, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  rfl

end Percolator.Verify.PromiseCoreWaveHandlers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlers."
