import LeanSVM.Verify.AccountFunding
/-
Every database has a unique abstract image. The trace lift requires an invariant of that image.
The SDK deletes drained writable accounts at commit. A later initialization starts a new lifetime.
Handler summaries require successful runs within the transaction and CPI bounds in their statements.
-/
import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.AbstractWorld
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseLinkedCoreCpi

namespace Percolator.Verify.PromiseCoreCompiledBridge

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractWorld Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Guard LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Input
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers core_compiled_trace_preserves_globalInv)

/-! ## 1. `AbsRel` totality and uniqueness -/
/-- Every concrete `AccountDb` is related to exactly one `AbstractWorld`, namely `abstractOf`. -/
theorem absRel_total_unique (progId : Pubkey) (c : AccountDb) :
    ∃ w, AbsRel progId c w ∧ w = abstractOf progId c ∧ ∀ w', AbsRel progId c w' → w' = w :=
  ⟨abstractOf progId c, absRel_abstractOf progId c, rfl, fun _ h => h.unique (absRel_abstractOf progId c)⟩

/-! ## 2. Generic refinement: any compiled step relation refines its abstract image -/
/-- Canonical abstract image of a concrete step: `w` steps to `w'` when some related concrete
    states take a `CStep`. -/
def ImageStep {α β : Type} (R : α → β → Prop) (CStep : α → α → Prop) (w w' : β) : Prop :=
  ∃ c c', R c w ∧ R c' w' ∧ CStep c c'

/-- Forward simulation for ANY step relation over `AccountDb` (uses only `AbsRel` totality). -/
theorem absRel_refines_image (progId : Pubkey) (CStep : AccountDb → AccountDb → Prop) :
    RefinesStep (AbsRel progId) CStep (ImageStep (AbsRel progId) CStep) :=
  fun c c' _ hR hStep =>
    ⟨abstractOf progId c', absRel_abstractOf progId c', c, c', hR, absRel_abstractOf progId c', hStep⟩

/-- `sim_lifts_inv` for any verified step relation: an abstract invariant preserved by the image
    step holds on the abstract world of every state reached by a compiled trace. -/
theorem compiled_trace_lifts_inv {progId : Pubkey} {CStep : AccountDb → AccountDb → Prop}
    {I : AbstractWorld → Prop}
    (hPres : ∀ w w', I w → ImageStep (AbsRel progId) CStep w w' → I w')
    {c₀ cₙ : AccountDb} (hI₀ : I (abstractOf progId c₀)) (hTr : AbstractTrace CStep c₀ cₙ) :
    I (abstractOf progId cₙ) := by
  obtain ⟨wₙ, hRₙ, hIₙ⟩ :=
    sim_lifts_inv (absRel_refines_image progId CStep) hPres (absRel_abstractOf progId c₀) hI₀ hTr
  exact (absRel_abstractOf progId cₙ).unique hRₙ ▸ hIₙ

/-! ## 3. The verified Core step relation and abstract solvency -/
/-- One verified Core chain step (tick, external program, failed or live handler) taken from a
    state satisfying the canonical global invariant. -/
def CoreStep (tw : TypedWorld) (c c' : AccountDb) : Prop :=
  tw.Inv c ∧ ∃ k, TypedChainStep tw k c c'

/-- Abstract solvency: the typed DEX record conserves its five buckets, points at the world's
    vault, and the vault token balance backs the recorded `vaultBalance`. -/
def AbsSolvent (tw : TypedWorld) (w : AbstractWorld) : Prop :=
  ∃ d bal, w.dex tw.dexKey = some d ∧ DexBucketsConserved d ∧ d.vaultPda = tw.vaultKey ∧
    w.splBalances tw.vaultKey = some bal ∧ d.vaultBalance.toNat ≤ bal

/-- The concrete global invariant implies abstract solvency of any related abstract world. -/
theorem absSolvent_of_inv {tw : TypedWorld} {c : AccountDb} {w : AbstractWorld}
    (hInv : tw.Inv c) (hR : AbsRel tw.progId c w) : AbsSolvent tw w := by
  obtain ⟨dA, vA, hD, hIsD, hVp, hBk, hV, hInit, _, _, _, _, hBack, _, _⟩ := hInv
  exact ⟨dexOf dA, vA.splAmount.toNat, (hR.dexRel _ _).mpr ⟨dA, hD, hIsD, rfl⟩, hBk, hVp,
    (hR.splRel _ _).mpr ⟨vA, hV, hInit, rfl⟩, hBack⟩

/-- A labelled compiled trace from an invariant state is a trace of guarded `CoreStep`s. -/
theorem coreTrace_of_typedChainTrace {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) : AbstractTrace (CoreStep tw) c₀ cₙ := by
  induction tr with
  | refl => exact .refl _
  | step tr h ih => exact .step (ih h₀) ⟨(core_compiled_trace_preserves_globalInv tr h₀).1, _, h⟩

/-- Every `CoreStep` image preserves `AbsSolvent`. -/
theorem coreStep_image_preserves_solvency {tw : TypedWorld} {w w' : AbstractWorld}
    (hImg : ImageStep (AbsRel tw.progId) (CoreStep tw) w w') : AbsSolvent tw w' := by
  obtain ⟨c, c', _, hR', hInv, k, hStep⟩ := hImg
  exact absSolvent_of_inv (hStep.facts (core_wave_handlers tw) hInv).1 hR'

/-- **Compiled-to-abstract solvency.** Across any labelled trace of compiled Core transactions,
    external programs and clock ticks, the abstract world of the final `AccountDb` stays solvent. -/
theorem compiled_trace_abstract_solvency {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    AbsRel tw.progId cₙ (abstractOf tw.progId cₙ) ∧ AbsSolvent tw (abstractOf tw.progId cₙ) :=
  ⟨absRel_abstractOf _ _, compiled_trace_lifts_inv (fun _ _ _ h => coreStep_image_preserves_solvency h)
    (absSolvent_of_inv h₀ (absRel_abstractOf _ _)) (coreTrace_of_typedChainTrace tr h₀)⟩
open Percolator.Verify.PromiseCoreWaveHandlersSimple in
/-- Close deletes the source and pays its full balance, even when the recipient aliases the signer. -/
theorem close_reaped {c ms sg ix p t hCpi} (bounds : AgaveTxBounds c ms sg ix)
    (op : byteArrayRead ix 0 = IxOp.closeAccount)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix p hCpi) = .ok () t) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c ms sg ix p, b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      let next := commitTx c ms sg t
      next.accts b.accKey = none ∧ (next.acctOrEmpty b.destKey).lamports.toNat =
        (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat := by
  obtain ⟨o, code, h⟩ := routeOK bounds run
  cases PromiseLinkedCoreCpi.code_inj (p := .closeAccount) (code.symm.trans op)
  obtain ⟨b, sig, ne, -, effect, -⟩ := handleCloseAccount_spec bounds
    (to_default (by cpi_free_loops : CpiHandlerFree (handleCloseAccount ACC_MEM_LO)) h)
  simp only [commitTx, commitAcctsGo_with_cpi] at effect
  exact ⟨b, sig, ne, effect⟩

/-- A market keeps its original terms until deletion or retirement. A later reuse of its key
    does not extend that guarantee to a different market. -/
theorem reaped_trace_safety {w : TypedWorld} {log c c'} (tr : TypedChainTrace w log c c') (inv : w.Inv c) :
    w.Inv c' ∧ ∀ k a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
      (∃ b, c'.accts k = some b ∧ IsMktAcct w.progId b ∧ (mktOf b).dex = w.dexKey ∧
        mktFrozenFields (mktOf b) = mktFrozenFields (mktOf a)) ∨
      ∃ r ∈ log, r.post.accts k = none ∨ ∃ b, r.post.accts k = some b ∧ IsRetiredAcct w.progId b := by
  obtain ⟨final, -, frozen⟩ := core_compiled_trace_preserves_globalInv tr inv
  refine ⟨final, fun k a ha hm hd => ?_⟩
  by_cases gone : ∃ r ∈ log, r.post.accts k = none
  · obtain ⟨r, mem, absent⟩ := gone
    exact .inr ⟨r, mem, .inl absent⟩
  obtain ⟨b, hb, kept | retired⟩ := frozen.2.1 k (fun r mem h => gone ⟨r, mem, h⟩) a ha hm hd
  · exact .inl ⟨b, hb, kept⟩
  cases tr with
  | refl => exact .inl ⟨a, ha, hm, hd, rfl⟩
  | step => exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), .inr ⟨b, hb, retired⟩⟩

/-- Committed transactions from one funded ledger. The SPL-specific rules apply to
external Token instructions. Other programs get native accounting from the owner rule. -/
inductive LedgerTrace (w : TypedWorld) (initial : Chain) : List StepRec → Chain → Prop where
  | start : LedgerTrace w initial [] initial
  | idle {log c} {next : Chain} (tr : LedgerTrace w initial log c) (same : next.accts = c.accts) :
      LedgerTrace w initial (log ++ [⟨.idle, c, next⟩]) next
  | external {log c raw ext} (tr : LedgerTrace w initial log c) (ne : ext ≠ w.progId)
      (step : AgaveExternalIxStep ext w.isOffCurve (· = w.vaultKey) w.allowedSigners c raw)
      (token : ext = splTokenProgId → NativeAccounting c raw ∧
        ∀ k a, raw.accts k = some a → a.isInitSplTokenV1 → a.lamports ≠ 0) :
      LedgerTrace w initial (log ++ [⟨.idle, c, reapLedger raw⟩]) (reapLedger raw)
  | core {log c ms sg ix h post} (o : LiveOp) (tr : LedgerTrace w initial log c)
      (bounds : AgaveTxBounds c ms sg ix) (policy : CpiPolicyAgave w.progId h)
      (guard : Token2022NoOwnerEscalation w.progId h)
      (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (run : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post)
      (seed : w.VaultSeedScope o ms)
      (accounting : NativeAccounting c (commitTx c ms sg post)) :
      LedgerTrace w initial (log ++ [⟨.live o, c, commitTx c ms sg post⟩]) (commitTx c ms sg post)

/-- One induction supplies funding to every successful handler and to the final ledger. -/
theorem LedgerTrace.typed {w : TypedWorld} {log c next} (hist : LedgerTrace w c log next)
    (initial : LedgerFunds c) : LedgerFunds next ∧ TypedChainTrace w log c next := by
  induction hist with
  | start => exact ⟨initial, .refl _⟩
  | idle _ same ih =>
    refine ⟨⟨?_, ?_⟩, ih.2.step (.tick same)⟩
    · rw [same]
      exact ih.1.live
    · rw [same]
      exact ih.1.backed
  | @external _ _ _ ext _ ne step token ih =>
    have acc := if eq : ext = splTokenProgId then (token eq).1 else step.native_of_ne eq
    exact ⟨ih.1.reap acc, ih.2.step (.external ext ne (step.reap ih.1 fun eq => (token eq).2))⟩
  | core o _ bounds policy guard signed run seed accounting ih =>
    exact ⟨ih.1.commit accounting,
      ih.2.step (.live o _ _ _ _ _ _ bounds policy guard signed run ⟨ih.1.transfer _, seed⟩)⟩

open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersVault (vaultOps_accounting)
open Percolator.Verify.PromiseCoreWaveHandlersLiq (nonVault_handlerBoth)

/-- Append a direct Core transaction or a classic SPL vault transfer. The prefix supplies the
funds and custody invariant. The handler determines the effect on each native token balance. -/
theorem LedgerTrace.handler {w : TypedWorld} {log start c ms sg ix h post} {o : LiveOp}
    (tr : LedgerTrace w start log c) (initial : LedgerFunds start) (inv : w.Inv start)
    (op : DirectOp o ∨ TokenOp o ∧ slotKey ms 6 = splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (policy : CpiPolicyAgave w.progId h)
    (guard : Token2022NoOwnerEscalation w.progId h)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post)
    (seed : w.VaultSeedScope o ms) :
    LedgerTrace w start (log ++ [⟨.live o, c, commitTx c ms sg post⟩]) (commitTx c ms sg post) := by
  obtain ⟨funded, prefixTrace⟩ := tr.typed initial
  have current := (typedChainTrace_preserves_globalInv (core_wave_handlers w) prefixTrace inv).1
  have scope : w.StepScope o c ms := ⟨funded.transfer ms, seed⟩
  apply LedgerTrace.core o tr bounds policy guard signed run seed
  rcases op with direct | ⟨vault, token⟩
  · exact (nonVault_handlerBoth w o direct.1).accounting direct c ms sg ix h post
      bounds current policy guard signed run scope
  exact vaultOps_accounting w o vault c ms sg ix h post bounds current policy guard signed run scope token

/-- Account lifetime, custody and the bounty bound for committed transactions.
Initial funding suffices under the native accounting and external SPL survival rules in LedgerTrace. -/
theorem LedgerTrace.safety {w : TypedWorld} {log c next} (hist : LedgerTrace w c log next)
    (funded : LedgerFunds c) (inv : w.Inv c) :
    let tr := (hist.typed funded).2
    type_of% (reaped_trace_safety tr inv) ∧
    type_of% (typedChainTrace_vault_never_insolvent (core_wave_handlers w) tr inv) ∧
    type_of% (typedChainTrace_bounty_not_claimable (core_wave_handlers w) tr inv) := by
  intro tr
  exact ⟨reaped_trace_safety tr inv, typedChainTrace_vault_never_insolvent (core_wave_handlers w) tr inv,
    typedChainTrace_bounty_not_claimable (core_wave_handlers w) tr inv⟩

/-! ## 4. User-level summaries of the compiled handler specs -/
section Simple
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
include bounds
/-- Op 0 `handleInitDex`: the admin signed, and the genesis DEX record is tagged and conserved. -/
theorem initDex_summary (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      (Dex.read t b.dexData).magic = MAGIC_DEX ∧ Conserved (Dex.read t b.dexData) := by
  obtain ⟨b, sig, _, _, _, _, _, record, cons⟩ := handleInitDex_spec bounds run
  exact ⟨b, sig, by rw [record], cons⟩

/-- Op 4 `handleUpdateOracle`: only the market's stored oracle authority, as a signer, can move
    the mark of an ACTIVE market, and only at a strictly newer slot. -/
theorem updateOracle_summary (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (old : ChainAcct),
      c.accts b.mktKey = some old ∧ (Market.readBytes old.data).oracleAuth = b.oracleAuthKey ∧
      b.oracleAuthKey ∈ signers ∧ (Market.readBytes old.data).status = STATUS_ACTIVE ∧
      (Market.readBytes old.data).lastOracleSlot < c.slot := by
  obtain ⟨b, old, hOld, hAuth, hSig, hAct, hSlot, _⟩ := handleUpdateOracle_spec bounds run
  exact ⟨b, old, hOld, hAuth, hSig, hAct, hSlot⟩

/-- Op 11 `handleTrade` (direct trade): the accounts supplied in the two authority slots (`ownerL`, `ownerS`)
    both signed, and the two portfolio keys differ. `handleTrade_spec` does NOT export that these signers
    equal the owners stored in the portfolios, so that equality is not claimed here. -/
theorem trade_summary {post : SvmState}
    (run : handleTrade ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    ∃ b : Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix p, b.ownerLKey ∈ signers ∧
      b.ownerSKey ∈ signers ∧ b.pflLKey ≠ b.pflSKey := by
  obtain ⟨b, hL, hS, _, hNe⟩ := handleTrade_spec bounds run
  exact ⟨b, hL, hS, hNe⟩
end Simple
section Vault
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
variable (live : ExitViewAuto.TransferFunds c metas)
include hB hPol hNe22 live
/-- Op 6 `handleDepositCollateral`: the authority in slot 2 signed, the amount is positive and the
    credited portfolio is bound to the DEX in slot 0. -/
theorem depositCollateral_summary
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧ 0 < byteArrayReadU64 ix 1 ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
  obtain ⟨b, auth, pos, link, _⟩ := handleDepositCollateral_spec hB hPol hNe22 live run
  exact ⟨b, auth.signer, pos, link⟩

/-- Op 7 `handleWithdrawCollateral`: the portfolio OWNER (slot 2) signed, the amount fits in free
    capital, and initial margin is still covered after the debit. Like the deposit summary this needs
    the section hypotheses: transaction bounds, the CPI policy and `pid ≠ splToken2022ProgId`. -/
theorem withdrawCollateral_summary
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner = b.key 2 ∧
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
  obtain ⟨b, auth, _, owner, _, funded, margin, _⟩ := handleWithdrawCollateral_spec hB hPol hNe22 live run
  exact ⟨b, auth.signer, owner, funded, margin⟩
end Vault
/-- Op 12 `handleLiquidate`, read off `handleLiquidate_spec` (the one symbolic execution of the handler). Every
    state below is the output of a handler step chained from `input` and `s`: the parsed accounts, the clock
    sample `slot`, the leg index `i` found for the market, and `settled`, the state after that leg is settled
    (the mode is instruction byte 1). `trail` and `trailCnt` (cursor and count of trailing accounts) are the
    outputs of the handler's own trailing-account block `liqTrail` on the instruction's account count and mode.
    The freshness loop succeeds on `fresh`, which is `settled` plus two stack frames, so (given the portfolio
    frame and stack room) every active non-flat leg of the victim was refreshed at `slot` before any fee or
    takeover. Liquidatable: a shortfall, or portfolio equity (`sumPortfolioEqLoop`) is below portfolio
    maintenance margin (`sumPortfolioMmLoop`).
    NOT claimed: `post` is not described, and the fee cap of `handleLiquidate_spec` is left out because that
    spec pins neither `maxFee` nor the transfer states. -/
theorem liquidate_summary {input : Ptr} {s post : SvmState} (run : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed clockPost settled fresh afterFresh : SvmState) (slot i shortfall trailCnt : UInt64) (trail : Ptr),
      Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) parsed ∧
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
      Core.Kernels.findLegLoop victim.dataPtr (parsed.readU64 (mkt.dataPtr + Market.marketIdOff)) 0 clockPost =
        .ok i clockPost ∧
      Core.Kernels.settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr i slot
        ((if ix.len > 1 then parsed.readU8 (ix.ptr + 1) else 0) == 0) clockPost = .ok shortfall settled ∧
      liqTrail (parsed.readU64 input) (if ix.len > 1 then parsed.readU8 (ix.ptr + 1) else 0) tokProg
        (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) ∧
      fresh = liqFreshState settled mkt pid trail trailCnt ∧ Core.Kernels.checkAllLegsFreshLoop
        victim.dataPtr (settled.stackSp - 8 - 40) slot 0 false fresh = .ok () afterFresh ∧
      (portfolioLayout.frame victim.dataPtr → StackRoom fresh 192 → ∀ j : UInt64, j.toNat < 8 →
        (legAt fresh victim.dataPtr j).active ≠ 0 → (legAt fresh victim.dataPtr j).side ≠ SIDE_FLAT →
        (legAt fresh victim.dataPtr j).lastRefreshSlot = slot) ∧
      (0 < shortfall ∨
        ∃ totMm portEq sEq,
          Core.Kernels.sumPortfolioMmLoop victim.dataPtr 0 0 afterFresh = .ok totMm afterFresh ∧
          Core.Kernels.sumPortfolioEqLoop victim.dataPtr (settled.stackSp - 8 - 40) slot 0
            (PortfolioHeader.read settled victim.dataPtr).capital afterFresh = .ok portEq sEq ∧
          portEq < totMm) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParse, hClock, hFind, -, hSettle, hTrail, hFresh,
    -, hGuard, -⟩ := handleLiquidate_spec run
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParse, hClock, hFind, hSettle, hTrail, rfl, hFresh,
    fun hl hr => checkAllLegsFreshLoop_snapshot (locked := false) hl hr hFresh, hGuard⟩

/-! ### Token-2022 guards -/
/-- `handleInitDex` rejects every mint carrying an accounting- or ABI-breaking Token-2022 extension
    (transfer fee, transfer hook, pausable, confidential transfer, mint close authority, ...). -/
theorem initDex_rejects_token2022_accounting_extensions :
    type_of% @handleInitDex_rejects_accounting_extensions := @handleInitDex_rejects_accounting_extensions
/-- Freeze guard: without the `allowFreeze` opt-in, the collateral-mint check run by `handleInitDex`
    accepts only a mint whose freeze-authority option tag (bytes 46..50) is `None`. -/
theorem collateral_mint_freeze_guard {mint tokProg : AccountView} {decimals : UInt8}
    {e₁ e₂ e₃ e₄ : UInt64} {s s' : SvmState}
    (run : Token2022.requireCollateralMint mint tokProg decimals false e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU32 (AccountView.dataPtr mint + 46) = 0 :=
  (Token2022Specs.requireCollateralMint_ok_iff.mp run).2.2.2.2.1 rfl

/-- The default CPI handler never lets a Token-2022 invocation escalate account ownership. -/
theorem default_cpi_no_token2022_owner_escalation (progId : Pubkey) :
    Token2022NoOwnerEscalation progId defaultCpiHandler := defaultCpiHandler_token2022NoOwnerEscalation progId

/-- Delegate guard: under the global invariant the vault token account is owned by the vault PDA
    itself and carries NO delegate, so no third party can move vault funds. -/
theorem vault_owned_by_pda_no_delegate {tw : TypedWorld} {c : AccountDb} (hInv : tw.Inv c) :
    ∃ vA, c.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 := by
  obtain ⟨_, vA, _, _, _, _, hV, _, _, hOwn, hDel, _⟩ := hInv
  exact ⟨vA, hV, hOwn, hDel⟩

/-- The delegate guard survives every compiled trace. -/
theorem compiled_trace_vault_no_delegate {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    ∃ vA, cₙ.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 :=
  vault_owned_by_pda_no_delegate (core_compiled_trace_preserves_globalInv tr h₀).1

/-! ## 5. Non-vacuous witness: a concrete `AccountDb` with a typed DEX record -/
/-- Concrete program id and DEX key of the witness. -/
def witnessProg : Pubkey := ⟨1, 2, 3, 4⟩
def witnessKey : Pubkey := ⟨5, 6, 7, 8⟩
/-- A 136-byte program-owned account whose first four bytes spell the DEX magic `PDEX`. -/
def witnessDexAcct : ChainAcct :=
  ⟨witnessKey, witnessProg, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩
/-- The one-account database holding `witnessDexAcct`. -/
def witnessDb : AccountDb := WitnessAuto.mkChain 0 [witnessDexAcct]
theorem witness_isDexAcct : IsDexAcct witnessProg witnessDexAcct :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩
/-- `AbsRel` is inhabited on a concrete database, and its abstract world is not empty: the DEX map
    returns the typed record read from the account bytes. -/
theorem absRel_witness :
    AbsRel witnessProg witnessDb (abstractOf witnessProg witnessDb) ∧
    (abstractOf witnessProg witnessDb).dex witnessKey = some (dexOf witnessDexAcct) ∧
    (dexOf witnessDexAcct).magic = MAGIC_DEX :=
  ⟨absRel_abstractOf _ _, ((absRel_abstractOf _ _).dexRel _ _).mpr
    ⟨witnessDexAcct, rfl, witness_isDexAcct, rfl⟩, witness_isDexAcct.2.2⟩

private def imWitDb : AccountDb :=
  WitnessAuto.mkChain 1 [Core.Abi.openDexAcct, Core.Abi.openVaultAcct, Core.Abi.openPflAcct]

/-- Non-vacuity witness for `TypedWorld.Inv` (`TypedChainGlobalInvAt`, including `PflMmExact`,
    `PflMarginExact`, and `PflFlatZero`) with a live open-leg portfolio carrying nonzero
    `cachedIm = totalIm = 500_000 > 0`. -/
theorem globalInv_nonzero_cachedIm_witness :
    ∃ (w : TypedWorld) (c : AccountDb) (pflKey : Pubkey) (pA : ChainAcct),
      w.Inv c ∧ c.accts pflKey = some pA ∧ IsPflAcct w.progId pA ∧
      (pflOf pA).dex = w.dexKey ∧ 0 < (legOf pA 0).cachedIm ∧
      (pflOf pA).totalIm = (legOf pA 0).cachedIm ∧
      PflMmExact pA ∧ PflMarginExact pA := by
  have hPflFz : PflFlatZero Core.Abi.openPflAcct := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      have : MAX_LEGS.toNat = 8 := rfl
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hOr
      exact hOr.elim (fun h => absurd h (by decide +kernel)) (fun h => absurd h (by decide +kernel))
    all_goals exact fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hPflEx : PflMmExact Core.Abi.openPflAcct ∧ PflMarginExact Core.Abi.openPflAcct := by
    refine ⟨?_, ?_, ?_, hPflFz⟩
    · unfold PflMmExact legSum
      decide +kernel
    · unfold legSum
      decide +kernel
    · unfold legSum
      decide +kernel
  have hInv : concreteTypedWorld.Inv imWitDb := by
    refine ⟨Core.Abi.openDexAcct, Core.Abi.openVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
      by decide +kernel, ?_, rfl,
      ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · unfold DexBucketsConserved
      decide +kernel
    · intro k a ha hMkt _
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      all_goals exact absurd hMkt.2.1 (by decide +kernel)
    · intro k a ha hPfl _
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact absurd hPfl.2.1 (by decide +kernel)
      · exact absurd hPfl.2.1 (by decide +kernel)
      · exact hPflEx
  exact ⟨concreteTypedWorld, imWitDb, Core.Abi.abiWPflKey, Core.Abi.openPflAcct, hInv, rfl,
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, hPflEx.1, hPflEx.2⟩

/-! ## 6. Genesis `InitDex` establishes `w.Inv` and full end-to-end trace safety (`#245` / `#249`) -/

/-- **Compiled `InitDex` from genesis establishes `w.Inv` (`#245` / `#249`).**
    Starting from a genesis `AccountDb` `c0` having no existing markets or portfolios belonging to
    `(w.progId, w.dexKey)` and a rent-funded uninitialized `w.dexKey`, any successful compiled
    `Percolator.Core.dispatch` Op 0 (`handleInitDex`) targeting `w.dexKey` (slot 0) and
    `w.vaultKey` (slot 3) commits `c1 = commitTx c0 metas signers t` satisfying `w.Inv c1`
    (`TypedChainGlobalInvAt w.progId w.vaultKey c1 w.dexKey`, including `DexBucketsConserved`,
    classic-SPL vault ownership/mint/no-delegate/no-close-authority/solvency, `MktGlobalInv`,
    `PflMmExact`, and `PflMarginExact`). -/
theorem initDex_establishes_globalInv {w : TypedWorld} {c0 : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (bounds : AgaveTxBounds c0 metas signers ix)
    (op : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c0 metas signers ix w.progId) = .ok () t)
    (hDexKey : metas[0]?.map TxAccMeta.key = some w.dexKey)
    (hVaultKey : metas[3]?.map TxAccMeta.key = some w.vaultKey)
    (hDexFunded : (c0.acctOrEmpty w.dexKey).lamports ≠ 0)
    (hNoMkt : ∀ k a, c0.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex ≠ w.dexKey)
    (hNoPfl : ∀ k a, c0.accts k = some a → IsPflAcct w.progId a → (pflOf a).dex ≠ w.dexKey) :
    let c1 := commitTx c0 metas signers t
    w.Inv c1 ∧
    w.vaultBal c1 = 0 ∧
    (metas[2]?.map TxAccMeta.key ≠ some nativeMintPubkey →
      (c1.acctOrEmpty w.vaultKey).splAmount = 0 ∧ w.splBal c1 = 0) := by
  obtain ⟨o, code, hH⟩ := routeOK bounds run
  cases PromiseLinkedCoreCpi.code_inj (p := .initDex) (code.symm.trans op)
  obtain ⟨b, old, hOld, hOldOwn, hOldSz, _, hWrtDex, hWrtV, hVSz0, ⟨bump, dec, frz, hDexRead⟩,
    hVOwn, hVLen, hVLam, hVMint, hVSplOwn, hVBal0, hVSt, hVDel, hVClose, hFrame, hHdr0⟩ :=
    initDex_genesis_effect bounds hH
  have nd := b.allNonDup
  have hBDex : b.dexKey = w.dexKey := by
    have h0 : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) b.tx.hLen
    have hm : metas[0]? = some (metas[0]'h0) := List.getElem?_eq_getElem h0
    rw [hm, Option.map_some, Option.some.injEq] at hDexKey
    exact hDexKey
  have hBVault : b.vaultPdaKey = w.vaultKey := by
    have h3 : 3 < metas.length := Nat.lt_of_lt_of_le (by decide) b.tx.hLen
    have hm : metas[3]? = some (metas[3]'h3) := List.getElem?_eq_getElem h3
    rw [hm, Option.map_some, Option.some.injEq] at hVaultKey
    exact hVaultKey
  have hDexLive : (b.tx.acct 0).lamports ≠ 0 := by
    change (c0.acctOrEmpty b.dexKey).lamports ≠ 0
    rw [hBDex]
    exact hDexFunded
  have read : TxCommitFrame.SlotReadback b.tx t 0 :=
    (TxCommitFrame.readback_of_header ⟨nd 0, hWrtDex⟩ hDexLive hHdr0).1
  let dA : ChainAcct := (commitTx c0 metas signers t).acctOrEmpty b.dexKey
  have hDexAcct : (commitTx c0 metas signers t).accts w.dexKey = some dA := hBDex ▸ read.lookup
  have hDexOwn : dA.owner = w.progId :=
    read.owner_eq.trans ((congrArg ChainAcct.owner (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldOwn)
  have hDexSz : dA.data.size = Dex.size.toNat :=
    read.data_size_eq.trans ((congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldSz)
  have hDexStruct : dexOf dA = { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := dec, allowFreeze := frz, nextMarketId := 1,
      quoteMint := b.mintKey, vaultPda := b.vaultPdaKey } :=
    (read.readStruct (svm_codec Dex) (by
      change Dex.size.toNat ≤ (c0.acctOrEmpty b.dexKey).data.size
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
      exact Nat.le_refl _)).trans hDexRead
  have hIsDex : IsDexAcct w.progId dA := ⟨hDexOwn, hDexSz, hDexStruct ▸ rfl⟩
  have hDexVp : (dexOf dA).vaultPda = w.vaultKey := by
    rw [hDexStruct]
    exact hBVault
  have hDexCons : DexBucketsConserved (dexOf dA) := by
    unfold DexBucketsConserved
    rw [hDexStruct]
    dsimp only [zeroDex]
    rfl
  let vPost := readChainAcctFromSlot t b.vaultPdaKey (b.tx.slotPtr 3) (c0.acctOrEmpty b.vaultPdaKey).executable
  have hVCommit0 := commitTx_writable_at_slot c0 metas signers t hWrtV
    (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) rfl (b.tx.hNonDup ⟨3, by decide⟩ (nd 3))
  dsimp only at hVCommit0
  have hVLamNz : vPost.lamports ≠ 0 := by
    intro hz
    have h0 := congrArg UInt64.toNat hz
    rw [readChainAcctFromSlot_lamports] at h0
    change (t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 at h0
    omega
  have hVAcct : (commitTx c0 metas signers t).accts w.vaultKey = some vPost := by
    rw [← hBVault, hVCommit0]
    change (if (vPost.lamports == 0) = true then none else some vPost) = some vPost
    simp only [beq_false_of_ne hVLamNz, Bool.false_eq_true, ↓reduceIte]
  have hVInfo := b.tx.slot_info (nd ⟨3, by decide⟩)
  dsimp only at hVInfo
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hVD := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have hVLenN : (t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := congrArg UInt64.toNat hVLen
  have hVPostSz : vPost.data.size = 165 := (readChainAcctFromSlot_size ..).trans hVLenN
  have hVPostOwn : vPost.owner = splTokenProgId := (readChainAcctFromSlot_owner ..).trans hVOwn
  have hVPostSt : vPost.splState = 1 := by
    unfold ChainAcct.splState
    rw [readChainAcctFromSlot_byte t _ _ _ 108 (by omega)]
    exact hVSt
  have hVInit : vPost.isInitSplTokenV1 := ⟨hVPostOwn, hVPostSz, hVPostSt⟩
  have hVPostMint : vPost.splMint = (dexOf dA).quoteMint := by
    rw [hDexStruct]
    unfold ChainAcct.splMint
    rw [readChainAcctFromSlot_readPubkey t _ _ _ 0 (by omega) (by omega), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    unfold splMint SPL_TOKEN_MINT_OFF at hVMint
    rw [u64_add_0] at hVMint
    exact hVMint
  have hVPostSplOwn : vPost.splOwner = w.vaultKey := by
    unfold ChainAcct.splOwner
    rw [readChainAcctFromSlot_readPubkey t _ _ _ 32 (by omega) (by omega)]
    exact hVSplOwn.trans hBVault
  have hVPostDel : vPost.splDelegateOpt = 0 := by
    unfold ChainAcct.splDelegateOpt
    rw [readChainAcctFromSlot_readU32 t _ _ _ 72 (by omega) (by omega)]
    exact hVDel
  have hVPostClose : vPost.splCloseAuthOpt = 0 := by
    unfold ChainAcct.splCloseAuthOpt
    rw [readChainAcctFromSlot_readU32 t _ _ _ 129 (by omega) (by omega)]
    exact hVClose
  have hVBacked : (dexOf dA).vaultBalance.toNat ≤ vPost.splAmount.toNat := by
    rw [hDexStruct]
    exact Nat.zero_le _
  let W (x : Ptr) := ((b.tx.acct 1).data.size = 0 ∧
    inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∨
    inSpan b.dexData Dex.size x
  have hNoNew : ∀ k a', (commitTx c0 metas signers t).accts k = some a' →
      (IsMktAcct w.progId a' → (mktOf a').dex ≠ w.dexKey) ∧
      (IsPflAcct w.progId a' → (pflOf a').dex ≠ w.dexKey) := by
    refine commitTx_preserves_universal_acct_pred
      (fun _ a => (IsMktAcct w.progId a → (mktOf a).dex ≠ w.dexKey) ∧
        (IsPflAcct w.progId a → (pflOf a).dex ≠ w.dexKey))
      (fun _ _ _ h => h)
      (fun _ _ => ⟨fun h => absurd (h.2.1.trans rfl) (by
          change (0 : Nat) ≠ Market.size.toNat
          decide),
        fun h => absurd (h.2.1.trans rfl) (by
          change (0 : Nat) ≠ portfolioLayout.totalSize.toNat
          decide)⟩)
      c0 metas signers ix w.progId defaultCpiHandler t W bounds
      (fun k a ha => ⟨hNoMkt k a ha, hNoPfl k a ha⟩)
      (fun x hx no => hFrame x (not_or.mpr
        ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx), no⟩)) ?_
    intro k j hj hkj hnd _ ⟨x, hx, hWx⟩
    have hVSub := FrameAuto.slot_subspan (b := b.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad])
    have hDSub := FrameAuto.slot_data_span (b := b.tx) (i := 0) (nd 0)
      (Nat.le_add_right_of_le (acctFit b.tx hOld hOldSz))
    have hLSub := FrameAuto.slot_subspan (b := b.tx) (i := 1) (off := ABI.accLamportsOffset) (w := 8) (nd 1)
      (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad])
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDisjSlot {i : Fin 6} {p : Ptr} {wSz : UInt64} (hSub : FrameAuto.WithinSlot b.tx i p wSz)
        (hIn : inSpan p wSz x) (hNe : j ≠ i.val) : False := by
      have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.tx.hLen
      have hSD := serializeTx_nonDup_disj_slots c0 metas signers ix w.progId bounds hj hi hNe
        hnd (b.tx.hNonDup i (nd i))
      have hxInJ : (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j).toNat ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j).toNat + 88 +
            (c0.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat := by
        have hI := serializeTx_slot_info c0 metas signers ix w.progId bounds hj hnd
        rw [hkj] at hI
        rcases hx with hO | hL | hD
        · unfold inSpanNat at hO
          change (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j)).toNat + 32 at hO
          have := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j) (by omega)
          omega
        · unfold inSpanNat at hL
          change (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j + ABI.accDataLenOffset).toNat + 8 at hL
          have h80 : (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j + ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j).toNat + 80 := u64_add_toNat_noWrap (by omega)
          omega
        · unfold inSpanNat at hD
          have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) j) (by omega)
          omega
      have hxInI : (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) i.val).toNat ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) i.val).toNat + 88 +
            (c0.acctOrEmpty (metas[i.val]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
        have hSub1 : (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) i.val).toNat ≤ p.toNat := hSub.1
        have hSub2 := hSub.2
        unfold inSpan at hIn
        unfold FrameAuto.slotSize at hSub2
        change p.toNat + wSz.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) i.val).toNat +
          (88 + (c0.acctOrEmpty (metas[i.val]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat) at hSub2
        omega
      rcases hSD with hL | hR
      · rw [hkj] at hL
        omega
      · omega
    rcases hWx with (⟨hEmpty1, hHit1⟩ | hHit3) | hHit0
    · by_cases hEq : j = 1
      · subst hEq
        have hLen1 : t.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = 0 := by
          let s1Len := FrameAuto.slot_subspan (b := b.tx) (i := 1)
            (off := ABI.accDataLenOffset) (w := 8) (nd 1)
            (by simp [FrameAuto.slotSize, ABI.accDataLenOffset, pad])
          have hSp1 := FrameAuto.slot_spanValid s1Len (nd 1)
          have hEq1 : t.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) =
              b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) :=
            hFrame.readU64_disjoint hSp1 fun y hy hw => by
              rcases hw with (⟨_, hy1⟩ | hy3) | hy0
              · exact not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint (FrameAuto.slot_spanValid
                  (FrameAuto.slot_base_span (b := b.tx) (i := 1) (w := 88)
                    (by simp [FrameAuto.slotSize, pad])) (nd 1)) (by decide) (by decide) (by decide)) hy1 hy
              · exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint s1Len
                  hVSub (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)) hy3 hy
              · exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint s1Len
                  hDSub (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨0, by decide⟩) (nd 1) (nd 0)) hy0 hy
          have h1Info := b.tx.slot_info (nd ⟨1, by decide⟩)
          dsimp only at h1Info
          rw [hEq1, h1Info.2.2.2.2.2.2.1]
          change UInt64.ofNat (b.tx.acct 1).data.size = 0
          rw [hEmpty1]
          rfl
        have hSz1 : (readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) 1)
            (c0.acctOrEmpty k).executable).data.size = 0 := by
          rw [readChainAcctFromSlot_size]
          exact congrArg UInt64.toNat hLen1
        exact ⟨fun h => absurd (hSz1.symm.trans h.2.1) (by decide),
          fun h => absurd (hSz1.symm.trans h.2.1) (by decide)⟩
      · exact (hDisjSlot hLSub hHit1 hEq).elim
    · by_cases hEq : j = 3
      · subst hEq
        have hSz3 : (readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) 3)
            (c0.acctOrEmpty k).executable).data.size = 165 := (readChainAcctFromSlot_size ..).trans hVLenN
        exact ⟨fun h => absurd (hSz3.symm.trans h.2.1) (by decide),
          fun h => absurd (hSz3.symm.trans h.2.1) (by decide)⟩
      · exact (hDisjSlot hVSub hHit3 hEq).elim
    · by_cases hEq : j = 0
      · subst hEq
        have hLen0 : t.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat Dex.size.toNat := by
          have h0Info := b.tx.slot_info (nd ⟨0, by decide⟩)
          dsimp only at h0Info
          have h80 : (b.tx.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.tx.slotPtr 0).toNat + 80 :=
            u64_add_toNat_noWrap (by omega)
          have hEq0 : t.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) =
              b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) :=
            readU64_eq_of_memEqRange (by omega) fun y hy => (hHdr0 y (by
              unfold inSpan at hy ⊢
              have : (8 : UInt64).toNat = 8 := rfl
              have : (88 : UInt64).toNat = 88 := rfl
              omega)).symm
          rw [hEq0, h0Info.2.2.2.2.2.2.1]
          change UInt64.ofNat (c0.acctOrEmpty b.dexKey).data.size = UInt64.ofNat Dex.size.toNat
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
        have hSz0 : (readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c0 metas signers) 0)
            (c0.acctOrEmpty k).executable).data.size = Dex.size.toNat := by
          rw [readChainAcctFromSlot_size]
          change (t.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = Dex.size.toNat
          rw [hLen0]
          rfl
        exact ⟨fun h => absurd (hSz0.symm.trans h.2.1) (by decide),
          fun h => absurd (hSz0.symm.trans h.2.1) (by decide)⟩
      · exact (hDisjSlot hDSub hHit0 hEq).elim
  have hVaultBal0 : w.vaultBal (commitTx c0 metas signers t) = 0 := by
    unfold TypedWorld.vaultBal
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hDexAcct, hDexStruct]
    rfl
  have hSplAmt0 : metas[2]?.map TxAccMeta.key ≠ some nativeMintPubkey →
      ((commitTx c0 metas signers t).acctOrEmpty w.vaultKey).splAmount = 0 ∧
      w.splBal (commitTx c0 metas signers t) = 0 := by
    intro hNeNat
    have h2 : 2 < metas.length := Nat.lt_of_lt_of_le (by decide) b.tx.hLen
    have hm : metas[2]? = some (metas[2]'h2) := List.getElem?_eq_getElem h2
    have hMintNe : b.mintKey ≠ nativeMintPubkey := by
      intro hEq
      apply hNeNat
      rw [hm, Option.map_some]
      exact congrArg some hEq
    have hVAmt : vPost.splAmount = 0 := by
      unfold ChainAcct.splAmount
      rw [readChainAcctFromSlot_readU64 t _ _ _ 64 (by omega) (by omega)]
      exact hVBal0 hMintNe
    have hAmtEq : ((commitTx c0 metas signers t).acctOrEmpty w.vaultKey).splAmount = 0 := by
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hVAcct]
      exact hVAmt
    exact ⟨hAmtEq, congrArg UInt64.toNat hAmtEq⟩
  exact ⟨⟨dA, vPost, hDexAcct, hIsDex, hDexVp, hDexCons, hVAcct, hVInit, hVPostMint, hVPostSplOwn,
    hVPostDel, hVPostClose, hVBacked,
    fun k a ha hMkt hD => absurd hD ((hNoNew k a ha).1 hMkt),
    fun k a ha hPfl hD => absurd hD ((hNoNew k a ha).2 hPfl)⟩,
    hVaultBal0, hSplAmt0⟩

/-- **End-to-end genesis `InitDex` + arbitrary 21-opcode & foreign trace safety (`#245` / `#249`).**
    Starting from genesis `c0`, once compiled `Percolator.Core.dispatch` Op 0 (`handleInitDex`)
    commits `c1 = commitTx c0 metas signers t`, `w.vaultBal c1 = 0` (and `splAmount = 0` for any
    non-native SPL mint), and EVERY subsequent reachable state `cN` along ANY `TypedChainTrace`
    (all 21 Core opcodes + arbitrary foreign programs + clock ticks) preserves:
    1. `w.Inv cN` (`TypedChainGlobalInvAt`) and `TypedChainGlobalInv cN w.dexKey`,
    2. `w.FrozenAlong StepRec.post log c1 cN` (DEX mint/vault and market rules/authority keys),
    3. `PflMarginExact` & `PflMmExact` (`totalIm = Σ cachedIm`, `totalMm = Σ cachedMm`,
       `totalLockedMm = Σ lockedMm`, `PflFlatZero`) on every portfolio of `w.dexKey`,
    4. Vault solvency (`liabilities = vaultBal ≤ splBal` and cumulative delta conservation),
    5. No unauthorized vault outflow (only `{7, 9, 12, 21, 25}` can decrease `splBal`), and
    6. Bounty non-claimability (`recUnauth = 0`, exact ledger balance equation, and unconditional
       `(log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum`). -/
theorem genesis_initDex_trace_globalInv {w : TypedWorld} {c0 cN : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState} {log : List StepRec}
    (bounds : AgaveTxBounds c0 metas signers ix)
    (op : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c0 metas signers ix w.progId) = .ok () t)
    (hDexKey : metas[0]?.map TxAccMeta.key = some w.dexKey)
    (hVaultKey : metas[3]?.map TxAccMeta.key = some w.vaultKey)
    (hDexFunded : (c0.acctOrEmpty w.dexKey).lamports ≠ 0)
    (hNoMkt : ∀ k a, c0.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex ≠ w.dexKey)
    (hNoPfl : ∀ k a, c0.accts k = some a → IsPflAcct w.progId a → (pflOf a).dex ≠ w.dexKey)
    (tr : TypedChainTrace w log (commitTx c0 metas signers t) cN) :
    let c1 := commitTx c0 metas signers t
    w.Inv cN ∧
    TypedChainGlobalInv cN w.dexKey ∧
    w.FrozenAlong StepRec.post log c1 cN ∧
    w.vaultBal c1 = 0 ∧
    (metas[2]?.map TxAccMeta.key ≠ some nativeMintPubkey →
      (c1.acctOrEmpty w.vaultKey).splAmount = 0 ∧ w.splBal c1 = 0) ∧
    (∀ k a, cN.accts k = some a → IsPflAcct w.progId a → (pflOf a).dex = w.dexKey →
      (pflOf a).totalIm.toNat = legSum Leg.cachedIm a ∧
      (pflOf a).totalMm.toNat = legSum Leg.cachedMm a ∧
      (pflOf a).totalLockedMm.toNat = legSum Leg.lockedMm a ∧
      PflFlatZero a) ∧
    (∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    w.liabilities cN = w.vaultBal cN ∧
    w.vaultBal cN ≤ w.splBal cN ∧
    w.splBal c1 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c1 ∧
    w.splBal cN + (log.map w.recAuth).sum + (log.map w.recUnauth).sum = w.splBal c1 + (log.map w.recIn).sum ∧
    (log.map w.recUnauth).sum = 0 ∧
    (log.map w.recAuth).sum + w.liabilities cN ≤ (log.map w.recIn).sum := by
  obtain ⟨h1, hVb0, hSpl0⟩ :=
    initDex_establishes_globalInv bounds op run hDexKey hVaultKey hDexFunded hNoMkt hNoPfl
  obtain ⟨hInvN, hGlobN, hFrz⟩ := core_compiled_trace_preserves_globalInv tr h1
  obtain ⟨hLiab, hSolv, hDelta⟩ := typedChainTrace_vault_never_insolvent (core_wave_handlers w) tr h1
  obtain ⟨_, _, _, hTel, hUnauth, _, hBounty0⟩ :=
    typedChainTrace_bounty_not_claimable (core_wave_handlers w) tr h1
  exact ⟨hInvN, hGlobN, hFrz, hVb0, hSpl0,
    PromiseCoreWaveHandlersLiq.core_compiled_trace_pfl_margin_exact tr h1,
    PromiseCoreWaveHandlersLiq.core_compiled_trace_no_unauthorized_outflow tr h1,
    hLiab, hSolv, hDelta, hTel, hUnauth, hBounty0 hVb0⟩

/-! ### Concrete Classic-SPL Genesis Witness (`#245` / `#247`) -/

private def genAdminKey : Pubkey := Core.Abi.abiWOwnerKey
private def genMintKey : Pubkey := Core.Abi.abiWMintKey

private def genDexAcct : ChainAcct :=
  ⟨concreteTypedWorld.dexKey, concreteTypedWorld.progId,
    UInt64.ofNat (rentExemptMinBalance {} Dex.size.toNat),
    ⟨Array.replicate Dex.size.toNat 0⟩, false⟩

private def genAdminAcct : ChainAcct :=
  ⟨genAdminKey, systemProgId,
    UInt64.ofNat (rentExemptMinBalance {} 0 + rentExemptMinBalance {} 165),
    ByteArray.empty, false⟩

private def genChain : AccountDb :=
  WitnessAuto.mkChain 0 [genDexAcct, genAdminAcct, Core.Abi.abiMintAcct]

private def genMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨genAdminKey, true⟩, ⟨genMintKey, false⟩,
   ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨systemProgId, false⟩]

private def genIx : ByteArray :=
  ⟨#[0, 255, 6, 0, 240, 29, 31, 0, 0, 0, 0, 0]⟩

private def genDispatchOk : Bool :=
  match Core.dispatch ACC_MEM_LO
      (serializeTx genChain genMetas [genAdminKey] genIx concreteTypedWorld.progId) with
  | .ok () _ => true
  | .err _ _ => false

private theorem gen_dispatch_succeeds : genDispatchOk = true := by decide +kernel

private theorem gen_dispatch_exists :
    ∃ t, Core.dispatch ACC_MEM_LO
      (serializeTx genChain genMetas [genAdminKey] genIx concreteTypedWorld.progId) = .ok () t := by
  have h := gen_dispatch_succeeds
  unfold genDispatchOk at h
  cases hR : Core.dispatch ACC_MEM_LO
      (serializeTx genChain genMetas [genAdminKey] genIx concreteTypedWorld.progId) with
  | err _ _ =>
    rw [hR] at h
    cases h
  | ok u t =>
    cases u
    exact ⟨t, rfl⟩

private theorem gen_bounds : AgaveTxBounds genChain genMetas [genAdminKey] genIx := by
  unfold AgaveTxBounds
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro m hm
  simp only [genMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- **Concrete classic-SPL genesis witness for `initDex_establishes_globalInv` (`#245` / `#247`).**
    Starts from a concrete pre-genesis `AccountDb` containing only a rent-funded uninitialized
    DEX account (all-zero bytes), a system-owned admin payer, and a classic SPL Token v1 mint
    (no vault account, no markets, no portfolios), runs real compiled `Percolator.Core.dispatch`
    Op 0 (`handleInitDex`), and instantiates `initDex_establishes_globalInv` directly to inhabit
    `concreteTypedWorld.Inv c1` with `vaultBal c1 = 0` and `splAmount = 0`. -/
theorem genesis_initDex_concrete_witness :
    ∃ (c0 : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (t : SvmState),
      AgaveTxBounds c0 metas signers ix ∧
      byteArrayRead ix 0 = IxOp.initDex ∧
      Core.dispatch ACC_MEM_LO (serializeTx c0 metas signers ix concreteTypedWorld.progId) = .ok () t ∧
      c0.accts concreteTypedWorld.vaultKey = none ∧
      (∀ k a, c0.accts k = some a → IsMktAcct concreteTypedWorld.progId a →
        (mktOf a).dex ≠ concreteTypedWorld.dexKey) ∧
      (∀ k a, c0.accts k = some a → IsPflAcct concreteTypedWorld.progId a →
        (pflOf a).dex ≠ concreteTypedWorld.dexKey) ∧
      let c1 := commitTx c0 metas signers t
      concreteTypedWorld.Inv c1 ∧
      concreteTypedWorld.vaultBal c1 = 0 ∧
      (c1.acctOrEmpty concreteTypedWorld.vaultKey).splAmount = 0 ∧
      concreteTypedWorld.splBal c1 = 0 := by
  obtain ⟨t, hRun⟩ := gen_dispatch_exists
  have hNoMkt : ∀ k a, genChain.accts k = some a → IsMktAcct concreteTypedWorld.progId a →
      (mktOf a).dex ≠ concreteTypedWorld.dexKey := by
    intro k a ha hMkt
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    all_goals exact absurd hMkt.2.1 (by decide +kernel)
  have hNoPfl : ∀ k a, genChain.accts k = some a → IsPflAcct concreteTypedWorld.progId a →
      (pflOf a).dex ≠ concreteTypedWorld.dexKey := by
    intro k a ha hPfl
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    all_goals exact absurd hPfl.2.1 (by decide +kernel)
  obtain ⟨hInv, hVb0, hSpl0⟩ := initDex_establishes_globalInv (w := concreteTypedWorld)
    gen_bounds (by decide) hRun rfl rfl (by decide +kernel) hNoMkt hNoPfl
  obtain ⟨hAmt0, hBal0⟩ := hSpl0 (by decide +kernel)
  exact ⟨genChain, genMetas, [genAdminKey], genIx, t,
    gen_bounds, by decide, hRun, by decide +kernel, hNoMkt, hNoPfl, hInv, hVb0, hAmt0, hBal0⟩

end Percolator.Verify.PromiseCoreCompiledBridge

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCompiledBridge."
