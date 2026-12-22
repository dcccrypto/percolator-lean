import LeanSVM.Verify.ReceiptIndex
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.PromiseCoreCompiledBridge
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.HandlerLedger
import LeanSVM.Verify.ExitViewAuto
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd
/-
  Percolator.Verify.Promise6ProgCompiledRefinement — 6-program compiled refinement via `OpContractAuto`
  (#176 / #206 G2 / #220 Stage 1 & Stage 2). Proves (`[propext, Classical.choice, Quot.sound]`,
  0 `WaveHandlers`, ZERO `coreRebalance`, ZERO `lowerVNav`, ZERO `CoreRely` in `progAdm`, arbitrary
  `0 ≤ s.vNav ≤ s.userCash`): `CoreOpSpec`, `coreOpContract` (21/21 opcodes), `CoreOpStep`,
  `core_committed_opStep`, `core_compiled_refines_opStep`, `core_txTrace_refines_star`, `core_compiled_refines_star`,
  `percolator6_compiled_trace_safe`, `percolator6_multiProg_*`, and `compiled_6prog_refinement_witness`.
  Remaining honest boundary: `s.iReserved = 0` matches on-chain `InsuranceModule`'s cap-only queue (`c = 0`). -/
import LeanSVM.Verify.OpContractAuto
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.Promise6ProgRg
import Percolator.Verify.Promise6ProgCompanionCpi
import Percolator.Verify.Promise6ProgLinkedCpi
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreMktInsLaw
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompiledRefinement
open LeanSVM.Verify.ExitViewAuto (Funded)
open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open LeanSVM.Verify.OpContractAuto (OpContract TxPred TxStep MultiProgTxStep)
open Percolator.Core.Kernels.Specs (DexOp DexStep DexBucketsEq DexBucketsRel DexTrace)
open Percolator.Verify.AbstractWorld (AbstractTrace RefinesStep)
open Percolator.Verify PromiseCoreWaveHandlers PromiseCoreWaveHandlersSimple PromiseCoreWaveHandlersVault
  PromiseCoreWaveHandlersTrade PromiseCoreWaveHandlersTradeCore PromiseCoreWaveHandlersTradeMatcher
  PromiseCoreWaveHandlersLiq PromiseCrossProgram6 Promise6ProgRg PromiseCoreMktInsLaw
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (wChain withdrawMetas wReady op7_flat_withdraw_exists)

/-! ## 1. Per-opcode `OpContract` across all 21 Core opcodes (no catch-all) -/
/-- Admissibility for `OpContractAuto.TxStep` on `Core.dispatch` (top-level txs, `linked = []`). -/
def CoreAdm (w : TypedWorld) : TxPred := fun c ms sg ix hCpi linked => CpiPolicyAgave w.progId hCpi ∧
  Token2022NoOwnerEscalation w.progId hCpi ∧
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg ∧ w.TxVaultScope c ms sg ix hCpi ∧ linked = []
private abbrev mktKeyAuth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (f : Market → Pubkey) := ∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧
  f (mktOf m) ≠ Pubkey.zero ∧ f (mktOf m) = slotKey ms 2 ∧ slotKey ms 2 ∈ sg
/-- Explicit per-opcode authorization across all 21 live Core opcodes (zero catch-all). -/
def opAuth (w : TypedWorld) (o : LiveOp) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop := let amt := byteArrayReadU64 ix 1
  match o with
  | .initDex | .createMarket | .updateOracle | .initPortfolio | .startWindDown | .resolveMarket
  | .closeAccount | .setPortfolioMatcher => SimpleAuth w o c ms sg
  | .depositCollateral | .depositInsurance | .depositBuffer => slotKey ms 2 ∈ sg ∧ 0 < amt.toNat
  | .withdrawCollateral => (∃ p, c.accts (slotKey ms 1) = some p ∧ IsPflAcct w.progId p ∧
        (pflOf p).owner = slotKey ms 2 ∧ slotKey ms 2 ∈ sg) ∧ 0 < amt.toNat
  | .withdrawInsurance => mktKeyAuth w c ms sg Market.insuranceAuth ∧ 0 < amt.toNat
  | .withdrawBuffer => mktKeyAuth w c ms sg Market.bufferAuth ∧ 0 < amt.toNat
  | .claimReward => ∃ ca : UInt64, 0 < ca.toNat ∧ ∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧
      (mktOf m).rewardRecipient ≠ Pubkey.zero ∧ (mktOf m).rewardRecipient = slotKey ms 2 ∧
      slotKey ms 2 ∈ sg ∧ ca = if amt == 0 then (mktOf m).rewardAccrued else amt
  | .trade => TradeAuth w c ms sg
  | .tradeWithMatcher => MatcherAuth w.progId c ms sg
  | .liquidate => DmpAuth w c ms (· ≠ STATUS_RESOLVED) ∧ (byteArrayRead ix 1 = 1 → LiqMode1Auth w c ms sg)
  | .refreshLeg | .clearDeadLeg => DmpAuth w c ms (· ≠ STATUS_RESOLVED)
  | .claimResolved => DmpAuth w c ms (· = STATUS_RESOLVED)
/-- Exact per-opcode DEX bucket relation and authorizing signer across all 21 live Core opcodes. -/
def CoreBodySpec (w : TypedWorld) (o : LiveOp) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (c' : Chain) : Prop := if o.code ∈ tokenOpCodes then VaultOpSpec w o c ms sg ix c'
  else opAuth w o c ms sg ix ∧ DexsRel (if isSimpleOp o then DexBucketsEq
    else if o = .claimResolved then ClaimResolvedDexRel else if o = .liquidate then DexBucketsRel (liqDexOk ix)
    else DexBucketsRel (opDexOk ix o)) w.progId w.dexKey c c'
/-- Per-opcode post-state spec of committed `Core.dispatch` runs. -/
def CoreOpSpec (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (c' : Chain) : Prop := CoreAdm w c ms sg ix hCpi linked →
  w.Inv c → ∃ o : LiveOp, o.code = op ∧ CoreBodySpec w o c ms sg ix c' ∧ StepFacts w (.live o) c c' ∧
    c'.slot = c.slot ∧ ∀ k a a', c.accts k = some a → c'.accts k = some a' →
      AbstractInsuranceSpecs.MktInsStepLaw w.progId sg a a' ∧ AbstractInsuranceSpecs.MktBufStepLaw w.progId sg a a'
private theorem dexBucketsEq_of_false {ok : DexOp → Prop} (hf : ∀ k, ¬ ok k) {D D' : Dex}
    (h : DexBucketsRel ok D D') : DexBucketsEq D D' := let ⟨_, eq, tr⟩ := h
  (by induction tr with | refl => rfl | snoc _ s _ => exact absurd s.choose_spec.1 (hf _) : D' = _) ▸ eq
private theorem coreBodySpec_of_run (w : TypedWorld) (o : LiveOp) {c : AccountDb} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () t)
    (hScope : w.StepScope o c ms) : CoreBodySpec w o c ms sg ix (commitTx c ms sg t) := by
  by_cases ho : o.code ∈ tokenOpCodes
  · simpa only [CoreBodySpec, ho, ↓reduceIte] using
      vaultOps_spec w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope
  simp only [CoreBodySpec, ho, ↓reduceIte]
  by_cases hlq : o = .liquidate
  · subst hlq
    obtain ⟨⟨-, -, -, hLiq, -⟩, hM1, hDmp⟩ := liquidate_both_and_auth w hB hInv hPol h22 hSig hRun hScope
    exact ⟨⟨hDmp, fun eq => hM1 (beq_iff_eq.mpr eq)⟩, hLiq⟩
  have hb := (nonVault_handlerBoth w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope).2.2.2.1
  have hAuth : opAuth w o c ms sg ix := by
    cases o
    case trade =>
      exact trade_auth_spec w hB hInv hScope.funds.existing
        (TypedTradeDslBridge.handleTradeDsl_ok_imp_old hB (by rfl) hRun)
    case tradeWithMatcher => exact tradeWithMatcher_auth_spec hB hRun
    case refreshLeg =>
      exact refreshLeg_auth_spec w hB hInv hScope.funds.existing
        (TypedRefreshDslBridge.handleRefreshLegDsl_ok_imp_old hB (by rfl) (by rfl) hRun)
    case clearDeadLeg => exact clearDeadLeg_auth_spec w hB hInv hScope.funds.existing hRun
    case claimResolved => exact (claimResolved_dex_auth_spec w hB hInv hScope.funds.existing hRun).2
    case resolveMarket => exact simple_auth_spec w _ (.inr rfl) hB hScope.funds.existing hPol h22 hRun
    case liquidate => exact absurd rfl hlq
    all_goals first
      | exact absurd (by decide : _ ∈ tokenOpCodes) ho
      | exact simple_auth_spec w _ (.inl rfl) hB hScope.funds.existing hPol h22 hRun
  by_cases hs : isSimpleOp o
  · have hf : ∀ k, ¬ opDexOk ix o k := by
      cases o
      all_goals first | exact absurd hs (by decide) | exact nofun
    exact ⟨hAuth, (ite_eq_left hs).symm ▸ fun _ _ hd hd' id id' => dexBucketsEq_of_false hf (hb _ _ hd hd' id id')⟩
  · by_cases hcr : o = .claimResolved
    · subst hcr
      exact ⟨hAuth, (claimResolved_dex_auth_spec w hB hInv hScope.funds.existing hRun).1⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, hcr, hlq]
      exact ⟨hAuth, hb⟩
/-- **Per-opcode `OpContract` for `Percolator.Core.dispatch` (all 21 live opcodes, 0 `WaveHandlers` premise).** -/
def coreOpContract (w : TypedWorld) (op : UInt8) : OpContract w.progId Percolator.Core.dispatch op where
  Enabled := fun c ms sg ix hCpi linked => CoreAdm w c ms sg ix hCpi linked ∧ w.Inv c
  Spec := CoreOpSpec w op
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB hOp hRun hAdm hInv := by
    obtain ⟨hPol, h22, hSig, hScope, rfl⟩ := hAdm
    rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] at hRun
    obtain ⟨o, hCode, hH⟩ := routeOK hB hRun
    exact ⟨o, hCode.symm.trans hOp, coreBodySpec_of_run w o hB hInv hPol h22 hSig hH (hScope o t hCode hRun),
      (core_wave_handlers w).get o c ms sg ix hCpi t hB hInv hPol h22 hSig hH (hScope o t hCode hRun), rfl,
      market_post w o c ms sg ix hCpi t hB hInv hPol h22 hSig hH (hScope o t hCode hRun)⟩
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean _ := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Invalid / dead Core opcodes fail to commit (so `coreOpContract` holds vacuously). -/
theorem core_invalid_op_fails {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hBad : ∀ o : LiveOp, o.code ≠ byteArrayRead ix 0) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok () t :=
  fun hRun => (routeOK hB hRun).elim fun _ ⟨hc, _⟩ => hBad _ hc.symm
/-- Whole-trace `w.Inv` preservation across `TxStep` traces of `Core.dispatch` via `OpContract.dispatch_inv`. -/
theorem core_txTrace_inv (w : TypedWorld) {c c' : Chain}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hInv : w.Inv c) : w.Inv c' :=
  OpContract.dispatch_inv (coreOpContract w) (fun _ _ ⟨_, _, _, _, _, a, sp, _⟩ hI => (sp a hI).choose_spec.2.2.1.1)
    tr hInv

/-! ## 2. Opcode-indexed `CoreOpStep` simulation (ZERO `coreRebalance`, ZERO `lowerVNav`) -/
def progIdx : Prog → Fin 6 | .core => 0 | .vault => 1 | .insurance => 2 | .reward => 3 | .governance => 4 | _ => 5
def compiledStepOf (w : TypedWorld) (i : Fin 6) (c c' : AccountDb) : Prop :=
  ∃ p : Prog, progIdx p = i ∧ CompiledPercolator6Step w p c c'
/-- Single resolved-dust sweep step (strictly the 5 `.sweep*` constructors of `CoreStep`). -/
inductive SweepStep : W → W → Prop
  | sweepDustToIns {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      SweepStep s { s with payout := s.payout - a, insurance := s.insurance + a }
  | sweepDustToFee {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      SweepStep s { s with payout := s.payout - a, fee := s.fee + a }
  | sweepOrphanIns {s : W} (a : Nat) : 0 < a → a + s.iReserved ≤ s.insurance →
      SweepStep s { s with insurance := s.insurance - a, fee := s.fee + a }
  | sweepOrphanBufToFee {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      SweepStep s { s with buffer := s.buffer - a, fee := s.fee + a }
  | sweepOrphanBufToIns {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      SweepStep s { s with buffer := s.buffer - a, insurance := s.insurance + a }
/-- Finite trace of resolved-dust sweep steps (`SweepStep`). -/
abbrev SweepTrace := LeanSVM.Verify.Star SweepStep
/-- Single `CoreStep` (or `front` + `settlePayout` for `.pnl`, or optional `vaultTradePnl` before
    `userCash` debits) indexed by `DexOp`. -/
inductive CoreDexStep : DexOp → W → W → Prop
  | chargeFee {s : W} (a : Nat) : 0 < a → a ≤ s.userCash →
      CoreDexStep .fee s
        { s with userCash := s.userCash - a, fee := s.fee + a, vNav := min s.vNav (s.userCash - a) }
  | frontAndSettle {s : W} (f t : Nat) : 0 < f → f + s.iReserved ≤ s.insurance → f ≤ t → t ≤ s.payout + f →
      CoreDexStep .pnl s { s with insurance := s.insurance - f, payout := s.payout + f - t,
                                  insFronted := s.insFronted + f, userCash := s.userCash + t }
  | settlePayout {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      CoreDexStep .pnl s { s with payout := s.payout - a, userCash := s.userCash + a }
  | settleLoser {s : W} (r t : Nat) : 0 < r + t → r + t ≤ s.userCash →
      CoreDexStep .loser s
        { s with userCash := s.userCash - (r + t), insurance := s.insurance + r,
                 payout := s.payout + t, insFronted := s.insFronted - min r s.insFronted,
                 vNav := min s.vNav (s.userCash - (r + t)) }
  | badDebtCover {s : W} (r t : Nat) : 0 < r + t → r + t ≤ s.buffer →
      CoreDexStep .badDebt s { s with buffer := s.buffer - (r + t), insurance := s.insurance + r,
                                      payout := s.payout + t, insFronted := s.insFronted - min r s.insFronted }
  | liqFee {s : W} (a : Nat) : 0 < a → a ≤ s.userCash → a ≤ s.coreVault →
      CoreDexStep .liqFee s
        { s with coreVault := s.coreVault - a, userCash := s.userCash - a, vNav := min s.vNav (s.userCash - a) }
  | sweep {s s' : W} : SweepStep s s' → CoreDexStep .sweep s s'
/-- Finite trace of `CoreDexStep`s permitted by `ok : DexOp → Prop`. -/
abbrev CoreOpTrace (ok : DexOp → Prop) (s s' : W) : Prop :=
  LeanSVM.Verify.Star (fun a b => ∃ k, ok k ∧ CoreDexStep k a b) s s'
/-- Op 17 (`ClaimResolved`): at most one residual-only `settlePayout` (never `front`) followed by `SweepTrace`. -/
def ClaimResolvedCoreStep (s s' : W) : Prop := ∃ sm, (sm = s ∨ ∃ a : Nat, 0 < a ∧ a ≤ s.payout ∧
    sm = { s with payout := s.payout - a, userCash := s.userCash + a }) ∧ SweepTrace sm s'
private abbrev trackedOrStutter (w : TypedWorld) (ms : List TxAccMeta) (s s' : W) (P : Prop) : Prop :=
  (¬ isTrackedDex w ms ∧ s' = s) ∨ (isTrackedDex w ms ∧ P)
private abbrev vDep (w : TypedWorld) (ms : List TxAccMeta) (s s' : W) (a : Nat) (u : W) :=
  trackedOrStutter w ms s s' (0 < a ∧ s' = u)
private abbrev vWdr (w : TypedWorld) (ms : List TxAccMeta) (s s' : W) (a lo hi : Nat) (u : W) :=
  trackedOrStutter w ms s s' (0 < a ∧ a + lo ≤ hi ∧ a ≤ s.coreVault ∧ s' = u)
/-- Opcode-indexed Core abstract step: enforces `opAuth`, exact vault `CoreStep` (or stutter if untracked),
    0 steps on simple ops, `SweepTrace` on Op 16, `ClaimResolvedCoreStep` on Op 17, `CoreOpTrace (opDexOk ix o)`
    on Ops 10, 11, 13, 23, and mode-separated `CoreOpTrace (liqDexOk ix)` on Op 12. -/
def CoreOpStep (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (s s' : W) : Prop := ∃ o : LiveOp, o.code = op ∧ opAuth w o c ms sg ix ∧
  let a := (byteArrayReadU64 ix 1).toNat
  match o with
  | .depositCollateral => vDep w ms s s' a { s with coreVault := s.coreVault + a, userCash := s.userCash + a }
  | .withdrawCollateral =>
      vWdr w ms s s' a 0 s.userCash
        { s with coreVault := s.coreVault - a, userCash := s.userCash - a,
                 vNav := min s.vNav (s.userCash - a) }
  | .depositInsurance => vDep w ms s s' a { s with coreVault := s.coreVault + a, insurance := s.insurance + a }
  | .withdrawInsurance =>
      vWdr w ms s s' a s.iReserved s.insurance { s with coreVault := s.coreVault - a, insurance := s.insurance - a }
  | .depositBuffer => vDep w ms s s' a { s with coreVault := s.coreVault + a, buffer := s.buffer + a }
  | .withdrawBuffer => vWdr w ms s s' a 0 s.buffer { s with coreVault := s.coreVault - a, buffer := s.buffer - a }
  | .claimReward => trackedOrStutter w ms s s' (∃ (m : ChainAcct) (ca : UInt64), c.accts (slotKey ms 1) = some m ∧
      ca = (if byteArrayReadU64 ix 1 == 0 then (mktOf m).rewardAccrued else byteArrayReadU64 ix 1) ∧ 0 < ca.toNat ∧
      ca.toNat ≤ s.fee ∧ ca.toNat ≤ s.coreVault ∧
      s' = { s with coreVault := s.coreVault - ca.toNat, fee := s.fee - ca.toNat })
  | .initDex | .createMarket | .updateOracle | .initPortfolio | .startWindDown | .closeAccount
  | .setPortfolioMatcher => s' = s
  | .resolveMarket => SweepTrace s s'
  | .claimResolved => ClaimResolvedCoreStep s s'
  | .refreshLeg | .clearDeadLeg | .trade | .tradeWithMatcher => CoreOpTrace (opDexOk ix o) s s'
  | .liquidate => CoreOpTrace (liqDexOk ix) s s'
theorem SweepStep.toCore {s s' : W} : SweepStep s s' → CoreStep s s'
  | .sweepDustToIns _ h1 h2 => .sweepDustToIns _ h1 h2
  | .sweepDustToFee _ h1 h2 => .sweepDustToFee _ h1 h2
  | .sweepOrphanIns _ h1 h2 => .sweepOrphanIns _ h1 h2
  | .sweepOrphanBufToFee _ h1 h2 => .sweepOrphanBufToFee _ h1 h2
  | .sweepOrphanBufToIns _ h1 h2 => .sweepOrphanBufToIns _ h1 h2
theorem SweepTrace.toStar {cap : Nat} {s s' : W} : SweepTrace s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | .refl _ => .refl _ | .snoc h' st => .snoc (SweepTrace.toStar h') st.toCore
private theorem withNavAdjust {cap : Nat} {s s' : W} (a : Nat) (hla : a ≤ s.userCash)
    (hStep : ∀ sm : W, sm = { s with vNav := min s.vNav (s.userCash - a) } →
      a + sm.vNav ≤ sm.userCash → CoreStep sm s') :
    LeanSVM.Verify.Star (stepOf cap 0) s s' := by
  let nav := min s.vNav (s.userCash - a)
  let sm : W := { s with vNav := nav }
  have hLe : a + sm.vNav ≤ sm.userCash := by
    change a + min s.vNav (s.userCash - a) ≤ s.userCash
    omega
  by_cases hEq : nav = s.vNav
  · have hSm : sm = s := by
      cases s
      simp only [sm, hEq]
    exact .snoc (.refl _) (hSm ▸ hStep sm rfl hLe)
  · exact .snoc (.snoc (.refl _) (.vaultTradePnl nav hEq (by omega))) (hStep sm rfl hLe)
theorem CoreDexStep.toStar {cap : Nat} : ∀ {k s s'}, CoreDexStep k s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | _, _, _, .chargeFee a h1 h2 =>
      withNavAdjust a h2 fun _ hSm hLe => hSm ▸ .chargeFee a h1 (hSm ▸ hLe)
  | _, _, _, .frontAndSettle f t h1 h2 h3 h4 =>
      .snoc (.snoc (.refl _) (.front f h1 h2)) (.settlePayout t (Nat.lt_of_lt_of_le h1 h3) h4)
  | _, _, _, .settlePayout a h1 h2 => .snoc (.refl _) (.settlePayout a h1 h2)
  | _, _, _, .settleLoser r t h1 h2 =>
      withNavAdjust (r + t) h2 fun _ hSm hLe => hSm ▸ .settleLoser r t h1 (hSm ▸ hLe)
  | _, _, _, .badDebtCover r t h1 h2 => .snoc (.refl _) (.badDebtCover r t h1 h2)
  | _, _, _, .liqFee a h1 h2 h3 =>
      withNavAdjust a h2 fun _ hSm hLe => hSm ▸ .liqFee a h1 (hSm ▸ hLe) h3
  | _, _, _, .sweep hs => .snoc (.refl _) hs.toCore
theorem CoreOpTrace.toStar {cap : Nat} {ok : DexOp → Prop} {s s' : W} :
    CoreOpTrace ok s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | .refl _ => .refl _ | .snoc h' st => (CoreOpTrace.toStar h').trans st.choose_spec.2.toStar
theorem ClaimResolvedCoreStep.toStar {cap : Nat} {s s' : W} :
    ClaimResolvedCoreStep s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | ⟨_, .inl rfl, hSw⟩ => hSw.toStar
  | ⟨_, .inr ⟨_, hp, hl, rfl⟩, hSw⟩ =>
    ((.snoc (.refl _) (.settlePayout _ hp hl) : LeanSVM.Verify.Star (stepOf cap 0) _ _)).trans hSw.toStar
/-- Every opcode-indexed `CoreOpStep` lifts to `Star (stepOf cap 0)`. -/
theorem CoreOpStep.toStar {w : TypedWorld} {op : UInt8} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {s s' : W} (cap : Nat) (h : CoreOpStep w op c ms sg ix s s') :
    LeanSVM.Verify.Star (stepOf cap 0) s s' := by
  obtain ⟨o, -, -, hBody⟩ := h
  let el {P : Prop} (f : P → CoreStep s s') (hb : trackedOrStutter w ms s s' P) :
      LeanSVM.Verify.Star (stepOf cap 0) s s' := hb.elim (·.2 ▸ .refl _) fun ⟨_, hp⟩ => .snoc (.refl _) (f hp)
  cases o
  case depositCollateral => exact el (fun ⟨hp, e⟩ => e ▸ .userDeposit _ hp) hBody
  case withdrawCollateral =>
    exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, hl, hv, e⟩ =>
      e ▸ withNavAdjust _ (by omega) fun _ hSm hLe => hSm ▸ .userWithdraw _ hp (hSm ▸ hLe) hv
  case depositInsurance => exact el (fun ⟨hp, e⟩ => e ▸ .insDeposit _ hp) hBody
  case withdrawInsurance => exact el (fun ⟨hp, hl, hv, e⟩ => e ▸ .insWithdraw _ hp hl hv) hBody
  case depositBuffer => exact el (fun ⟨hp, e⟩ => e ▸ .depositBuffer _ hp) hBody
  case withdrawBuffer => exact el (fun ⟨hp, hl, hv, e⟩ => e ▸ .withdrawBuffer _ hp hl hv) hBody
  case claimReward => exact el (fun ⟨_, _, _, _, hp, hl, hv, e⟩ => e ▸ .claimReward _ hp hl hv) hBody
  case resolveMarket | claimResolved | refreshLeg | clearDeadLeg | trade | tradeWithMatcher | liquidate =>
    exact hBody.toStar
  all_goals exact hBody ▸ .refl _
/-- Representation of the Core buckets. `vNav` is unconstrained up to `s.userCash`
    (adjusted via `CoreStep.vaultTradePnl` when `userCash` debits cross `vNav`), while `reservedZero`
    matches on-chain `InsuranceModule`'s cap-only queue (`c = 0`). -/
structure DexMatch (d : Dex) (s : W) : Prop where
  coreVaultEq : s.coreVault = d.vaultBalance.toNat
  userCashEq : s.userCash = d.totalCapital.toNat
  insuranceEq : s.insurance = d.totalInsurance.toNat
  bufferEq : s.buffer = d.totalBuffer.toNat
  payoutEq : s.payout = d.totalResidual.toNat
  feeEq : s.fee = d.totalRewards.toNat
  reservedZero : s.iReserved = 0
  vNavLe : s.vNav ≤ s.userCash
structure Percolator6ChainRel (w : TypedWorld) (c : AccountDb) (s : W) : Prop
    extends DexMatch (dexOf (c.acctOrEmpty w.dexKey)) s where
  inv : w.Inv c
  slotEq : s.slot = c.slot.toNat
theorem Percolator6ChainRel.coreVault_le_splBal {w : TypedWorld} {c : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) : s.coreVault ≤ w.splBal c :=
  hR.coreVaultEq ▸ (TypedWorld.inv_ledger hR.inv).2
private abbrev addN := @MathAuto.toNat_add_eq
private abbrev subNN := @MathAuto.toNat_sub_eq
private theorem leN {a b : UInt64} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
private theorem subN {a b : UInt64} (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := subNN (leN h)
private theorem addR {x : Nat} {a b : UInt64} (hx : x = a.toNat) (hn : a.toNat + b.toNat < 2 ^ 64) :
    x + b.toNat = (a + b).toNat := hx ▸ (addN hn).symm
private theorem subR {x : Nat} {a b : UInt64} (hx : x = a.toNat) (hle : b ≤ a) : x - b.toNat = (a - b).toNat :=
  hx ▸ (subN hle).symm
private theorem subRN {x : Nat} {a b : UInt64} (hx : x = a.toNat) (hle : b.toNat ≤ a.toNat) :
    x - b.toNat = (a - b).toNat := hx ▸ (subNN hle).symm
private theorem dexStep_coreDexStep {k : DexOp} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hStep : DexStep k d d') : ∃ s', CoreDexStep k s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨hV, hU, hI, hB, hP, hF, hRes, hNav⟩ := id hM
  cases hStep with
  | chargeFee f hp hl hnw => exact ⟨_, .chargeFee f.toNat hp (hU.symm ▸ leN hl),
      ⟨hV, subR hU hl, hI, hB, hP, addR hF hnw, hRes, Nat.min_le_right _ _⟩, hSlot⟩
  | realizePnl fromR fromIns hp hr hi hnw =>
    have hLr := leN hr
    have hLi := leN hi
    have hSum : (fromR + fromIns).toNat = fromR.toNat + fromIns.toNat := addN (by omega)
    have hUC := (addN (Nat.lt_of_le_of_lt (by omega : _ ≤ d.totalCapital.toNat + (fromR + fromIns).toNat)
      (by omega : d.totalCapital.toNat + (fromR + fromIns).toNat < 2 ^ 64))).trans
      (congrArg (d.totalCapital.toNat + ·) hSum)
    by_cases hPos : 0 < fromIns.toNat
    · exact ⟨_, .frontAndSettle fromIns.toNat (fromR.toNat + fromIns.toNat) hPos (by omega) (by omega) (by omega),
        ⟨hV, by rw [hUC, hU], subR hI hi, hB, by
          dsimp only
          rw [subN hr, hP]
          omega, hF, hRes, Nat.le_trans hNav (Nat.le_add_right _ _)⟩, hSlot⟩
    · exact ⟨_, .settlePayout fromR.toNat (by omega) (by omega), ⟨hV, by rw [hUC, hU, (by omega : fromIns.toNat = 0),
        Nat.add_zero], by rw [subN hi, hI, (by omega : fromIns.toNat = 0), Nat.sub_zero], hB,
        subR hP hr, hF, hRes, Nat.le_trans hNav (Nat.le_add_right _ _)⟩, hSlot⟩
  | settleLoser rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalCapital.toNat_lt)
    exact ⟨_, .settleLoser rep.toNat toR.toNat hp (by omega),
      ⟨hV, by rw [hU, subN (UInt64.le_iff_toNat_le.mpr (hS'.symm ▸ hl)), hS'],
      addR hI hIn, hB, addR hP hRn, hF, hRes, Nat.min_le_right _ _⟩, hSlot⟩
  | badDebtCover rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalBuffer.toNat_lt)
    exact ⟨_, .badDebtCover rep.toNat toR.toNat hp (hB ▸ hl), ⟨hV, hU, addR hI hIn,
      by rw [hB, subN (UInt64.le_iff_toNat_le.mpr (hS'.symm ▸ hl)), hS'], addR hP hRn, hF, hRes, hNav⟩, hSlot⟩
  | liqFee f hp hc hv => exact ⟨_, .liqFee f.toNat hp (hU.symm ▸ leN hc) (hV ▸ leN hv),
      ⟨subR hV hv, subR hU hc, hI, hB, hP, hF, hRes, Nat.min_le_right _ _⟩, hSlot⟩
  | sweepDustToIns a hp hr hi => exact ⟨_, .sweep (.sweepDustToIns _ hp (hP ▸ leN hr)),
      ⟨hV, hU, addR hI hi, hB, subR hP hr, hF, hRes, hNav⟩, hSlot⟩
  | sweepDustToFee a hp hr hf => exact ⟨_, .sweep (.sweepDustToFee _ hp (hP ▸ leN hr)),
      ⟨hV, hU, hI, hB, subR hP hr, addR hF hf, hRes, hNav⟩, hSlot⟩
  | sweepOrphanIns a hp hi hf => exact ⟨_, .sweep (.sweepOrphanIns _ hp (hI ▸ hRes ▸ leN hi)),
      ⟨hV, hU, subR hI hi, hB, hP, addR hF hf, hRes, hNav⟩, hSlot⟩
  | sweepOrphanBufToFee a hp hb hf => exact ⟨_, .sweep (.sweepOrphanBufToFee _ hp (hB ▸ leN hb)),
      ⟨hV, hU, hI, subR hB hb, hP, addR hF hf, hRes, hNav⟩, hSlot⟩
  | sweepOrphanBufToIns a hp hb hi => exact ⟨_, .sweep (.sweepOrphanBufToIns _ hp (hB ▸ leN hb)),
      ⟨hV, hU, addR hI hi, subR hB hb, hP, hF, hRes, hNav⟩, hSlot⟩
private theorem dexMatch_eq {d dm : Dex} {s : W} (hEq : DexBucketsEq d dm) (hM : DexMatch d s) : DexMatch dm s := by
  obtain ⟨eV, eU, eI, eB, eP, eF⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [DexBucketsEq, Prod.mk.injEq] using hEq
  exact ⟨eV ▸ hM.coreVaultEq, eU ▸ hM.userCashEq, eI ▸ hM.insuranceEq, eB ▸ hM.bufferEq,
    eP ▸ hM.payoutEq, eF ▸ hM.feeEq, hM.reservedZero, hM.vNavLe⟩
private theorem dexTrace_opTrace {ok : DexOp → Prop} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) : DexTrace ok d d' → ∃ s', CoreOpTrace ok s s' ∧ DexMatch d' s' ∧ s'.slot = slot
  | .refl _ => ⟨s, .refl s, hM, hSlot⟩
  | .snoc h' hSt =>
    let ⟨_, tr₁, hm₁, sl₁⟩ := dexTrace_opTrace hSlot hM h'
    let ⟨s₂, st₂, hm₂, sl₂⟩ := dexStep_coreDexStep sl₁ hm₁ hSt.choose_spec.2
    ⟨s₂, .snoc tr₁ ⟨_, hSt.choose_spec.1, st₂⟩, hm₂, sl₂⟩
private theorem coreOpTrace_sweep {s s' : W} : CoreOpTrace (· = .sweep) s s' → SweepTrace s s'
  | .refl _ => .refl _ | .snoc h' ⟨_, rfl, .sweep hs⟩ => .snoc (coreOpTrace_sweep h') hs
private theorem claimResolved_coreStep {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hRel : ClaimResolvedDexRel d d') :
    ∃ s', ClaimResolvedCoreStep s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨dm, eq, tr | ⟨pay, hp, hr, hc, tr⟩⟩ := hRel
  · obtain ⟨s', hTr, hM', hSl⟩ := dexTrace_opTrace hSlot (dexMatch_eq eq hM) tr
    exact ⟨s', ⟨s, .inl rfl, coreOpTrace_sweep hTr⟩, hM', hSl⟩
  · have hM0 := dexMatch_eq eq hM
    let sm : W := { s with payout := s.payout - pay.toNat, userCash := s.userCash + pay.toNat }
    have hMm : DexMatch { dm with totalCapital := dm.totalCapital + pay, totalResidual := dm.totalResidual - pay } sm :=
      ⟨hM0.coreVaultEq, addR hM0.userCashEq hc, hM0.insuranceEq, hM0.bufferEq, subR hM0.payoutEq hr,
        hM0.feeEq, hM0.reservedZero, Nat.le_trans hM0.vNavLe (Nat.le_add_right _ _)⟩
    obtain ⟨s', hTr, hM', hSl⟩ := dexTrace_opTrace (s := sm) hSlot hMm tr
    exact ⟨s', ⟨sm, .inr ⟨pay.toNat, hp, hM0.payoutEq ▸ leN hr, rfl⟩, coreOpTrace_sweep hTr⟩, hM', hSl⟩
/-- Real per-opcode simulation of committed `Core.dispatch` runs by opcode-indexed `CoreOpStep` (ZERO `coreRebalance`,
    ZERO `lowerVNav`). -/
theorem core_committed_opStep (w : TypedWorld) (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (y : Chain) (s : W)
    (hAdm : CoreAdm w x ms sg ix hCpi linked) (hR : Percolator6ChainRel w x s)
    (hSp : CoreOpSpec w (byteArrayRead ix 0) x ms sg ix hCpi linked y) :
    ∃ s', Percolator6ChainRel w y s' ∧ CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s' := by
  obtain ⟨o, hCode, hBody, ⟨hInv', -⟩, hSlot', -⟩ := hSp hAdm hR.inv
  have hCon := (TypedWorld.inv_ledger hR.inv).1
  dsimp only [TypedWorld.liabilities, TypedWorld.vaultBal] at hCon
  have hM := hR.toDexMatch
  have hSl : s.slot = y.slot.toNat := hR.slotEq.trans (congrArg UInt64.toNat hSlot'.symm)
  obtain ⟨d0, -, hD0, hIs0, -⟩ := id hR.inv
  obtain ⟨d1, -, hD1, hIs1, -⟩ := id hInv'
  let pack {s' : W} (hOp : CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s')
      (m : DexMatch (dexOf (y.acctOrEmpty w.dexKey)) s') (sl' : s'.slot = y.slot.toNat) :
      ∃ s', Percolator6ChainRel w y s' ∧ CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s' := ⟨s',
    ⟨m, hInv', sl'⟩, hOp⟩
  let dexRel {Q : Dex → Dex → Prop} (h : DexsRel Q w.progId w.dexKey x y) : Q (dexOf (x.acctOrEmpty w.dexKey))
      (dexOf (y.acctOrEmpty w.dexKey)) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hD0 ▸ AgaveAuto.acctOrEmpty_eq_of_lookup hD1 ▸ h d0 d1 hD0 hD1 hIs0 hIs1
  by_cases ho : o.code ∈ tokenOpCodes
  · simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
    obtain ⟨hV, hU, hI, hB, hP, hF, hRes, hNav⟩ := id hM
    let vStep {dNew : Dex} {B : Prop} {P : W → Prop} {sNew : W}
        (h : (¬ isTrackedDex w ms ∧ dexOf (y.acctOrEmpty w.dexKey) = dexOf (x.acctOrEmpty w.dexKey)) ∨
          (isTrackedDex w ms ∧ B ∧ dexOf (y.acctOrEmpty w.dexKey) = dNew))
        (mk : ∀ {s'}, trackedOrStutter w ms s s' (P s') → CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s')
        (hp : B → P sNew ∧ DexMatch dNew sNew) (hSlN : sNew.slot = s.slot := by rfl) :=
      h.elim (fun ⟨nt, eq⟩ => pack (mk (s' := s) (.inl ⟨nt, rfl⟩)) (eq ▸ hM) hSl) fun ⟨trk, hb, eq⟩ =>
        let ⟨p, m⟩ := hp hb
        pack (mk (s' := sNew) (.inr ⟨trk, p⟩)) (eq.symm ▸ m) (hSlN.trans hSl)
    let vW {dNew : Dex} {B1 B2 : Prop} {P : W → Prop} {sNew : W}
        (h : (¬ isTrackedDex w ms ∧ dexOf (y.acctOrEmpty w.dexKey) = dexOf (x.acctOrEmpty w.dexKey)) ∨
          (isTrackedDex w ms ∧ B1 ∧ B2 ∧ dexOf (y.acctOrEmpty w.dexKey) = dNew))
        (mk : ∀ {s'}, trackedOrStutter w ms s s' (P s') → CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s')
        (hp : B1 → B2 → P sNew ∧ DexMatch dNew sNew) (hSlN : sNew.slot = s.slot := by rfl) :=
      vStep (B := B1 ∧ B2) (match h with | .inl x => .inl x | .inr ⟨t, b1, b2, e⟩ => .inr ⟨t, ⟨b1, b2⟩, e⟩)
        mk (fun ⟨b1, b2⟩ => hp b1 b2) hSlN
    cases o
    all_goals first | exact absurd ho (by decide) | dsimp only [VaultOpSpec] at hBody
    case depositCollateral =>
      refine vStep hBody.2.2 (fun hb => ⟨_, hCode, ⟨hBody.1, hBody.2.1⟩, hb⟩)
        fun hnw => ⟨⟨hBody.2.1, rfl⟩,
          ⟨addR hV hnw, addR hU (by omega), hI, hB, hP, hF, hRes, Nat.le_trans hNav (Nat.le_add_right _ _)⟩⟩
    case depositInsurance | depositBuffer =>
      refine vStep hBody.2.2 (fun hb => ⟨_, hCode, ⟨hBody.1, hBody.2.1⟩, hb⟩)
        fun hnw => ⟨⟨hBody.2.1, rfl⟩, ⟨addR hV hnw, ?_, ?_, ?_, hP, hF, hRes, hNav⟩⟩
      all_goals first | assumption | exact addR (by assumption) (by omega)
    case withdrawCollateral =>
      refine vW hBody.2.2 (fun hb => ⟨_, hCode, ⟨hBody.1, hBody.2.1⟩, hb⟩)
        fun hv hl => ⟨⟨hBody.2.1, by omega, by omega, rfl⟩,
          ⟨subRN hV hv, subRN hU hl, hI, hB, hP, hF, hRes, Nat.min_le_right _ _⟩⟩
    case withdrawInsurance | withdrawBuffer =>
      refine vW hBody.2.2 (fun hb => ⟨_, hCode, ⟨hBody.1, hBody.2.1⟩, hb⟩)
        fun hv hl => ⟨⟨hBody.2.1, by omega, by omega, rfl⟩, ⟨subRN hV hv, ?_, ?_, ?_, hP, hF, hRes, hNav⟩⟩
      all_goals first | assumption | exact subRN (by assumption) hl
    case claimReward =>
      obtain ⟨ca, hPos, ⟨m, hm, isM, nz, eqK, sig, hCa⟩, hWd⟩ := hBody
      exact vW hWd (fun hb => ⟨_, hCode, ⟨ca, hPos, m, hm, isM, nz, eqK, sig, hCa⟩, hb⟩) fun hlV hlF =>
        ⟨⟨m, ca, hm, hCa, hPos, by omega, by omega, rfl⟩, ⟨subRN hV hlV, hU, hI, hB, hP, subRN hF hlF, hRes, hNav⟩⟩
  simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
  by_cases hs : isSimpleOp o
  · simp only [hs, ↓reduceIte] at hBody
    cases o
    all_goals first
      | exact absurd hs (by decide)
      | exact pack ⟨_, hCode, hBody.1, rfl⟩ (dexMatch_eq (dexRel hBody.2) hM) hSl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hBody
    by_cases hcr : o = .claimResolved
    · subst hcr
      obtain ⟨s', hSt, hMs, hSl'⟩ := claimResolved_coreStep hSl hM (dexRel hBody.2)
      exact pack ⟨.claimResolved, hCode, hBody.1, hSt⟩ hMs hSl'
    · let trOf {ok} (hR : DexsRel (DexBucketsRel ok) w.progId w.dexKey x y) :=
        let hRel := dexRel hR
        dexTrace_opTrace hSl (dexMatch_eq hRel.choose_spec.1 hM) hRel.choose_spec.2
      by_cases hlq : o = .liquidate
      · subst hlq
        obtain ⟨s', hTr, hMs, hSl'⟩ := trOf (by simpa only [hcr, ↓reduceIte] using hBody.2)
        exact pack ⟨.liquidate, hCode, hBody.1, hTr⟩ hMs hSl'
      · simp only [hcr, hlq, ↓reduceIte] at hBody
        obtain ⟨s', hTr, hMs, hSl'⟩ := trOf hBody.2
        cases o
        case resolveMarket => exact pack ⟨.resolveMarket, hCode, hBody.1, coreOpTrace_sweep hTr⟩ hMs hSl'
        case refreshLeg | clearDeadLeg | trade | tradeWithMatcher => exact pack ⟨_, hCode, hBody.1, hTr⟩ hMs hSl'
        all_goals first | exact absurd ho (by decide) | exact absurd hs (by decide) | exact absurd rfl hcr |
          exact absurd rfl hlq
/-- Compiled `Core.dispatch` refines opcode-indexed `CoreOpStep` (or leaves chain + model unchanged on revert). -/
theorem core_compiled_refines_opStep (w : TypedWorld) {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hScope : w.TxVaultScope c ms sg ix hCpi) {s : W} (hR : Percolator6ChainRel w c s) :
    let c' := executeChainTxnWithCpi c w.progId Prog.core.dispatch ms sg ix hCpi
    ∃ s', Percolator6ChainRel w c' s' ∧ ((c' = c ∧ s' = s) ∨ CoreOpStep w (byteArrayRead ix 0) c ms sg ix s s') := by
  dsimp only [executeChainTxnWithCpi, Prog.dispatch]
  cases hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) with
  | err _ _ => exact ⟨s, hR, .inl ⟨rfl, rfl⟩⟩
  | ok u t =>
    cases u
    obtain ⟨s', hR', hOp⟩ := core_committed_opStep w c ms sg ix hCpi [] _ s ⟨hPol, h22, hSig, hScope, rfl⟩ hR
      ((coreOpContract w (byteArrayRead ix 0)).sound hB rfl
        (by simpa only [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] using hRun))
    exact ⟨s', hR', .inr hOp⟩
/-- Simulation of committed `Core.dispatch` runs by `Star (stepOf cap 0)` (corollary of `core_committed_opStep`). -/
theorem core_committed_sim (w : TypedWorld) (cap : Nat) (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (y : Chain) (s : W)
    (hAdm : CoreAdm w x ms sg ix hCpi linked) (hR : Percolator6ChainRel w x s)
    (hSp : CoreOpSpec w (byteArrayRead ix 0) x ms sg ix hCpi linked y) :
    ∃ s', Percolator6ChainRel w y s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  let ⟨s', hR', hOp⟩ := core_committed_opStep w x ms sg ix hCpi linked y s hAdm hR hSp
  ⟨s', hR', hOp.toStar cap⟩
/-- Multi-step Core `TxStep` traces refine `Star (stepOf cap 0)` via `OpContract.refines_star`. -/
theorem core_txTrace_refines_star (w : TypedWorld) (cap : Nat) {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hR : Percolator6ChainRel w c s) : ∃ s', Percolator6ChainRel w c' s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  OpContract.refines_star (coreOpContract w) (fun x ms sg ix hCpi linked y a adm rel sp _ =>
    core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp) tr hR
private theorem starToTrace {α : Type} {R : α → α → Prop} {a b : α} : LeanSVM.Verify.Star R a b → AbstractTrace R a b
  | .refl _ => .refl a | .snoc h' st => .step (starToTrace h') st
/-- **Core compiled simulation (21/21 opcodes + reverted txs, 0 `WaveHandlers` premise, ZERO `coreRebalance`).** -/
theorem core_compiled_refines_star (w : TypedWorld) (cap : Nat) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w .core) (AbstractTrace (stepOf cap 0)) := by
  intro c c' s hR hStep
  match hStep with
  | .core _ _ _ _ _ hB hPol h22 hSign hScope =>
    obtain ⟨s', hR', hOp⟩ := core_compiled_refines_opStep w hB hPol h22 hSign hScope hR
    exact ⟨s', hR', hOp.elim (fun ⟨_, e⟩ => e ▸ .refl _) fun h => starToTrace (h.toStar cap)⟩
private theorem rely_preserves_rel {w : TypedWorld} {c c' : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) (hSlot : c'.slot = c.slot) (hRely : CoreRely w c c') :
    Percolator6ChainRel w c' s := by
  obtain ⟨dA, -, hD, hDl, -⟩ := hR.inv
  obtain ⟨_, hD'⟩ := hRely.1 w.dexKey dA hD hDl.1
  have hEq : dexOf (c.acctOrEmpty w.dexKey) = dexOf (c'.acctOrEmpty w.dexKey) := (congrArg dexOf
    (AgaveAuto.acctOrEmpty_eq_of_lookup hD)).trans (congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hD')).symm
  exact ⟨hEq ▸ hR.toDexMatch, (stepFacts_of_rely hRely hR.inv).1, hSlot ▸ hR.slotEq⟩
/-- Non-Core compiled refinement (`LimitMatcher`/`OracleAmmMatcher` unconditional, 5 companions under `CoreRely`). -/
theorem noncore_compiled_refines_star (w : TypedWorld) (cap : Nat) {p : Prog} (hp : p ≠ .core) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w p) (AbstractTrace (stepOf cap (progIdx p))) := by
  intro c c' s hR hStep
  cases hStep with
  | core => exact absurd rfl hp
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB live =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..)
      (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB live _ _ _)), .refl s⟩
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB live =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..)
      (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB live _ _ _)), .refl s⟩
  | companionNonCpi _ _ _ _ _ _ _ _ hOwn =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..) (agaveOwnerCheck_implies_coreRely hOwn), .refl s⟩
  | companion _ _ _ _ _ _ _ _ rely => exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..) rely, .refl s⟩

/-! ## 3. Global compiled safety via `OpContractAuto` & `percolator6_compiled_safety_star` -/
/-- **Compiled 6-program trace safety (0 `WaveHandlers` premise, 0 `coreRebalance`, 0 undischarged `RefinesStep`).** -/
theorem percolator6_compiled_trace_safe {w : TypedWorld} {rules₀ auth₀ cap : Nat} {c₀ cₙ : AccountDb} {s₀ : W}
    (hR₀ : Percolator6ChainRel w c₀ s₀) (hSafe₀ : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : AbstractTrace (fun c c' => ∃ p, CompiledPercolator6Step w p c c') c₀ cₙ) :
    ∃ sₙ, Percolator6ChainRel w cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault ≤ w.splBal cₙ := by
  have hRef : ∀ i, RefinesStep (Percolator6ChainRel w) (compiledStepOf w i)
      (AbstractTrace (percolator6 rules₀ auth₀ cap i).step) := fun i c c' s hR ⟨p, hp, hStep⟩ => by
    subst hp
    cases p
    case core => exact core_compiled_refines_star w cap c c' s hR hStep
    all_goals exact noncore_compiled_refines_star w cap (by decide) c c' s hR hStep
  have hMulti : AbstractTrace (AbstractRelyGuarantee.MultiCompiledStep (compiledStepOf w)) c₀ cₙ := by
    induction hTr with
    | refl => exact .refl _ | step _ h ih => exact .step ih (.step (progIdx h.choose) ⟨_, rfl, h.choose_spec⟩)
  obtain ⟨sₙ, hRₙ, hSafeₙ⟩ := percolator6_compiled_safety_star hRef hR₀ hSafe₀ hMulti
  exact ⟨sₙ, hRₙ, hSafeₙ, hSafeₙ.bucketsConserved, hRₙ.coreVault_le_splBal⟩
/-- Program ID assignment across the eight compiled programs (`core` fixed at `w.progId`). -/
def progIdOf (w : TypedWorld) (extId : Prog → Pubkey) : Prog → Pubkey | .core => w.progId | p => extId p
/-- Admissibility for `OpContractAuto.MultiProgTxStep` (**100% pure pre-state — ZERO `CoreRely`, ZERO post-state
    existential decomposition!**):
    - `.core`: `CoreAdm w` (compiled 21/21 Core opcodes),
    - `.limitMatcher` / `.oracleAmm`: distinct program ID + funded accounts (unconditional footprint discharge),
    - `.insurance`: EITHER a compiled non-Core-CPI op (`CompanionNonCpiOp .insurance`, Ops 3/4/5 + empty/invalid)
      OR a real 2-level linked Core-CPI `Withdraw` (`LinkedInsWithdrawPre`, `InsuranceModule` Op 2 → `Core` Op 9/25
      → SPL v1 via `linkedCore`),
    - `.vault` / `.reward` / `.governance` / `.incentives`: compiled non-Core-CPI ops (`CompanionNonCpiOp`,
      discharging `CoreRely` directly from compiled handler footprints via `companion_nonCpi_coreRely`). -/
def progAdm (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) : TxPred := match p with
  | .core => CoreAdm w
  | .limitMatcher | .oracleAmm =>
      fun c ms _ _ _ linked => extId p ≠ w.progId ∧ extId p ≠ Pubkey.zero ∧ extId p ≠ splTokenProgId ∧
        ExitViewAuto.ExistingFunded c ms ∧ linked = []
  | .insurance => fun c ms sg ix hCpi linked =>
      (extId .insurance ≠ w.progId ∧ extId .insurance ≠ Pubkey.zero ∧ extId .insurance ≠ splTokenProgId ∧
        ExitViewAuto.ExistingFunded c ms ∧
        Promise6ProgCompanionCpi.CompanionNonCpiOp .insurance ix ∧ linked = []) ∨
      Promise6ProgLinkedCpi.LinkedInsWithdrawPre w (extId .insurance) c ms sg ix hCpi linked
  | _ => fun c ms _ ix _ linked =>
      extId p ≠ w.progId ∧ extId p ≠ Pubkey.zero ∧ extId p ≠ splTokenProgId ∧
      ExitViewAuto.ExistingFunded c ms ∧
      Promise6ProgCompanionCpi.CompanionNonCpiOp p ix ∧ linked = []
private def nonCoreContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op where
  Enabled := progAdm w extId p
  Spec := fun c ms sg ix hCpi linked c' =>
    p ≠ .core → progAdm w extId p c ms sg ix hCpi linked →
      (c'.slot = c.slot ∧ CoreRely w c c') ∨
      (w.Inv c →
        let d0 := dexOf (c.acctOrEmpty w.dexKey)
        let d1 := dexOf (c'.acctOrEmpty w.dexKey)
        w.Inv c' ∧ c'.slot = c.slot ∧
        ∃ pay : UInt64, 0 < pay.toNat ∧ pay.toNat ≤ d0.vaultBalance.toNat ∧
          d1.vaultBalance.toNat = d0.vaultBalance.toNat - pay.toNat ∧
          d1.totalCapital = d0.totalCapital ∧
          d1.totalResidual = d0.totalResidual ∧
          d1.totalRewards = d0.totalRewards ∧
          ((pay.toNat ≤ d0.totalInsurance.toNat ∧
            d1.totalInsurance.toNat = d0.totalInsurance.toNat - pay.toNat ∧
            d1.totalBuffer = d0.totalBuffer) ∨
           (pay.toNat ≤ d0.totalBuffer.toNat ∧
            d1.totalBuffer.toNat = d0.totalBuffer.toNat - pay.toNat ∧
            d1.totalInsurance = d0.totalInsurance)))
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB _ hRun hp hAdm := by
    have hpId : progIdOf w extId p = extId p := match p, hp with
      | .core, h => absurd rfl h | .limitMatcher, _ | .oracleAmm, _ | .vault, _
      | .insurance, _ | .reward, _ | .governance, _ | .incentives, _ => rfl
    have go (hL : linked = []) (hR : CoreRely w c (executeChainTxnWithCpi c (extId p) p.dispatch ms sg ix hCpi)) :
        (commitTx c ms sg t).slot = c.slot ∧ CoreRely w c (commitTx c ms sg t) := by
      subst hL
      have hEq : executeChainTxnWithCpi c (extId p) p.dispatch ms sg ix hCpi = commitTx c ms sg t := by
        rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil, hpId] at hRun
        unfold executeChainTxnWithCpi
        dsimp only
        rw [hRun]
      exact hEq ▸ ⟨executeChainTxnWithCpi_slot .., hR⟩
    cases p
    case core => exact absurd rfl hp
    case limitMatcher =>
      exact Or.inl (go hAdm.2.2.2.2 (coreRely_of_external hAdm.1
        (limitMatcher_external hAdm.2.1 hAdm.2.2.1 hB hAdm.2.2.2.1 _ _ _)))
    case oracleAmm =>
      exact Or.inl (go hAdm.2.2.2.2 (coreRely_of_external hAdm.1
        (oracleAmm_external hAdm.2.1 hAdm.2.2.1 hB hAdm.2.2.2.1 _ _ _)))
    case insurance =>
      rcases hAdm with ⟨hNe, hSys, hSpl, live, hOp, hL⟩ | hLink
      · exact Or.inl (go hL (Promise6ProgCompanionCpi.companion_nonCpi_coreRely
          (extId := extId) hp hNe hSys hSpl hB live hOp))
      · rw [hpId] at hRun
        exact Or.inr fun hInv => Promise6ProgLinkedCpi.linkedInsWithdraw_preserves_inv_and_buckets hLink hRun hInv
    all_goals
      obtain ⟨hNe, hSys, hSpl, live, hOp, hL⟩ := hAdm
      exact Or.inl (go hL (Promise6ProgCompanionCpi.companion_nonCpi_coreRely
        (extId := extId) hp hNe hSys hSpl hB live hOp))
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean _ := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Unified `OpContract` family over all eight compiled programs. -/
def progContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op := match p with
  | .core => coreOpContract w op | _ => nonCoreContract w extId _ op
private theorem starToMulti {rules₀ auth₀ cap : Nat} {a b : W} : LeanSVM.Verify.Star (stepOf cap 0) a b →
    LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) a b
  | .refl _ => .refl a | .snoc h' st => .snoc (starToMulti h') (.step 0 st)
private theorem multiProg_sim (w : TypedWorld) (extId : Prog → Pubkey) (rules₀ auth₀ cap : Nat) :
    OpContractAuto.MultiProgSim (progAdm w extId) (progContract w extId) (Percolator6ChainRel w)
      (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) := by
  intro p x ms sg ix hCpi linked y a adm rel sp _
  cases p
  case core =>
    obtain ⟨a', rel', seg⟩ := core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp
    exact ⟨a', rel', starToMulti seg⟩
  all_goals
    rcases sp (by decide) adm with ⟨hSl, hRely⟩ | hLink
    · exact ⟨a, rely_preserves_rel rel hSl hRely, .refl a⟩
    · obtain ⟨hInv', hSl', pay, hPos, hPayBal, hBal', hCap', hRes', hRew', hBkt⟩ := hLink rel.inv
      rcases hBkt with ⟨hPayI, hIns', hBuf'⟩ | ⟨hPayB, hBuf', hIns'⟩
      · let a' : W := { a with coreVault := a.coreVault - pay.toNat, insurance := a.insurance - pay.toNat }
        have hSt : CoreStep a a' :=
          .insWithdraw pay.toNat hPos
            (by
              rw [rel.reservedZero, Nat.add_zero, rel.insuranceEq]
              exact hPayI)
            (rel.coreVaultEq ▸ hPayBal)
        exact ⟨a', ⟨⟨by
            dsimp only [a']
            rw [hBal', rel.coreVaultEq],
          hCap'.symm ▸ rel.userCashEq,
          by
            dsimp only [a']
            rw [hIns', rel.insuranceEq],
          hBuf'.symm ▸ rel.bufferEq,
          hRes'.symm ▸ rel.payoutEq, hRew'.symm ▸ rel.feeEq,
          rel.reservedZero, rel.vNavLe⟩, hInv', by
            dsimp only [a']
            rw [hSl', rel.slotEq]⟩,
          starToMulti (.snoc (.refl a) hSt)⟩
      · let a' : W := { a with coreVault := a.coreVault - pay.toNat, buffer := a.buffer - pay.toNat }
        have hSt : CoreStep a a' :=
          .withdrawBuffer pay.toNat hPos (rel.bufferEq ▸ hPayB) (rel.coreVaultEq ▸ hPayBal)
        exact ⟨a', ⟨⟨by
            dsimp only [a']
            rw [hBal', rel.coreVaultEq],
          hCap'.symm ▸ rel.userCashEq,
          hIns'.symm ▸ rel.insuranceEq,
          by
            dsimp only [a']
            rw [hBuf', rel.bufferEq],
          hRes'.symm ▸ rel.payoutEq, hRew'.symm ▸ rel.feeEq,
          rel.reservedZero, rel.vNavLe⟩, hInv', by
            dsimp only [a']
            rw [hSl', rel.slotEq]⟩,
          starToMulti (.snoc (.refl a) hSt)⟩
/-- Multi-program trace refinement via `OpContractAuto.multiProg_refines_star` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_refines_star (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) : ∃ s', Percolator6ChainRel w c' s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_refines_star (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap) tr hR
/-- Multi-program `GlobalSafe` preservation via `OpContractAuto.multiProg_preserves_inv` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_preserves_inv (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) (hSafe : GlobalSafe rules₀ auth₀ cap s) : ∃ s', Percolator6ChainRel w c' s' ∧
      GlobalSafe rules₀ auth₀ cap s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_preserves_inv (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap)
    (fun a _ hI ⟨j, st⟩ => globalSafe_iff.mpr (AbstractRelyGuarantee.rg_n_compose (percolator6 rules₀ auth₀ cap)
      (percolator6_pairwise_compatible rules₀ auth₀ cap) (globalSafe_iff.mp hI) (.step (.refl a) (.step j st))))
    tr hR hSafe

/-! ## 4. Non-vacuity witness: real non-stutter Core step + LimitMatcher step -/
private def witMetas := withdrawMetas concreteTypedWorld.dexKey
  ⟨9, 9, 9, 9⟩ ⟨7, 7, 7, 7⟩ ⟨8, 8, 8, 8⟩ ⟨6, 6, 6, 6⟩ concreteTypedWorld.vaultKey
private def witIx : ByteArray := ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩
private def witS₀ : W :=
  ⟨100, 100, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1000, 500, 0, 10, 0, 1000⟩
private def witC₁ := executeChainTxnWithCpi wChain concreteTypedWorld.progId Prog.core.dispatch witMetas
  [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler
private def witC₂ :=
  executeChainTxnWithCpi witC₁ ⟨1, 0, 0, 0⟩ Prog.limitMatcher.dispatch [] [] ByteArray.empty defaultCpiHandler
private theorem witChain_inv : concreteTypedWorld.Inv wChain := by
  have hAccts : ∀ {k a}, wChain.accts k = some a →
      a.data.size ≠ Market.size.toNat ∧
        (a.data.size = portfolioLayout.totalSize.toNat → PflMmExact a ∧ PflMarginExact a) := fun h => by
    unfold wChain WitnessAuto.mkChain at h
    rcases by simpa only [List.mem_cons, List.not_mem_nil, or_false] using List.mem_of_find?_eq_some h with
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨by decide +kernel, fun hsz => absurd hsz (by decide +kernel)⟩
      | exact ⟨by decide +kernel, fun _ => ⟨(by decide +kernel : (pflOf _).totalLockedMm.toNat = legSum Leg.lockedMm _),
          (by decide +kernel : (pflOf _).totalMm.toNat = legSum Leg.cachedMm _),
          (by decide +kernel : (pflOf _).totalIm.toNat = legSum Leg.cachedIm _),
          fun j hj _ =>
            (by decide +kernel : ∀ k : Fin 8,
              (legOf _ k.val).cachedMm = 0 ∧ (legOf _ k.val).cachedIm = 0 ∧ (legOf _ k.val).lockedMm = 0) ⟨j, hj⟩⟩⟩
  refine ⟨_, _, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by
    unfold DexBucketsConserved
    decide +kernel, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ h hm _ => absurd hm.2.1 (hAccts h).1,
    fun _ _ h hp _ => (hAccts h).2 hp.2.1⟩
/-- Real compiled `Core.dispatch` Op 7 (`WithdrawCollateral 40`) on `wChain` (`coreVault` & `userCash` `100 → 60`,
    exact `CoreStep.userWithdraw 40`) followed by `LimitMatcher`. -/
theorem compiled_6prog_refinement_witness :
    ∃ s₁ sₙ : W, CoreStep witS₀ s₁ ∧ s₁ ≠ witS₀ ∧ s₁.coreVault = 60 ∧ s₁.userCash = 60 ∧
      Percolator6ChainRel concreteTypedWorld witC₂ sₙ ∧ GlobalSafe 7 9 2000 sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault = 60 ∧ sₙ.userCash = 60 ∧
      sₙ.coreVault ≤ concreteTypedWorld.splBal witC₂ := by
  let S : ConstructiveChainAuto.LocalTxSetup wChain witMetas [⟨7, 7, 7, 7⟩] witIx
      concreteTypedWorld.progId := ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hR₀ : Percolator6ChainRel concreteTypedWorld wChain witS₀ :=
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, rfl, by decide⟩, witChain_inv, rfl⟩
  have hNe : (⟨7, 7, 7, 7⟩ : Pubkey) ≠ concreteTypedWorld.vaultKey := by decide
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId
  have h22 := defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId
  have hSig : ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [⟨7, 7, 7, 7⟩] := fun k hk => (List.mem_singleton.mp hk) ▸
    (Classical.em _).elim (fun hO => Or.inr ⟨hNe, hO⟩) (fun hO => Or.inl ⟨hNe, hO⟩)
  have hScp : concreteTypedWorld.TxVaultScope wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler :=
    fun _ _ _ _ => ⟨by
      constructor
      all_goals
        intro k _ a ha
        unfold wChain WitnessAuto.mkChain at ha
        have mem := List.mem_of_find?_eq_some ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl
        all_goals decide +kernel, concreteTypedWorld_vaultSeedScope rfl⟩
  obtain ⟨t, p, -, tc, vb, -, -, -⟩ := op7_flat_withdraw_exists (P := PromiseCoreWindDownCranksFwd.witPolicy) S
    (fun _ _ => ⟨trivial, id⟩) (by
      unfold Funded
      decide +kernel) wReady (by decide) (by decide) (by decide +kernel)
  have hRun : Core.dispatch ACC_MEM_LO
      (serializeTx wChain witMetas [⟨7, 7, 7, 7⟩] witIx concreteTypedWorld.progId) = .ok () t := p.run
  have hExec : witC₁ = commitTx wChain witMetas [⟨7, 7, 7, 7⟩] t := by
    unfold witC₁ executeChainTxnWithCpi
    dsimp only [Prog.dispatch]
    rw [serializeTxWithCpi_default, hRun]
  have hVb1 : (dexOf (witC₁.acctOrEmpty concreteTypedWorld.dexKey)).vaultBalance.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (vb.trans (show _ = (60 : UInt64) by decide +kernel))
  have hTc1 : (dexOf (witC₁.acctOrEmpty concreteTypedWorld.dexKey)).totalCapital.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (tc.trans (show _ = (60 : UInt64) by decide +kernel))
  obtain ⟨s₁', hR₁, hOp₁⟩ := core_compiled_refines_opStep concreteTypedWorld S.bounds hPol h22 hSig hScp hR₀
  have hR₂ : Percolator6ChainRel concreteTypedWorld witC₂ s₁' := rely_preserves_rel hR₁
    (executeChainTxnWithCpi_slot ..) (coreRely_of_external (by decide)
      (limitMatcher_external (by decide) (by decide) (nil_bounds witC₁) (.nil _) _ _ _))
  have hNeC : witC₁ ≠ wChain := fun hEq => by
    have h100 : (dexOf (wChain.acctOrEmpty concreteTypedWorld.dexKey)).vaultBalance.toNat = 100 :=
      hR₀.coreVaultEq.symm
    rw [hEq, h100] at hVb1
    omega
  obtain ⟨o, hCode, -, hBody⟩ := hOp₁.resolve_left (fun ⟨hEq, _⟩ => hNeC hEq)
  have hOc : o = .withdrawCollateral := by
    cases o
    all_goals first | rfl | exact absurd hCode (by decide)
  subst hOc
  obtain ⟨-, hp, hlo, hv, hEq⟩ := hBody.resolve_left fun hNot => hNot.1 (rfl : isTrackedDex concreteTypedWorld witMetas)
  have hCore₁ : CoreStep witS₀ s₁' := by
    have hEq' : s₁' = { witS₀ with
        coreVault := witS₀.coreVault - (byteArrayReadU64 witIx 1).toNat,
        userCash := witS₀.userCash - (byteArrayReadU64 witIx 1).toNat } := by
      simpa [witS₀] using hEq
    exact hEq' ▸ .userWithdraw _ hp (by simpa [witS₀] using hlo) hv
  obtain ⟨sₙ, hRₙ, hSafeₙ, hSumₙ, hSplₙ⟩ := percolator6_compiled_trace_safe hR₀
    (⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ : GlobalSafe 7 9 2000 witS₀)
    (.step (.step (.refl wChain) ⟨.core, .core wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler
      S.bounds hPol h22 hSig hScp⟩) ⟨.limitMatcher, .limitMatcher ⟨1, 0, 0, 0⟩ witC₁ [] [] ByteArray.empty
      defaultCpiHandler (by decide) (by decide) (by decide) (nil_bounds witC₁) (.nil _)⟩)
  exact ⟨s₁', sₙ, hCore₁, @percolator6_no_identity_step 2000 0 witS₀ s₁' hCore₁,
    hR₁.coreVaultEq.trans hVb1, hR₁.userCashEq.trans hTc1, hRₙ, hSafeₙ, hSumₙ,
    hRₙ.coreVaultEq.trans (hR₂.coreVaultEq.symm.trans (hR₁.coreVaultEq.trans hVb1)),
    hRₙ.userCashEq.trans (hR₂.userCashEq.symm.trans (hR₁.userCashEq.trans hTc1)), hSplₙ⟩
section Queue
open ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame PromiseVaultDelayedExitFwd
variable {c : Chain} {pid vault receipt owner : Pubkey} {P : AgavePolicy} {ix : ByteArray}
  {ow : Bool} {tail : List TxAccMeta} {t : SvmState}

/-- A local companion whose writes are confined to its own records satisfies Agave's owner check
    (`AgaveNoCoreCpi`), with zero `CoreRely` premise. -/
theorem local_agaveNoCoreCpi {prog : SvmProgram} {ms sg dirty} {S : LocalTxSetup c ms sg ix pid} {w : TypedWorld}
    (post : LocalStepPost P pid prog S dirty t) (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (own : ∀ k ∈ dirtyKeys S.slots dirty, (c.acctOrEmpty k).owner = pid) :
    AgaveNoCoreCpi w pid c (commitTx c ms sg t) := by
  have keep {k a} (ha : c.accts k = some a) (ne : pid ≠ a.owner) : (commitTx c ms sg t).accts k = some a := by
    by_cases wr : metaIsWritable ms k = true
    case neg => exact (commitTx_readOnly_eq c ms sg t (Bool.eq_false_iff.mpr wr)).trans ha
    obtain ⟨j, hj, key, -⟩ := commitTx_writable_slot c ms sg t wr
    have atKey : S.slots.key ⟨j, hj⟩ = k := key
    have hb := (post.readback (i := ⟨j, hj⟩) (atKey ▸ wr)).lookup
    rw [atKey] at hb
    have eq := post.view k fun h => ne ((own k h).symm.trans (congrArg ChainAcct.owner
      (AgaveAuto.acctOrEmpty_eq_of_lookup ha)))
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb, AgaveAuto.acctOrEmpty_eq_of_lookup ha] at eq
    exact eq ▸ hb
  refine ⟨core, Nat.le_refl _, fun _ a ha ne => ⟨a.lamports, Nat.le_refl _, keep ha ne.symm⟩, ?_,
    fun h => absurd h token⟩
  intro q k b hq pre hb ownB i hi
  have owner := (post.shape k).owner
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb, ownB] at owner
  have eq := post.view k fun hk => hq ((own k hk).symm.trans owner.symm).symm
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hb] at eq
  rcases pre with hNone | ⟨a, ha, hNe⟩
  · unfold Chain.acctOrEmpty at eq
    rw [hNone] at eq
    rw [eq] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · exfalso
    unfold Chain.acctOrEmpty at eq
    rw [ha] at eq
    exact hNe (ownB ▸ congrArg ChainAcct.owner eq).symm

/-- A local companion whose writes are confined to its own records preserves Core's custody. -/
theorem local_rely {prog : SvmProgram} {ms sg dirty} {S : LocalTxSetup c ms sg ix pid} {w : TypedWorld}
    (post : LocalStepPost P pid prog S dirty t) (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (own : ∀ k ∈ dirtyKeys S.slots dirty, (c.acctOrEmpty k).owner = pid) : CoreRely w c (commitTx c ms sg t) :=
  agaveOwnerCheck_implies_coreRely (local_agaveNoCoreCpi post core token own)

/-- A local queue operation, its compiled step and the effect on the committed records. -/
abbrev QueueResult (P : AgavePolicy) (w : TypedWorld) (p : Prog) {ms sg}
    (S : LocalTxSetup c ms sg ix pid) (dirty : List (Fin ms.length)) (effect : Chain → Prop) : Prop :=
  ∃ t, ExitStep P pid p.dispatch S dirty t ∧
    let y := commitTx c ms sg t
    CompiledPercolator6Step w p c y ∧ effect y

/-- Request and cancel share a single refinement rule. Only the written accounts need an owner
    proof. The effect can use the local frame to recover every other receipt. -/
theorem queue_refines {w : TypedWorld} {p : Prog} (hp : p.cpiBearing = true)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    {ms sg dirty} {S : LocalTxSetup c ms sg ix pid} {effect : Chain → Prop}
    (step : ExitStep P pid p.dispatch S dirty t)
    (own : ∀ k ∈ dirtyKeys S.slots dirty, (c.acctOrEmpty k).owner = pid)
    (view : effect (commitTx c ms sg t)) : QueueResult P w p S dirty effect := by
  refine ⟨t, step, ?_, view⟩
  have hOwn := local_agaveNoCoreCpi step.toLocalStepPost core token own
  rw [← step.exec] at hOwn ⊢
  exact .companionNonCpi p pid c ms sg ix defaultCpiHandler hp hOwn

private theorem vault_owned (R : Bound pid vault receipt owner c) :
    ∀ k ∈ [vault, receipt], (c.acctOrEmpty k).owner = pid := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨R.vOwner, R.rOwner⟩

def queueView (s : W) (c : Chain) (v : Pubkey) : W :=
  { s with vQueued := (vaultOf c v).totalPending.toNat, vShares := (vaultOf c v).totalShares.toNat }

open PromiseDelayedExitFwdKit LeanSVM.Verify.ExitViewAuto
/-- An owner's request moves exactly the encoded shares into the committed queue.
    The aggregate coverage premise belongs to the outstanding share ledger. -/
theorem vault_request_refines (w : TypedWorld) (s : W)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    {pfl perc : Pubkey} {mkts : List TxAccMeta}
    (S : LocalTxSetup c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix pid)
    (funded : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)))
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c)
    {pnl : UInt64} (F : PortfolioReady c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) pfl perc pnl)
    (fit : (equity (PromiseVaultDelayedExitFwd.pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size) (pos : 0 < ixReq ix)
    (le : ixReq ix ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : PercolatorVault.DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix)
    (idle : (recOf c receipt).pending = 0) (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (cover : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat ≤ (vaultOf c vault).totalShares.toNat) :
    QueueResult P w .vault S exitD fun y =>
      recOf y receipt = requested c vault pfl ix (recOf c receipt) ∧
      VaultStep (queueView s c vault) (queueView s y vault) := by
  have nw := Nat.lt_of_le_of_lt cover (vaultOf c vault).totalShares.toNat_lt
  obtain ⟨t, step, rc, q⟩ := vault_request_withdraw_exists S signed funded R N F fit tag len pos le tot dead idle due nw
  refine queue_refines rfl core token step (vault_owned R) ⟨rc, ?_⟩
  unfold queueView
  rw [q]
  simp only [MathAuto.toNat_add_eq nw]
  exact .request _ (UInt64.lt_iff_toNat_lt.mp pos) cover

/-- Committed cancellation gives a real queue transition unless the receipt had no pending shares. -/
theorem vault_cancel_refines (w : TypedWorld) (s : W)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (funded : Funded c (exitMetas vault receipt owner ow tail))
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending) :
    QueueResult P w .vault S exitD fun y =>
      recOf y receipt = cancelled (recOf c receipt) c.slot ∧
      if (recOf c receipt).pending = 0 then queueView s c vault = queueView s y vault
      else VaultStep (queueView s c vault) (queueView s y vault) := by
  obtain ⟨t, step, rc, q⟩ := vault_cancel_withdraw_exists S funded signed R tag packet pend
  refine queue_refines rfl core token step (vault_owned R) ⟨rc, ?_⟩
  unfold queueView
  rw [q]
  split
  · simp [*]
  · rename_i ne
    simp only [UInt64.toNat_sub_of_le _ _ pend]
    exact .cancel (recOf c receipt).pending.toNat (Nat.pos_of_ne_zero fun z =>
      ne (UInt64.toNat_inj.mp z)) (UInt64.le_iff_toNat_le.mp pend)
end Queue

section Insurance
open LeanSVM LeanSVM.Verify ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame
open PromiseInsBufDelayedExitFwd LeanSVM.Verify.ExitViewAuto
variable {c : Chain} {pid pool receipt owner mkt : Pubkey} {P : AgavePolicy} {ix : ByteArray}
  {sg rs : List Pubkey}

/-- A contract whose call tree excludes Core and SPL preserves Core custody.
    Calls that intentionally enter Core need its state transition instead. -/
theorem contract_rely {a : HandlerContract.Contract} {s pda c next ok} {w : TypedWorld}
    (run : a.Outcome pda s c ok (Chain.accts next))
    (core : a.Foreign w.progId s.program) (token : a.Foreign splTokenProgId s.program)
    (funds : ExistingFunded c s.metas) : CoreRely w c next := by
  have protectedCore := run.protects core funds
  have spl := run.protects token funds
  refine ⟨protectedCore.keep, fun k b hb own magic => protectedCore.source k b hb own ?_, ?_⟩
  · intro empty
    rw [empty] at magic
    exact magic (by decide)
  · intro old live init _ _ _
    obtain ⟨lam, post⟩ := spl.keep w.vaultKey old live init.1
    exact ⟨_, post, init, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- A checked functional step for a companion with no Core or SPL calls supplies
    both the six-program step and the ledger invariant for the next transaction. -/
theorem contract_step {a : HandlerContract.Contract} {s : HandlerContract.Scope} {pda c ok ix} {w : TypedWorld}
    (p : Prog) (bearing : p.cpiBearing = true)
    (run : a.Outcome pda s c ok (executeChainTxn c s.program p.dispatch s.metas s.signers ix).accts)
    (core : a.Foreign w.progId s.program) (token : a.Foreign splTokenProgId s.program)
    (funds : ExistingFunded c s.metas) :
    let next := executeChainTxn c s.program p.dispatch s.metas s.signers ix
    CompiledPercolator6Step w p c next ∧ (LedgerFunds c → LedgerFunds next) := by
  refine ⟨?_, run.ledger token⟩
  rw [← executeChainTxnWithCpi_default]
  refine .companion p _ _ _ _ _ _ bearing ?_
  rw [executeChainTxnWithCpi_default]
  exact contract_rely run core token funds

open PromiseCoreCompiledBridge

/-- Append a real transaction to any ledger prefix, starting with funding just once. -/
def Appends (w : TypedWorld) (c next : Chain) : Prop :=
  ∀ {start log}, LedgerTrace w start log c → LedgerFunds start → LedgerTrace w start (log ++ [⟨.idle, c, next⟩]) next

theorem local_step {a : HandlerContract.Contract} {s : HandlerContract.Scope} {pda c ok ix} {w : TypedWorld}
    (p : Prog) (bearing : p.cpiBearing = true)
    (run : a.Outcome pda s c ok (executeChainTxn c s.program p.dispatch s.metas s.signers ix).accts)
    (localOnly : ∀ k, s.program ≠ k → a.Foreign k s.program)
    (core : s.program ≠ w.progId) (token : s.program ≠ splTokenProgId) (live : ExistingFunded c s.metas) :
    let next := executeChainTxn c s.program p.dispatch s.metas s.signers ix
    CompiledPercolator6Step w p c next ∧ (LedgerFunds c → LedgerFunds next) ∧ Appends w c next := by
  have step6 : CompiledPercolator6Step w p c (executeChainTxn c s.program p.dispatch s.metas s.signers ix) := by
    rw [← executeChainTxnWithCpi_default]
    refine .companionNonCpi p _ _ _ _ _ _ bearing ?_
    rw [executeChainTxnWithCpi_default]
    exact ⟨core, run.external localOnly token (OwnerNiAuto.executeChainTxn_slot_eq ..) live⟩
  refine ⟨step6, run.ledger (localOnly _ token), ?_⟩
  intro start log tr initial
  have here := (tr.typed initial).1
  have post := run.ledger (localOnly _ token) here
  have step := tr.external core
    (run.external localOnly token (OwnerNiAuto.executeChainTxn_slot_eq ..) (fun k _ => here.live k))
    (fun eq => (token eq).elim)
  rw [post.reap_eq] at step
  exact step

/-- A cancellation attempt is a six-program step even when rejected.
    Authorization, account survival and custody are proved inside the transition. -/
theorem cancel_step {w : TypedWorld} {c receipt owner sg ix pid} {q : QueueShape}
    (S : HandlerContract.StrictInput.Prefix 2 c (cancelMetas receipt owner q) sg ix pid)
    (tag : byteArrayRead ix 0 = 5) (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (funds : ExistingFunded c (cancelMetas receipt owner q)) :
    let next := executeChainTxn c pid InsuranceModule.dispatch (cancelMetas receipt owner q) sg ix
    CompiledPercolator6Step w .insurance c next ∧ (LedgerFunds c → LedgerFunds next) ∧ Appends w c next := by
  refine local_step (ix := ix) (s := ⟨pid, cancelMetas receipt owner q, sg⟩)
    (w := w) (c := c) .insurance rfl (cancel_refines S tag) ?_ core token funds
  intro k ne
  simp [cancelContract, HandlerContract.Record.model, InsuranceModule.cancelAction,
    Writes.put, Writes.nil, HandlerContract.Contract.words,
    HandlerContract.Contract.Foreign, ne]

/-- Both queueing and rejection preserve custody on any opcode 4 instruction. -/
theorem request_step {w : TypedWorld} {c pid pool receipt owner mkt sg ix} {q : QueueShape}
    (S : HandlerContract.StrictInput.Prefix 4 c (requestMetas pool receipt owner mkt q) sg ix pid)
    (tag : byteArrayRead ix 0 = 4) (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (funds : ExistingFunded c (requestMetas pool receipt owner mkt q)) :
    let next := executeChainTxn c pid InsuranceModule.dispatch (requestMetas pool receipt owner mkt q) sg ix
    CompiledPercolator6Step w .insurance c next ∧ (LedgerFunds c → LedgerFunds next) ∧ Appends w c next := by
  refine local_step (ix := ix) (s := ⟨pid, requestMetas pool receipt owner mkt q, sg⟩)
    (w := w) (c := c) .insurance rfl (request_refines S tag) ?_ core token funds
  exact fun _ ne => Query.Update.foreign _ _ _ ne

/-- A request locks shares. The cap in the receipt does not reserve Core cash. -/
def insuranceView (s : W) (c : Chain) (pool : Pubkey) (keys : List Pubkey) : W :=
  { s with
    iShares := (poolOf c pool).totalShares.toNat
    iQueued := (keys.map fun k => (recOf c k).pending.toNat).sum }

private theorem insurance_frame {y : Chain} (s : W) (ne : pool ≠ receipt) (other : receipt ∉ rs)
    (frame : ∀ k ∉ [receipt], y.acctOrEmpty k = c.acctOrEmpty k) :
    insuranceView s y pool (receipt :: rs) =
      { insuranceView s c pool rs with
        iQueued := (recOf y receipt).pending.toNat + (insuranceView s c pool rs).iQueued } := by
  have same : rs.map (fun k => (recOf y k).pending.toNat) = rs.map (fun k => (recOf c k).pending.toNat) :=
    List.map_congr_left fun k hk => by
      have neq : k ≠ receipt := fun eq => other (eq ▸ hk)
      simp only [recOf, frame k (by simp [neq])]
  simp only [insuranceView, List.map_cons, List.sum_cons, same, poolOf, frame pool (by simp [ne])]

/-- The caller selects the other receipts. Their pending shares plus this owner's full balance
    must fit the pool supply. No cash reservation is created by the request. -/
theorem insurance_request_refines {flags : QueueShape} (w : TypedWorld) (s : W)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (S : LocalTxSetup c (requestMetas pool receipt owner mkt flags) sg ix pid)
    (signed : P.Signed sg) (auth : owner ∈ sg)
    (funded : Funded c (requestMetas pool receipt owner mkt flags))
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0)
    (reserve : s.iReserved ≤ s.insurance) (other : receipt ∉ rs)
    (cover : (insuranceView s c pool rs).iQueued + (recOf c receipt).shares.toNat ≤ (poolOf c pool).totalShares.toNat)
    (wr : flags.receipt = true) :
    QueueResult P w .insurance S [⟨1, by simp [requestMetas]⟩] fun y =>
      (LedgerFunds c → LedgerFunds y) ∧ Appends w c y ∧
      y.accts = (requestContract c pid pool receipt owner mkt sg ix flags).commit
        ⟨pid, requestMetas pool receipt owner mkt flags, sg⟩ c ∧
      recOf y receipt = requested c pool mkt ix (recOf c receipt) ∧
      InsStep (insuranceView s c pool (receipt :: rs)) (insuranceView s y pool (receipt :: rs)) := by
  obtain ⟨t, step, rc⟩ := ins_buf_request_withdraw_exists S signed auth funded R idle wr
  have ne : pool ≠ receipt := S.key_ne (i := ⟨0, by simp [requestMetas]⟩) (j := ⟨1, by simp [requestMetas]⟩)
    (Fin.ne_of_val_ne (show 0 ≠ 1 by decide))
  have input := HandlerContract.StrictInput.Prefix.ofLocal 4 S
  have trace := request_step input R.tag core token funded.existing
  have run := request_refines input R.tag
  have commit := run.2.trans (ite_eq_left (run.1.mpr ((request_enabled input R).mpr
    ⟨S.metaWritable ⟨1, by simp [requestMetas]⟩ wr, auth, idle⟩)))
  rw [step.exec] at trace commit
  refine ⟨t, step, trace.1, trace.2.1, trace.2.2, commit, rc, ?_⟩
  rw [insurance_frame s ne other (fun k h => step.view k h), rc]
  have bound := Nat.le_trans (Nat.add_le_add_left (UInt64.le_iff_toNat_le.mp R.le) _) cover
  simp only [insuranceView, List.map_cons, List.sum_cons, requested, idle, UInt64.toNat_zero, Nat.zero_add]
  rw [Nat.add_comm]
  exact .request _ 0 (UInt64.lt_iff_toNat_lt.mp R.pos) bound reserve

/-- Cancellation removes exactly this receipt's contribution, even when that contribution is zero. -/
theorem insurance_cancel_refines {flags : QueueShape} (w : TypedWorld) (s : W)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (S : LocalTxSetup c (cancelMetas receipt owner flags) sg ix pid) (signed : P.Signed sg)
    (funded : Funded c (cancelMetas receipt owner flags))
    (auth : owner ∈ sg) (tag : byteArrayRead ix 0 = 5) (own : (c.acctOrEmpty receipt).owner = pid)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat)
    (magic : (recOf c receipt).magic = InsuranceModule.MAGIC_INS_RECPT) (mine : (recOf c receipt).owner = owner)
    (ne : pool ≠ receipt) (other : receipt ∉ rs)
    (wr : flags.receipt = true) :
    QueueResult P w .insurance S [⟨0, by simp [cancelMetas]⟩] fun y =>
      (LedgerFunds c → LedgerFunds y) ∧ Appends w c y ∧
      y.accts = (cancelContract c receipt owner).commit ⟨pid, cancelMetas receipt owner flags, sg⟩ c ∧
      recOf y receipt = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } ∧
      if (recOf c receipt).pending = 0 then
        insuranceView s c pool (receipt :: rs) = insuranceView s y pool (receipt :: rs)
      else InsStep (insuranceView s c pool (receipt :: rs)) (insuranceView s y pool (receipt :: rs)) := by
  obtain ⟨t, step, rc⟩ := ins_buf_cancel_exists S signed funded auth tag own size magic mine wr
  have input := HandlerContract.StrictInput.Prefix.ofLocal 2 S
  have trace := cancel_step input tag core token funded.existing
  have run := cancel_refines input tag
  have commit := run.2.trans (ite_eq_left (run.1.mpr (cancel_enabled.mpr
    ⟨S.metaWritable ⟨0, by simp [cancelMetas]⟩ wr, auth, own, size, magic, mine⟩)))
  rw [step.exec] at trace commit
  refine ⟨t, step, trace.1, trace.2.1, trace.2.2, commit, rc, ?_⟩
  rw [insurance_frame s ne other (fun k h => step.view k h), rc]
  split
  · simp [insuranceView, *]
  · rename_i pos
    have h := InsStep.cancel (s := insuranceView s c pool (receipt :: rs)) (recOf c receipt).pending.toNat 0
      (Nat.pos_of_ne_zero fun z => pos (UInt64.toNat_inj.mp z)) (Nat.le_add_right _ _) (Nat.zero_le _)
    simpa [insuranceView] using h

variable {w : TypedWorld} {start : Chain} {log : List StepRec} {rules auth₀ cap : Nat}

/-- Other writable accounts must survive the runtime's zero-lamport cleanup.
Receipt funding follows from the ledger and the receipt layout. -/
def Extras (c : Chain) (receipt : Pubkey) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → k ≠ receipt → (c.acctOrEmpty k).lamports ≠ 0

private theorem receipt_funded {ms : List TxAccMeta} (ledger : LedgerFunds c)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat)
    (extra : Extras c receipt ms) : Funded c ms := by
  intro i wr
  by_cases same : ms[i].key = receipt
  case neg => exact extra _ wr same
  rw [same]
  cases old : c.accts receipt with
  | none =>
    simp [Chain.acctOrEmpty, old] at size
    exact absurd size (by decide)
  | some r =>
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old]
    exact ledger.live _ _ old

end Insurance

namespace Insurance
open LeanSVM.Verify ConstructiveChainAuto ConstructiveExitAuto PromiseInsBufDelayedExitFwd
open PromiseCoreCompiledBridge LeanSVM.Verify.ExitViewAuto

def belongs (pid pool : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = InsReceipt.size.toNat ∧
    (recOf c k).magic = InsuranceModule.MAGIC_INS_RECPT ∧ (recOf c k).pool = pool

def index (pid pool : Pubkey) (c : Chain) : ReceiptPoolTrace.Index Pubkey where
  member := belongs pid pool c
  balance := fun k => (recOf c k).shares.toNat
  pending := fun k => (recOf c k).pending.toNat
  supply := (poolOf c pool).totalShares.toNat

abbrev Book (pid pool : Pubkey) (keys : List Pubkey) (c : Chain) :=
  (index pid pool c).Valid keys InsuranceModule.DEAD_INS_SHARES.toNat

variable {pid pool receipt : Pubkey} {c y : Chain} {keys rs : List Pubkey}

private theorem unchanged (h : Book pid pool keys c) (perm : keys.Perm (receipt :: rs))
    (frame : ∀ k, k ≠ receipt → y.acctOrEmpty k = c.acctOrEmpty k)
    (ne : pool ≠ receipt) (valid : belongs pid pool y receipt)
    (shares : (recOf y receipt).shares = (recOf c receipt).shares)
    (pending : (recOf y receipt).pending ≤ (recOf c receipt).shares) : Book pid pool keys y := by
  refine h.edit perm (fun j hj => ?_) valid ?_ (UInt64.le_iff_toNat_le.mp (shares.symm ▸ pending))
  · simp only [index, belongs, recOf, frame j hj, iff_self, and_self]
  simp only [index, shares, poolOf, frame pool ne]

structure Event where
  receipt : Pubkey
  owner : Pubkey
  ix : ByteArray
  pre : Chain
  post : Chain

def Event.program (e : Event) : StepLog := ⟨.insurance, e.pre, e.post⟩
def Event.core (e : Event) : StepRec := ⟨.idle, e.pre, e.post⟩

def submit (pid : Pubkey) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :=
  executeChainTxn c pid InsuranceModule.dispatch ms sg ix

/-- Labels include the exact instruction, receipt and owner. Each constructor needs entry facts only. -/
inductive Action (P : AgavePolicy) (pid pool : Pubkey) : Chain → Chain → Event → Prop where
  | cancel {c receipt owner sg ix} {flags : QueueShape} (S : LocalTxSetup c (cancelMetas receipt owner flags) sg ix pid)
      (signed : P.Signed sg) (auth : owner ∈ sg) (tag : byteArrayRead ix 0 = 5)
      (valid : belongs pid pool c receipt) (mine : (recOf c receipt).owner = owner) (ne : pool ≠ receipt)
      (wr : flags.receipt = true) (extra : Extras c receipt (cancelMetas receipt owner flags)) :
      Action P pid pool c (submit pid c (cancelMetas receipt owner flags) sg ix)
        ⟨receipt, owner, ix, c, submit pid c (cancelMetas receipt owner flags) sg ix⟩
  | request {c receipt owner mkt sg ix} {flags : QueueShape}
      (S : LocalTxSetup c (requestMetas pool receipt owner mkt flags) sg ix pid)
      (signed : P.Signed sg) (auth : owner ∈ sg) (R : RequestReady c pid pool receipt owner mkt ix)
      (idle : (recOf c receipt).pending = 0)
      (wr : flags.receipt = true) (extra : Extras c receipt (requestMetas pool receipt owner mkt flags)) :
      Action P pid pool c (submit pid c (requestMetas pool receipt owner mkt flags) sg ix)
        ⟨receipt, owner, ix, c, submit pid c (requestMetas pool receipt owner mkt flags) sg ix⟩

variable {P : AgavePolicy} {owner mkt : Pubkey} {start : Chain}
  {sg : List Pubkey} {ix : ByteArray} {w : TypedWorld} {s : W} {rules auth₀ cap : Nat} {log : List Event}

structure Safe (w : TypedWorld) (pid pool : Pubkey) (keys : List Pubkey) (rules auth₀ cap : Nat)
    (s : W) (c : Chain) : Prop where
  funds : LedgerFunds c
  book : Book pid pool keys c
  linked : Percolator6ChainRel w c (insuranceView s c pool keys)
  global : GlobalSafe rules auth₀ cap (insuranceView s c pool keys)

private theorem ordered (perm : keys.Perm (receipt :: rs)) (s : W) (c : Chain) (pool : Pubkey) :
    insuranceView s c pool keys = insuranceView s c pool (receipt :: rs) := by
  unfold insuranceView
  rw [(perm.map _).sum_nat]

private theorem preserve (safe : Safe w pid pool keys rules auth₀ cap s c)
    (perm : keys.Perm (receipt :: rs)) (step : CompiledPercolator6Step w .insurance c y)
    (funds : LedgerFunds c → LedgerFunds y) (book : Book pid pool keys y)
    (edit : insuranceView s c pool (receipt :: rs) = insuranceView s y pool (receipt :: rs) ∨
      InsStep (insuranceView s c pool (receipt :: rs)) (insuranceView s y pool (receipt :: rs))) :
    Safe w pid pool keys rules auth₀ cap s y := by
  refine ⟨funds safe.funds, book, ?_, ?_⟩
  · cases step with
    | companionNonCpi _ _ _ _ _ _ _ _ hOwn =>
      have r := rely_preserves_rel safe.linked (executeChainTxnWithCpi_slot ..) (agaveOwnerCheck_implies_coreRely hOwn)
      obtain ⟨a, b, i, d, p, f, z, v⟩ := r.toDexMatch
      exact ⟨⟨a, b, i, d, p, f, z, v⟩, r.inv, r.slotEq⟩
    | companion _ _ _ _ _ _ _ _ rely =>
      have r := rely_preserves_rel safe.linked (executeChainTxnWithCpi_slot ..) rely
      obtain ⟨a, b, i, d, p, f, z, v⟩ := r.toDexMatch
      exact ⟨⟨a, b, i, d, p, f, z, v⟩, r.inv, r.slotEq⟩
  rw [← ordered perm, ← ordered perm] at edit
  rcases edit with same | move
  · exact same ▸ safe.global
  exact percolator6_global_safety safe.global (.step (.refl _) (.step 2 move))

theorem cancel_safe {flags : QueueShape} (safe : Safe w pid pool keys rules auth₀ cap s c)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (S : LocalTxSetup c (cancelMetas receipt owner flags) sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (tag : byteArrayRead ix 0 = 5) (valid : belongs pid pool c receipt) (mine : (recOf c receipt).owner = owner)
    (ne : pool ≠ receipt)
    (wr : flags.receipt = true) (extra : Extras c receipt (cancelMetas receipt owner flags)) :
    let y := executeChainTxn c pid InsuranceModule.dispatch (cancelMetas receipt owner flags) sg ix
    CompiledPercolator6Step w .insurance c y ∧ Appends w c y ∧
      Safe w pid pool keys rules auth₀ cap s y ∧ (recOf y receipt).pending = 0 := by
  have perm := List.perm_cons_erase ((safe.book.complete _).mpr valid)
  have other := (List.nodup_cons.mp (perm.nodup_iff.mp safe.book.unique)).1
  obtain ⟨own, size, magic, bound⟩ := valid
  have funded := receipt_funded safe.funds size extra
  obtain ⟨t, p, step, funds, push, _, rc, edit⟩ :=
    insurance_cancel_refines w s core token S signed funded auth tag own size magic mine ne other wr
  dsimp only
  erw [p.exec]
  refine ⟨step, push, preserve safe perm step funds ?_ ?_, rc ▸ rfl⟩
  · have sh := p.shape receipt
    refine unchanged safe.book perm
      (fun k h => p.view k (fun hit => h (List.mem_singleton.mp hit))) ne ?_ ?_ ?_
    · exact ⟨sh.owner.trans own, sh.size.trans size, rc ▸ magic, rc ▸ bound⟩
    · rw [rc]
    rw [rc]
    exact UInt64.zero_le
  split at edit
  · exact .inl edit
  exact .inr edit

theorem request_safe {flags : QueueShape} (safe : Safe w pid pool keys rules auth₀ cap s c)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (S : LocalTxSetup c (requestMetas pool receipt owner mkt flags) sg ix pid)
    (signed : P.Signed sg) (auth : owner ∈ sg)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0)
    (wr : flags.receipt = true) (extra : Extras c receipt (requestMetas pool receipt owner mkt flags)) :
    let y := executeChainTxn c pid InsuranceModule.dispatch (requestMetas pool receipt owner mkt flags) sg ix
    CompiledPercolator6Step w .insurance c y ∧ Appends w c y ∧
      Safe w pid pool keys rules auth₀ cap s y ∧ recOf y receipt = requested c pool mkt ix (recOf c receipt) := by
  have perm := List.perm_cons_erase ((safe.book.complete receipt).mpr ⟨R.recOwn, R.recSize, R.recMagic, R.bound⟩)
  have other := (List.nodup_cons.mp (perm.nodup_iff.mp safe.book.unique)).1
  have funded := receipt_funded safe.funds R.recSize extra
  obtain ⟨t, p, step, funds, push, _, rc, edit⟩ :=
    insurance_request_refines w s core token S signed auth funded R idle safe.global.insuranceLpSolvent.1 other
      (Nat.le_trans (Nat.le_add_right _ _) (safe.book.cover perm)) wr
  dsimp only
  erw [p.exec]
  refine ⟨step, push, preserve safe perm step funds ?_ (.inr edit), rc⟩
  have ne : pool ≠ receipt := S.key_ne (i := ⟨0, by simp [requestMetas]⟩) (j := ⟨1, by simp [requestMetas]⟩)
    (Fin.ne_of_val_ne (show 0 ≠ 1 by decide))
  have sh := p.shape receipt
  refine unchanged safe.book perm
    (fun k h => p.view k (fun hit => h (List.mem_singleton.mp hit))) ne ?_ ?_ ?_
  · exact ⟨sh.owner.trans R.recOwn, sh.size.trans R.recSize, rc ▸ R.recMagic, rc ▸ R.bound⟩
  · simp only [rc, requested]
  rw [rc]
  exact R.le

/-- Every prefix carries funding and six-program safety from the initial snapshot.
The program log records Insurance even though the Core projection has no live Core instruction. -/
theorem history (startSafe : Safe w pid pool keys rules auth₀ cap s start)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (tr : TraceLedger (Action P pid pool) start c log) :
    CompiledPercolator6Trace w (log.map Event.program) start c ∧
    LedgerTrace w start (log.map Event.core) c ∧ Safe w pid pool keys rules auth₀ cap s c := by
  induction tr with
  | nil => exact ⟨.refl _, .start, startSafe⟩
  | snoc _ act ih =>
    obtain ⟨compiled, ledger, safe⟩ := ih
    simp only [List.map_append, List.map_cons, List.map_nil]
    cases act with
    | cancel S signed auth tag valid mine ne wr extra =>
      obtain ⟨step, push, after, _⟩ := cancel_safe safe core token S signed auth tag valid mine ne wr extra
      exact ⟨compiled.step step, push ledger startSafe.funds, after⟩
    | request S signed auth R idle wr extra =>
      obtain ⟨step, push, after, _⟩ := request_safe safe core token S signed auth R idle wr extra
      exact ⟨compiled.step step, push ledger startSafe.funds, after⟩

/-- Cancel any existing request and replace it at the current slot. Both signed calls
extend the same history and the new cap is priced from the original snapshot. -/
theorem replace {cancel : ByteArray} {flags q : QueueShape} (startSafe : Safe w pid pool keys rules auth₀ cap s start)
    (core : pid ≠ w.progId) (token : pid ≠ splTokenProgId)
    (tr : TraceLedger (Action P pid pool) start c log)
    (S₁ : LocalTxSetup c (cancelMetas receipt owner flags) sg cancel pid)
    (S₂ : LocalTxSetup c (requestMetas pool receipt owner mkt q) sg ix pid)
    (signed : P.Signed sg) (auth : owner ∈ sg) (tag : byteArrayRead cancel 0 = 5)
    (R : RequestReady c pid pool receipt owner mkt ix)
    (wc : flags.receipt = true) (wr : q.receipt = true)
    (ec : Extras c receipt (cancelMetas receipt owner flags))
    (er : Extras c receipt (requestMetas pool receipt owner mkt q)) :
    let x := submit pid c (cancelMetas receipt owner flags) sg cancel
    let y := submit pid x (requestMetas pool receipt owner mkt q) sg ix
    let events := log ++ [⟨receipt, owner, cancel, c, x⟩, ⟨receipt, owner, ix, x, y⟩]
    TraceLedger (Action P pid pool) start y events ∧
      Safe w pid pool keys rules auth₀ cap s y ∧
      recOf y receipt = requested c pool mkt ix { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  have live := (history startSafe core token tr).2.2.funds
  obtain ⟨t₁, t₂, p, setup, ready, idle, second, rc⟩ := ins_buf_cancel_and_rerequest_exists S₁ S₂
    (receipt_funded live R.recSize ec)
    (receipt_funded live R.recSize er) signed auth tag R wc wr
  have ne : pool ≠ receipt := S₂.key_ne (i := ⟨0, by simp [requestMetas]⟩) (j := ⟨1, by simp [requestMetas]⟩)
    (Fin.ne_of_val_ne Nat.zero_ne_one)
  have first := tr.snoc (.cancel S₁ signed auth tag ⟨R.recOwn, R.recSize, R.recMagic, R.bound⟩ R.mine ne wc ec)
  dsimp only [submit] at first ⊢
  rw [p.exec] at first ⊢
  have next : Extras (commitTx c (cancelMetas receipt owner flags) sg t₁) receipt
      (requestMetas pool receipt owner mkt q) := by
    intro k writable other
    rw [p.view k (fun hit => other (List.mem_singleton.mp hit))]
    exact er k writable other
  have both := first.snoc (.request setup signed auth ready idle wr next)
  rw [List.append_assoc] at both
  exact ⟨both, (history startSafe core token both).2.2, second.exec.symm ▸ rc⟩

end Insurance
end Percolator.Verify.Promise6ProgCompiledRefinement
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompiledRefinement."
