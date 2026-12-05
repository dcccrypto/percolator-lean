/-
  Percolator.Verify.Promises
  Headline Plain-English User Product-Action Promises (P1–P12) & Full W1–W4 Lifts
  for `percolator-lean` v2:

    - Single-pass fold of `Spec.ChainStepSummary` over `PercolatorAgaveTrace`
      (embedding directly into `LeanSVM.Verify.ExtendedChainTrace` with:
        * W1 `MessageLayer.SanitizedTx` + `execMultiIxTx` + `multiIxTx_preserves_of_trace_inv`,
        * W2 `CpiPolicyAgave` arbitrary isolated external matchers on Op 23,
        * W3 `MessageLayer.AgaveExternalIxStep` + `agaveExternalIxStep_implies_extendedChainStep`,
        * W4 `ProgramDataExec.LoaderLinkedTrace` + `frozen_loaderLinkedTrace_certified_elf_refines`).

    - All 12+ Plain-English User Product-Action Headline Theorems:
        1.  `deposit_credited_and_vault_solvent`                    (Deposit / P7 custody)
        2.  `withdraw_above_im_in_one_tx`                           (Withdraw / P7 liveness + T2 auth)
        3.  `only_you_or_your_opted_in_matcher_can_trade`           (Trade / P10)
        4.  `trade_fee_and_funding_bounded`                         (Trade fees & Funding / P5)
        5.  `price_speed_limit_and_survival`                        (Hold a position / P3)
        6.  `cross_market_rug_isolation`                            (TRUE P1 — NO `hNoMktB`!)
        7.  `liquidation_only_below_mm_with_capped_fee`             (Liquidation / P2 + S1(a))
        8.  `adl_only_on_own_market_bankruptcy_and_value_bounded`   (TRUE whole-trace P4 + S1(a))
        9.  `winnings_paid_prorata_no_queue_jumping`                (Collecting winnings / P9)
        10. `outage_exit_bounded_slots_and_txs`                     (Oracle/exchange outage / P8)
        11. `lp_no_dilution_or_self_trade_drain`                    (Insurance / LP / AMM / Rewards / P11)
        12. `market_rules_frozen_no_admin`                          (No admin / frozen rules / P6)
        13. `account_balance_ledger_exact_and_bounded`              (Exact balance ledger / P12)
        14. `sanitized_multiIx_preserves_promises` &
            `frozen_loaderLinked_preserves_promises`                (W1 + W4 full lifts)

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 unconstrained existentials, 0 `UserSecurity.*` references.
-/
import Percolator.Verify.Spec
import Percolator.Verify.MainnetFacts
import Percolator.Verify.KernelSpecs
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T6ShareMath
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T9RewardModule
import Percolator.Verify.T10Rounding
import Percolator.Verify.Liveness

namespace Percolator.Verify.Promises

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec

/-! ===========================================================================
    SECTION 1: STEP SUMMARY INTERFACE, `PercolatorAgaveTrace` (W2/W3), & `ChainGlobalInv`
    =========================================================================== -/

/-- Extended single-step summary combining `Spec.ChainStepSummary` with the three
    1-line market lifecycle facts required for whole-trace folds:
    1. `noNoneToLiveMkt`: no step materializes a live `Market` out of an absent (`none`) account.
    2. `liveMktStayOrClose`: a live `Market` either stays live or transitions to `MAGIC_CLOSED`.
    3. `noDeficitWithoutShortfall`: `deficitMode` only flips from `0` to nonzero on a step that
       emits a `SettleRecord` with strictly positive own-market `shortfall > 0`. -/
structure PercolatorStepSummary (df : DeploymentFacts) (c1 c2 : Chain) (signers : List Pubkey) where
  core : Spec.ChainStepSummary df c1 c2 signers
  noNoneToLiveMkt :
    ∀ m a2, c1.accts m = none → c2.accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2
  liveMktStayOrClose :
    ∀ m a1, c1.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, c2.accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)
  noDeficitWithoutShortfall :
    ∀ m a1 a2, c1.accts m = some a1 → c2.accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ core.settleRecords, r.mktKey = m ∧ 0 < r.shortfall

/-- **Single-Line Dispatch Interface (`PercolatorDispatchStepSummary`)**:
    Bundled per-transaction soundness obligation discharged by `HandlerFrames.lean` for
    `Percolator.Program.dispatch` under Agave `AgaveTxBounds` and W2 `CpiPolicyAgave`
    (supporting `defaultCpiHandler` on all opcodes and ANY `CpiPolicyAgave` matcher on Op 23). -/
def PercolatorDispatchStepSummary (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) : Prop :=
  ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler),
    df.vaultPdaKey ∉ signers →
    AgaveTxBounds c metas signers ix →
    CpiPolicyAgave df.percProgId hCpi →
    (hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)) →
    Nonempty (PercolatorStepSummary df c
      (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi) signers)

/-- Projection from `PercolatorDispatchStepSummary` to raw `Spec.ChainStepSummary`. -/
theorem PercolatorDispatchStepSummary.toChainStepSummary
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler}
    (hNoVault : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hOp : hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)) :
    Nonempty (Spec.ChainStepSummary df c
      (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi) signers) := by
  rcases hDisp c metas signers ix hCpi hNoVault hB hPol hOp with ⟨w⟩
  exact ⟨w.core⟩

/-- Authorized inbound CPI PDAs (e.g. `oracle_adapter` & `reward_module` authority PDAs)
    are distinct from the DEX vault PDA (`MainnetFacts.mainnetAllowedInboundPdas_ne_vault`). -/
def InboundPdasAvoidVault (df : DeploymentFacts) (allowedInboundPdas : Pubkey → Prop) : Prop :=
  ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey

/-- Helper: under `ExtendedSignerOk` and `InboundPdasAvoidVault`, `df.vaultPdaKey` never signs. -/
theorem vaultPda_not_in_extendedSigners
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {signers : List Pubkey}
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers) :
    df.vaultPdaKey ∉ signers := fun hMem => by
  rcases hSign df.vaultPdaKey hMem with ⟨_, hOnCurve⟩ | ⟨hInb, _⟩
  · exact hOnCurve tcb.vaultPdaIsOffCurve
  · exact hAvoid df.vaultPdaKey hInb rfl

/-- Helper: a user `u` never signs any transaction in a trace if `¬ allowedSigners u`
    and `u` is either on-curve (`¬ tcb.isOffCurve u`) or excluded from `allowedInboundPdas`. -/
def UserNeverSigns {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (u : Pubkey) : Prop :=
  ¬ allowedSigners u ∧ (¬ tcb.isOffCurve u ∨ ¬ allowedInboundPdas u)

theorem userNeverSigns_not_mem_extended
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u : Pubkey} {signers : List Pubkey}
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers) :
    u ∉ signers := fun hMem => by
  rcases hSign u hMem with ⟨hAlw, _⟩ | ⟨hInb, hOff⟩
  · exact hU.1 hAlw
  · rcases hU.2 with hOn | hNotInb
    · exact hOn hOff
    · exact hNotInb hInb

/-- **Global Inductive Chain Invariant (`ChainGlobalInv`)**:
    Holds across every reachable state of `PercolatorAgaveTrace`, `SanitizedTx`/`execMultiIxTx` (W1),
    and frozen `LoaderLinkedTrace` (W4):
    1. 4-bucket global vault solvency (`C + I + R + F = V ≤ vaultTok.splAmount`),
    2. `rewardBps ≤ BPS_DEN` on every live market of `df.dexKey`,
    3. Receipt-share sum bound on every market (`∑ r.shares ≤ mkt.totalInsShares`),
    4. S1(a) `ChainMktNoBankruptcyNoAdl` and `ChainMktAdlProRataInv` on every live market. -/
def ChainGlobalInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ChainDexConserved df c ∧
  ChainDexMktRewBpsLe df c ∧
  ChainAllReceiptsBounded df c ∧
  (∀ m a, c.accts m = some a →
    ChainMktNoBankruptcyNoAdl df.percProgId a ∧ ChainMktAdlProRataInv df.percProgId a)

/-- **Percolator Agave Chain Step (`PercolatorAgaveStep`)**:
    Covers all 5 real Solana runtime transitions:
    - `tick`: arbitrary slot advance with unchanged accounts,
    - `externalTx` (**W3**): ANY external program `extProgId ≠ df.percProgId` obeying
      `MessageLayer.AgaveExternalIxStep` (System Program, SPL Token v1, third-party DeFi),
    - `targetTx`: top-level user transaction invoking `Program.dispatch` under `AgaveTxBounds`,
    - `inboundCpi`: authorized external program PDA (e.g. `oracle_adapter`, `reward_module`)
      invoking `Program.dispatch` via CPI,
    - `matcherTx` (**W2**): Op 23 (`tradeWithMatcher`) invoking `Program.dispatch` with ANY
      arbitrary external matcher program obeying `CpiPolicyAgave df.percProgId hCpi`. -/
inductive PercolatorAgaveStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → List Pubkey → Prop where
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c c' []
  | externalTx {c c' : Chain} (extProgId : Pubkey)
      (hNe : extProgId ≠ df.percProgId)
      (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c c') :
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c c' []
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) :
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix defaultCpiHandler)
        signers
  | inboundCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers) :
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix defaultCpiHandler)
        signers
  | matcherTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hPol : CpiPolicyAgave df.percProgId hCpi)
      (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers) :
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi)
        signers

/-- Multi-step Agave chain trace over `PercolatorAgaveStep`. -/
inductive PercolatorAgaveTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) :
      PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c c
  | step {c0 c1 c2 : Chain} {signers : List Pubkey}
      (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 c1)
      (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) :
      PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 c2

theorem PercolatorAgaveTrace.single {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 c1 : Chain} {signers : List Pubkey}
    (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c0 c1 signers) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 c1 :=
  PercolatorAgaveTrace.step (PercolatorAgaveTrace.refl c0) hS

theorem PercolatorAgaveTrace.trans {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 c1 c2 : Chain}
    (h1 : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 c1)
    (h2 : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c1 c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact PercolatorAgaveTrace.step ih hS

/-- Every `PercolatorAgaveStep` embeds directly into `LeanSVM.Verify.ExtendedChainStep`
    (deriving `externalTx` from W3 `agaveExternalIxStep_implies_extendedChainStep`). -/
theorem PercolatorAgaveStep.toExtendedChainStep
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c1 c2 : Chain} {signers : List Pubkey}
    (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) :
    ExtendedChainStep df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c1 c2 := by
  cases hS with
  | tick hSlot hAccts => exact ExtendedChainStep.tick hSlot hAccts
  | externalTx extProgId hNe hExt =>
    exact agaveExternalIxStep_implies_extendedChainStep hNe hExt
  | targetTx metas signers ix _ hSign =>
    exact ExtendedChainStep.targetTx c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) hSign
  | inboundCpi metas signers ix _ hSign =>
    exact ExtendedChainStep.inboundCpi c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) hSign
  | matcherTx metas signers ix hCpi hPol _ _ hSign =>
    exact ExtendedChainStep.inboundCpi c1 metas signers ix hCpi hPol hSign

/-- Every `PercolatorAgaveTrace` embeds directly into `LeanSVM.Verify.ExtendedChainTrace`. -/
theorem PercolatorAgaveTrace.toExtendedChainTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN) :
    ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | refl => exact ExtendedChainTrace.refl _
  | step _ hS ih => exact ExtendedChainTrace.step ih hS.toExtendedChainStep

/-- Helper: `UserNeverSigns` implies `u ∉ signers` for every `PercolatorAgaveStep`. -/
theorem PercolatorAgaveStep.user_not_signer
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c1 c2 : Chain} {signers : List Pubkey} {u : Pubkey}
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) :
    u ∉ signers := by
  cases hS with
  | tick _ _ => simp
  | externalTx _ _ _ => simp
  | targetTx _ _ _ _ hSign =>
    intro hMem; exact hU.1 (hSign u hMem).1
  | inboundCpi _ _ _ _ hSign =>
    exact userNeverSigns_not_mem_extended hU hSign
  | matcherTx _ _ _ _ _ _ _ hSign =>
    exact userNeverSigns_not_mem_extended hU hSign

/-! ===========================================================================
    SECTION 2: CONSTRUCTING `PercolatorStepSummary` FOR `tick` AND W3 `AgaveExternalIxStep`
    =========================================================================== -/

/-- No-op / `tick` `PercolatorStepSummary` when all accounts are unchanged. -/
def PercolatorStepSummary.ofAcctsEq (df : DeploymentFacts) {c1 c2 : Chain} (signers : List Pubkey)
    (hAccts : ∀ k, c2.accts k = c1.accts k) : PercolatorStepSummary df c1 c2 signers where
  core := ChainStepSummary.ofAcctsEq df signers hAccts
  noNoneToLiveMkt := fun m a2 h1 h2 => by rw [hAccts] at h2; rw [h1] at h2; cases h2
  liveMktStayOrClose := fun m a1 h1 hL => ⟨a1, by rw [hAccts]; exact h1, Or.inl hL⟩
  noDeficitWithoutShortfall := fun m a1 a2 h1 h2 _ _ h0 hNe => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact absurd h0 hNe

private theorem acctMagic_zero_of_allZero {a : ChainAcct}
    (hZ : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) :
    acctMagic a = 0 := by
  have hByte : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j => by
    by_cases hj : j < a.data.size
    · exact hZ j hj
    · unfold byteArrayRead; simp [hj]
  unfold acctMagic byteArrayReadU32
  rw [hByte 0, hByte 1, hByte 2, hByte 3]
  decide

private theorem magic_dex_ne_zero : MAGIC_DEX ≠ 0 := by decide
private theorem magic_market_ne_zero : MAGIC_MARKET ≠ 0 := by decide
private theorem magic_portfolio_ne_zero : MAGIC_PORTFOLIO ≠ 0 := by decide
private theorem magic_insurance_ne_zero : MAGIC_INSURANCE ≠ 0 := by decide
private theorem magic_closed_ne_zero : MAGIC_CLOSED ≠ 0 := by decide
private theorem magic_closed_ne_market : MAGIC_CLOSED ≠ MAGIC_MARKET := by decide
private theorem magic_closed_ne_portfolio : MAGIC_CLOSED ≠ MAGIC_PORTFOLIO := by decide

private theorem ext_percOwned_eq_with_lamports
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners : Pubkey → Prop} {extProgId : Pubkey} {c1 c2 : Chain}
    (hNe : extProgId ≠ df.percProgId)
    (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    {k : Pubkey} {a1 : ChainAcct} (h1 : c1.accts k = some a1) (hOwn : a1.owner = df.percProgId) :
    ∃ lam', a1.lamports.toNat ≤ lam'.toNat ∧ c2.accts k = some { a1 with lamports := lam' } :=
  hExt.ownerRule k a1 h1 (by rw [hOwn]; exact hNe.symm)

private theorem ext_live_backtrack
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners : Pubkey → Prop} {extProgId : Pubkey} {c1 c2 : Chain}
    (hNe : extProgId ≠ df.percProgId)
    (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    {k : Pubkey} {a2 : ChainAcct} (h2 : c2.accts k = some a2)
    (hOwn2 : a2.owner = df.percProgId) (hMagNz : acctMagic a2 ≠ 0) :
    ∃ a1 lam', c1.accts k = some a1 ∧ a1.owner = df.percProgId ∧
      a1.lamports.toNat ≤ lam'.toNat ∧ a2 = { a1 with lamports := lam' } := by
  cases h1 : c1.accts k with
  | none =>
    have hZ := hExt.assignZeroInit df.percProgId k a2 hNe.symm (Or.inl h1) h2 hOwn2
    exact absurd (acctMagic_zero_of_allZero hZ) hMagNz
  | some a1 =>
    by_cases hOwn1 : a1.owner = df.percProgId
    · obtain ⟨lam', hLam, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hOwn1
      rw [hPost] at h2; cases h2
      exact ⟨a1, lam', rfl, hOwn1, hLam, rfl⟩
    · have hZ := hExt.assignZeroInit df.percProgId k a2 hNe.symm (Or.inr ⟨a1, h1, hOwn1⟩) h2 hOwn2
      exact absurd (acctMagic_zero_of_allZero hZ) hMagNz

private theorem ext_splVault_preserved
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners : Pubkey → Prop} {extProgId : Pubkey} {c1 c2 : Chain}
    (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    {k : Pubkey} {vAcct : ChainAcct} (hGet : c1.accts k = some vAcct)
    (hInit : vAcct.isInitSplTokenV1) (hOwn : vAcct.splOwner = df.vaultPdaKey)
    (hDel : vAcct.splDelegateOpt = 0) :
    ∃ vAcct', c2.accts k = some vAcct' ∧ vAcct'.isInitSplTokenV1 ∧
      vAcct'.splMint = vAcct.splMint ∧ vAcct'.splOwner = vAcct.splOwner ∧
      vAcct'.splDelegateOpt = vAcct.splDelegateOpt ∧ vAcct'.splDelegate = vAcct.splDelegate ∧
      vAcct.splAmount.toNat ≤ vAcct'.splAmount.toNat := by
  have hCannot : ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners vAcct.splOwner :=
    Or.inl ⟨by rw [hOwn]; exact tcb.vaultPdaIsOffCurve, hOwn⟩
  by_cases hSpl : extProgId = splTokenProgId
  · obtain ⟨signers, hValid, hRule⟩ := hExt.splTokenRule hSpl
    rcases hRule k vAcct hGet hInit with hCred | hOwnIn | ⟨hDelNz, _⟩
    · exact hCred
    · exact absurd hCannot (hValid vAcct.splOwner hOwnIn)
    · exact absurd hDel hDelNz
  · obtain ⟨lam', _, hPost⟩ := hExt.ownerRule k vAcct hGet (by rw [hInit.1]; exact Ne.symm hSpl)
    exact ⟨{ vAcct with lamports := lam' }, hPost, hInit, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- **W3 External-Step Summary (`PercolatorStepSummary.ofAgaveExternalIxStep`)**:
    ANY external Solana program (`extProgId ≠ df.percProgId`) satisfying `AgaveExternalIxStep`
    (System Program, SPL Token v1, third-party DeFi) satisfies ALL 14 `Spec.ChainStepSummary`
    properties plus the 3 lifecycle properties with ZERO extra assumptions! -/
noncomputable def PercolatorStepSummary.ofAgaveExternalIxStep
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {extProgId : Pubkey} {c1 c2 : Chain}
    (hNe : extProgId ≠ df.percProgId)
    (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2) :
    PercolatorStepSummary df c1 c2 [] where
  core := {
    dexConservedPres := fun hCons _ => by
      rcases hCons with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩
      obtain ⟨lamD, _, hd2⟩ := ext_percOwned_eq_with_lamports hNe hExt hd hlive.1
      obtain ⟨v2, hv2, hinit2, hvm2, hvo2, hdel2, _, hAmtLe⟩ := ext_splVault_preserved hExt hv hinit hvo hdel
      exact ⟨hVt, { d with lamports := lamD }, v2, hd2, hlive, hm, hp, h4,
        hv2, hinit2, hvm2.trans hvm, hvo2.trans hvo, hdel2.trans hdel, Nat.le_trans hle hAmtLe⟩
    rewBpsLePres := fun hRew mKey a2 h2 hLive2 hDex2 => by
      obtain ⟨a1, _, h1, _, _, rfl⟩ := ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      exact hRew mKey a1 h1 hLive2 hDex2
    receiptsBoundedPres := fun hAll mKey => by
      refine ⟨fun rKey rAcct2 hR2 hLiveR2 hMkt2 hPos2 => ?_,
              fun rKeys mAcct2 hNodup hM2 hLiveM2 hAllR2 => ?_⟩
      · obtain ⟨rAcct1, _, hR1, _, _, rfl⟩ :=
          ext_live_backtrack hNe hExt hR2 hLiveR2.1 (by rw [hLiveR2.2.2]; exact magic_insurance_ne_zero)
        obtain ⟨mAcct1, hM1, hMState1⟩ := (hAll mKey).1 rKey rAcct1 hR1 hLiveR2 hMkt2 hPos2
        have hOwnM1 : mAcct1.owner = df.percProgId := by
          rcases hMState1 with hL | hC
          · exact hL.1
          · exact hC.1
        obtain ⟨lamM, _, hM2⟩ := ext_percOwned_eq_with_lamports hNe hExt hM1 hOwnM1
        exact ⟨{ mAcct1 with lamports := lamM }, hM2, hMState1⟩
      · obtain ⟨mAcct1, _, hM1, _, _, rfl⟩ :=
          ext_live_backtrack hNe hExt hM2 hLiveM2.1 (by rw [hLiveM2.2.2]; exact magic_market_ne_zero)
        have hAllR1 : ∀ rKey ∈ rKeys, ∃ rAcct1, c1.accts rKey = some rAcct1 ∧
            isLiveInsAcct df.percProgId rAcct1 ∧ acctInsMarket rAcct1 = mKey := by
          intro rKey hrk
          obtain ⟨rAcct2, hR2, hLiveR2, hMkt2⟩ := hAllR2 rKey hrk
          obtain ⟨rAcct1, _, hR1, _, _, rfl⟩ :=
            ext_live_backtrack hNe hExt hR2 hLiveR2.1 (by rw [hLiveR2.2.2]; exact magic_insurance_ne_zero)
          exact ⟨rAcct1, hR1, hLiveR2, hMkt2⟩
        have hEqMap : rKeys.map (fun rKey => (chainInsShares c2 rKey).toNat) =
            rKeys.map (fun rKey => (chainInsShares c1 rKey).toNat) := by
          apply List.map_congr_left
          intro rKey hrk
          obtain ⟨rAcct2, hR2, hLiveR2, _⟩ := hAllR2 rKey hrk
          obtain ⟨rAcct1, _, hR1, _, _, rfl⟩ :=
            ext_live_backtrack hNe hExt hR2 hLiveR2.1 (by rw [hLiveR2.2.2]; exact magic_insurance_ne_zero)
          unfold chainInsShares Chain.acctOrEmpty
          rw [hR1, hR2]; rfl
        rw [hEqMap]
        exact (hAll mKey).2 rKeys mAcct1 hNodup hM1 hLiveM2 hAllR1
    dirtyKeys := fun k => c2.accts k ≠ c1.accts k
    untouchedPres := fun k hNot => Classical.not_not.mp hNot
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2
      exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2
      exact fun _ _ => rfl
    closedAbsorbing := fun k a1 h1 hCl1 => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hCl1.1
      exact ⟨{ a1 with lamports := lam' }, hPost, hCl1⟩
    pflOwnerGated := fun pKey a1 h1 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      exact ⟨{ a1 with lamports := lam' }, hPost, hLive1, rfl, rfl, rfl⟩
    insOwnerGated := fun rKey a1 h1 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      exact ⟨{ a1 with lamports := lam' }, hPost, hLive1, rfl, rfl, rfl⟩
    insNavMonotone := fun mKey a1 a2 _ _ h1 h2 hLive1 _ _ _ => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 _ hNoBk1 _ hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'
      exact hNoBk1 hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ _ hAdl1 hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'
      exact hAdl1 hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 hLive1 _ _ _ _ _ => by
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2
      exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive1, hDex1, hOwn1⟩
      obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
      exact ⟨.noop, ⟨a1, { a1 with lamports := lam' }, h1, hPost, hLive1, hLive1,
        hDex1, hOwn1, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  }
  noNoneToLiveMkt := fun m a2 h1 h2 hLive2 => by
    have hZ := hExt.assignZeroInit df.percProgId m a2 hNe.symm (Or.inl h1) h2 hLive2.1
    exact magic_market_ne_zero (hLive2.2.2.symm.trans (acctMagic_zero_of_allZero hZ))
  liveMktStayOrClose := fun m a1 h1 hLive1 => by
    obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
    exact ⟨{ a1 with lamports := lam' }, hPost, Or.inl hLive1⟩
  noDeficitWithoutShortfall := fun m a1 a2 h1 h2 hLive1 _ h0 hNe0 => by
    obtain ⟨lam', _, hPost⟩ := ext_percOwned_eq_with_lamports hNe hExt h1 hLive1.1
    rw [hPost] at h2; cases h2; exact absurd h0 hNe0

/-- Every `PercolatorAgaveStep` yields a `PercolatorStepSummary`! -/
theorem PercolatorAgaveStep.stepSummary
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c1 c2 : Chain} {signers : List Pubkey}
    (hS : PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers) :
    Nonempty (PercolatorStepSummary df c1 c2 signers) := by
  cases hS with
  | tick _ hAccts =>
    exact ⟨PercolatorStepSummary.ofAcctsEq df [] (fun k => by rw [hAccts])⟩
  | externalTx extProgId hNe hExt =>
    exact ⟨PercolatorStepSummary.ofAgaveExternalIxStep df tcb hNe hExt⟩
  | targetTx metas signers ix hB hSign =>
    exact hDisp c1 metas signers ix defaultCpiHandler
      (fun hMem => (hSign df.vaultPdaKey hMem).2 tcb.vaultPdaIsOffCurve)
      hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) (Or.inl rfl)
  | inboundCpi metas signers ix hB hSign =>
    exact hDisp c1 metas signers ix defaultCpiHandler
      (vaultPda_not_in_extendedSigners hAvoid hSign)
      hB (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) (Or.inl rfl)
  | matcherTx metas signers ix hCpi hPol hOp23 hB hSign =>
    exact hDisp c1 metas signers ix hCpi
      (vaultPda_not_in_extendedSigners hAvoid hSign)
      hB hPol (Or.inr hOp23)

/-- Single-step preservation of `ChainGlobalInv` from `PercolatorStepSummary`. -/
theorem PercolatorStepSummary.preserves_globalInv
    {df : DeploymentFacts} {c1 c2 : Chain} {signers : List Pubkey}
    (w : PercolatorStepSummary df c1 c2 signers)
    (hInv : ChainGlobalInv df c1) :
    ChainGlobalInv df c2 := by
  rcases hInv with ⟨hCons, hRew, hRec, hMkts⟩
  refine ⟨w.core.dexConservedPres hCons hRew,
          w.core.rewBpsLePres hRew,
          w.core.receiptsBoundedPres hRec,
          fun m a2 h2 => ?_⟩
  cases h1 : c1.accts m with
  | none =>
    have hNotLive := w.noNoneToLiveMkt m a2 h1 h2
    exact ⟨fun hL => absurd hL hNotLive, fun hL => absurd hL hNotLive⟩
  | some a1 =>
    have ⟨hNoBk1, hAdl1⟩ := hMkts m a1 h1
    exact ⟨w.core.mktNoBankruptcyNoAdlPres m a1 a2 h1 h2 hRew hNoBk1 hAdl1,
           w.core.mktAdlProRataPres m a1 a2 h1 h2 hRew hNoBk1 hAdl1⟩

/-- Multi-step preservation of `ChainGlobalInv` over ANY `PercolatorAgaveTrace`. -/
theorem PercolatorAgaveTrace.preserves_globalInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0) :
    ChainGlobalInv df cN := by
  induction hTr with
  | refl => exact hInv0
  | step _ hS ih =>
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    exact w.preserves_globalInv ih

/-! ===========================================================================
    SECTION 3: SINGLE-PASS TRACE FOLD HELPERS (FROZEN BYTES, MARKET VALUE LEDGER,
               PORTFOLIO BOUNDED LEDGER, & INSURANCE LP MONOTONICITY)
    =========================================================================== -/

private theorem foldl_shortfall_eq_listSum (rs : List SettleRecord) (init : Nat) :
    rs.foldl (fun acc r => acc + r.shortfall) init = init + listSum (rs.map (·.shortfall)) := by
  induction rs generalizing init with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, listSum]
    rw [ih (init + r.shortfall)]; omega

private theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem listSum_eq_zero_of_all_zero (xs : List Nat) (h : ∀ x ∈ xs, x = 0) :
    listSum xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSum]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem all_zero_of_listSum_eq_zero (xs : List Nat) (h : listSum xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x rest ih =>
    simp only [listSum] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact ih (by omega) y hy'

/-- Permanence of `MAGIC_CLOSED` across ANY `PercolatorAgaveTrace`. -/
theorem closed_absorbing_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {k : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (h0 : c0.accts k = some a0) (hCl0 : isClosedAcct df.percProgId a0) :
    ∃ aN, cN.accts k = some aN ∧ isClosedAcct df.percProgId aN := by
  induction hTr with
  | refl => exact ⟨a0, h0, hCl0⟩
  | step _ hS ih =>
    obtain ⟨a1, h1, hCl1⟩ := ih
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    exact w.core.closedAbsorbing k a1 h1 hCl1

/-- Live-or-closed dichotomy for any `Market` across `PercolatorAgaveTrace`:
    if `mKey` starts live at `c0`, then at EVERY reachable state `cN`, EITHER `mKey` is still live
    with ALL `MktBirthFrozenOff` bytes identical to `a0`, OR `mKey` is permanently `isClosedAcct`! -/
theorem liveMkt_frozen_or_closed_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0) :
    (∃ aN, cN.accts mKey = some aN ∧ isLiveMktAcct df.percProgId aN ∧
      ∀ i, MktBirthFrozenOff i → byteArrayRead aN.data i = byteArrayRead a0.data i) ∨
    (∃ aN, cN.accts mKey = some aN ∧ isClosedAcct df.percProgId aN) := by
  induction hTr with
  | refl => exact Or.inl ⟨a0, h0, hLive0, fun _ _ => rfl⟩
  | step _ hS ih =>
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    rcases ih with ⟨a1, h1, hLive1, hFrz1⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨a2, h2, hLive2 | hCl2⟩ := w.liveMktStayOrClose mKey a1 h1 hLive1
      · have hFrz12 := w.core.mktBirthFrozen mKey a1 a2 h1 h2 hLive1 hLive2
        exact Or.inl ⟨a2, h2, hLive2, fun i hi => (hFrz12 i hi).trans (hFrz1 i hi)⟩
      · exact Or.inr ⟨a2, h2, hCl2⟩
    · exact Or.inr (w.core.closedAbsorbing mKey a1 h1 hCl1)

/-- Corollary: if `mKey` is live at BOTH `c0` and `cN`, ALL `MktBirthFrozenOff` bytes are
    permanently unchanged (`aN` matches `a0` on every birth-frozen market parameter)! -/
theorem liveMkt_birthFrozen_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    ∀ i, MktBirthFrozenOff i → byteArrayRead aN.data i = byteArrayRead a0.data i := by
  rcases liveMkt_frozen_or_closed_over_trace hDisp hAvoid hTr h0 hLive0 with
    ⟨aN', hN', _, hFrz⟩ | ⟨aN', hN', hCl⟩
  · rw [hN] at hN'; cases hN'; exact hFrz
  · rw [hN] at hN'; cases hN'
    exact absurd (hCl.2.2.symm.trans hLiveN.2.2) magic_closed_ne_market

/-- Permanent immutability of ALL `DexBirthFrozenOff` bytes on `df.dexKey` over ANY trace. -/
theorem dex_birthFrozen_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {d0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hd0 : c0.accts df.dexKey = some d0) :
    ∃ dN, cN.accts df.dexKey = some dN ∧ isLiveDexAcct df.percProgId dN ∧
      ∀ i, DexBirthFrozenOff i → byteArrayRead dN.data i = byteArrayRead d0.data i := by
  induction hTr with
  | refl =>
    rcases hInv0.1 with ⟨_, d', _, hd', hLive', _⟩
    rw [hd0] at hd'; cases hd'
    exact ⟨d0, hd0, hLive', fun _ _ => rfl⟩
  | step hTr1 hS ih =>
    have hInv1 := hTr1.preserves_globalInv hDisp hAvoid hInv0
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    have hInv2 := w.preserves_globalInv hInv1
    obtain ⟨d1, hd1, hLive1, hFrz1⟩ := ih
    rcases hInv2.1 with ⟨_, d2, _, hd2, _, _⟩
    have ⟨hLive2, hFrz12⟩ := w.core.dexBirthFrozen d1 d2 hd1 hd2 hLive1
    exact ⟨d2, hd2, hLive2, fun i hi => (hFrz12 i hi).trans (hFrz1 i hi)⟩

/-- **Cumulative Market Trace Ledger (`MktTraceLedger`)** for market `mKey` across `c0 →* cN`:
    Records EVERY `SettleRecord` and `MktValueEvent` on `mKey` (with ZERO dropped steps!),
    proving:
    1. Every `SettleRecord` has `r.mktKey = mKey ∧ r.valid` (`r.shortfall ≤ r.loss - r.posPnl - r.lockedMm`).
    2. Every `MktValueEvent` has `e.mktKey = mKey` and S1(a) `e.adlTriggered = true → 0 < e.shortfall`.
    3. P1/P4 shortfall coupling: `sumShortfall ≤ listSum (settleRecords.map (·.shortfall))`.
    4. Exact pure-`Nat` whole-trace value conservation identity:
       `sumHaircut + P⁺_N + R_0 + sumLoss = P⁺_0 + R_N + sumDust + sumGain + sumShortfall`.
    5. Zero-shortfall deficit-latch preservation: if `deficitMode_0 = 0` and all `settleRecords`
       have `shortfall = 0`, then `deficitMode_N = 0`. -/
structure MktTraceLedger (df : DeploymentFacts) (mKey : Pubkey) (c0 cN : Chain) where
  settleRecords : List SettleRecord
  events        : List MktValueEvent
  recordsOk     : ∀ r ∈ settleRecords, r.mktKey = mKey ∧ r.valid
  eventsOk      : ∀ e ∈ events, e.mktKey = mKey ∧ (e.adlTriggered = true → 0 < e.shortfall)
  shortfallLe   : listSum (events.map (·.shortfall)) ≤ listSum (settleRecords.map (·.shortfall))
  valueIdentity :
    ∀ a0 aN, c0.accts mKey = some a0 → cN.accts mKey = some aN →
      listSum (events.map (·.haircut)) + (acctMktTotalPosPnl aN).toNat + (acctMktRealizedPool a0).toNat +
        listSum (events.map (·.loss)) =
      (acctMktTotalPosPnl a0).toNat + (acctMktRealizedPool aN).toNat +
        listSum (events.map (·.dust)) + listSum (events.map (·.gain)) +
        listSum (events.map (·.shortfall))
  noDeficitIfNoShortfall :
    ∀ a0 aN, c0.accts mKey = some a0 → cN.accts mKey = some aN →
      acctMktDeficitMode a0 = 0 →
      (∀ r ∈ settleRecords, r.shortfall = 0) →
      acctMktDeficitMode aN = 0

/-- Single-pass fold producing a `MktTraceLedger` (or permanent `isClosedAcct`) for ANY market `B`
    starting live at `c0` across ANY `PercolatorAgaveTrace c0 cN` (with arbitrary interleaved txs
    on BOTH `B` AND any other markets `R`!). -/
theorem fold_mktTraceLedger_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hDex0 : acctMktDex a0 = df.dexKey) :
    (∃ aN, cN.accts mKey = some aN ∧ isLiveMktAcct df.percProgId aN ∧
      acctMktDex aN = df.dexKey ∧ Nonempty (MktTraceLedger df mKey c0 cN)) ∨
    (∃ aN, cN.accts mKey = some aN ∧ isClosedAcct df.percProgId aN) := by
  induction hTr with
  | refl =>
    left
    refine ⟨a0, h0, hLive0, hDex0, ⟨{
      settleRecords := []
      events := []
      recordsOk := fun _ h => by cases h
      eventsOk := fun _ h => by cases h
      shortfallLe := Nat.le_refl 0
      valueIdentity := fun a0' aN' h1 h2 => by
        rw [h0] at h1 h2; cases h1; cases h2; simp [listSum]
      noDeficitIfNoShortfall := fun a0' aN' h1 h2 hD _ => by
        rw [h0] at h1 h2; cases h1; cases h2; exact hD
    }⟩⟩
  | @step c1 c2 signers hTr1 hS ih =>
    have hInv1 := hTr1.preserves_globalInv hDisp hAvoid hInv0
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    rcases ih with ⟨a1, h1, hLive1, hDex1, ⟨L1⟩⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨a2, h2, hLive2 | hCl2⟩ := w.liveMktStayOrClose mKey a1 h1 hLive1
      · left
        have hFrz12 := w.core.mktBirthFrozen mKey a1 a2 h1 h2 hLive1 hLive2
        have hDex2 : acctMktDex a2 = df.dexKey :=
          (mktBirthFrozen_preserves_fields hFrz12).2.2.1.trans hDex1
        have ⟨hNoBk1, hAdl1⟩ := hInv1.2.2.2 mKey a1 h1
        obtain ⟨e, heSrc, heMkt, heValid⟩ :=
          w.core.mktValueConserved mKey a1 a2 h1 h2 hLive1 hLive2 hDex1 hInv1.2.1 hNoBk1 hAdl1
        let stepRecs := w.core.settleRecords.filter (fun r => r.mktKey == mKey)
        have hStepRecsOk : ∀ r ∈ stepRecs, r.mktKey = mKey ∧ r.valid := by
          intro r hr
          rw [List.mem_filter] at hr
          exact ⟨beq_iff_eq.mp hr.2, w.core.settleRecordsValid r hr.1⟩
        have heShortLe : e.shortfall ≤ listSum (stepRecs.map (·.shortfall)) := by
          rcases heSrc with heIn | heZero
          · have hFold := w.core.mktShortfallFromSettle e heIn
            rw [heMkt] at hFold
            rw [foldl_shortfall_eq_listSum stepRecs 0, Nat.zero_add] at hFold
            exact hFold
          · rw [heZero]; exact Nat.zero_le _
        have hVal1 := L1.valueIdentity a0 a1 h0 h1
        have hVal12 := heValid.2
        refine ⟨a2, h2, hLive2, hDex2, ⟨{
          settleRecords := L1.settleRecords ++ stepRecs
          events := L1.events ++ [e]
          recordsOk := fun r hr => by
            rcases List.mem_append.mp hr with hL | hR
            · exact L1.recordsOk r hL
            · exact hStepRecsOk r hR
          eventsOk := fun ev hev => by
            rcases List.mem_append.mp hev with hL | hR
            · exact L1.eventsOk ev hL
            · have hEq : ev = e := List.mem_singleton.mp hR
              subst hEq; exact ⟨heMkt, heValid.1⟩
          shortfallLe := by
            rw [List.map_append, List.map_append, listSum_append, listSum_append]
            simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
            exact Nat.add_le_add L1.shortfallLe heShortLe
          valueIdentity := fun a0' a2' h0' h2' => by
            rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            simp only [List.map_append, List.map_cons, List.map_nil, listSum_append, listSum, Nat.add_zero]
            omega
          noDeficitIfNoShortfall := fun a0' a2' h0' h2' hDef0 hAllZ => by
            rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            have hDef1 : acctMktDeficitMode a1 = 0 :=
              L1.noDeficitIfNoShortfall a0 a1 h0 h1 hDef0
                (fun r hr => hAllZ r (List.mem_append_left stepRecs hr))
            exact Classical.byContradiction fun hDef2Ne => by
              obtain ⟨r, hrIn, hrMkt, hrPos⟩ :=
                w.noDeficitWithoutShortfall mKey a1 a2 h1 h2 hLive1 hLive2 hDef1 hDef2Ne
              have hrStep : r ∈ stepRecs :=
                List.mem_filter.mpr ⟨hrIn, beq_iff_eq.mpr hrMkt⟩
              have hrZero := hAllZ r (List.mem_append_right L1.settleRecords hrStep)
              omega
        }⟩⟩
      · exact Or.inr ⟨a2, h2, hCl2⟩
    · exact Or.inr (w.core.closedAbsorbing mKey a1 h1 hCl1)

/-- **Per-Portfolio Ledger Entry (`PortfolioLedgerEntry`)**:
    Captures one atomic step `cBefore → cAfter` with `signers` and its non-tautological
    `Spec.BoundedStepEvent` (ZERO arbitrary `capDelta`!). -/
structure PortfolioLedgerEntry where
  cBefore : Chain
  cAfter  : Chain
  signers : List Pubkey
  event   : BoundedStepEvent

/-- Exact signed collateral delta for one step on `pKey` (determined solely by chain states). -/
def entryCapDelta (pKey : Pubkey) (c1 c2 : Chain) : Int :=
  (chainPflTotalCap c2 pKey : Int) - (chainPflTotalCap c1 pKey : Int)

/-- Cumulative net collateral delta across a list of `PortfolioLedgerEntry`s. -/
def traceNetDelta (pKey : Pubkey) : List PortfolioLedgerEntry → Int
  | [] => 0
  | e :: rest => entryCapDelta pKey e.cBefore e.cAfter + traceNetDelta pKey rest

theorem traceNetDelta_append (pKey : Pubkey) (xs ys : List PortfolioLedgerEntry) :
    traceNetDelta pKey (xs ++ ys) = traceNetDelta pKey xs + traceNetDelta pKey ys := by
  induction xs with
  | nil => simp [traceNetDelta]
  | cons e rest ih => simp [traceNetDelta, ih, Int.add_assoc]

/-- **Bounded Per-Portfolio Ledger Chain (`BoundedLedgerChain`)**:
    Inductive proof that EVERY step from `c0` to `cN` on portfolio `pKey` (owned by `u`)
    is explained by an active, compiled-verified `Spec.BoundedEventValid` entry (never `.closedFlat`). -/
inductive BoundedLedgerChain (df : DeploymentFacts) (u pKey : Pubkey) :
    Chain → Chain → List PortfolioLedgerEntry → Prop where
  | nil (c : Chain) : BoundedLedgerChain df u pKey c c []
  | cons {c0 c1 cN : Chain} {e : PortfolioLedgerEntry} {rest : List PortfolioLedgerEntry}
      (hPre : e.cBefore = c0) (hPost : e.cAfter = c1)
      (hValid : BoundedEventValid df u pKey c0 c1 e.signers e.event)
      (hNotClosed : e.event ≠ .closedFlat)
      (hRest : BoundedLedgerChain df u pKey c1 cN rest) :
      BoundedLedgerChain df u pKey c0 cN (e :: rest)

theorem BoundedLedgerChain.append {df : DeploymentFacts} {u pKey : Pubkey}
    {c0 c1 c2 : Chain} {xs ys : List PortfolioLedgerEntry}
    (h1 : BoundedLedgerChain df u pKey c0 c1 xs)
    (h2 : BoundedLedgerChain df u pKey c1 c2 ys) :
    BoundedLedgerChain df u pKey c0 c2 (xs ++ ys) := by
  induction h1 with
  | nil => exact h2
  | cons hPre hPost hValid hNC _ ih =>
    exact BoundedLedgerChain.cons hPre hPost hValid hNC (ih h2)

/-- **Exact Telescoping Theorem (`BoundedLedgerChain.telescopes`)**:
    Total portfolio collateral change `(totalCap_N : Int) - (totalCap_0 : Int)` equals
    `traceNetDelta pKey entries` EXACTLY! -/
theorem BoundedLedgerChain.telescopes {df : DeploymentFacts} {u pKey : Pubkey}
    {c0 cN : Chain} {entries : List PortfolioLedgerEntry}
    (hChain : BoundedLedgerChain df u pKey c0 cN entries) :
    (chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) =
      traceNetDelta pKey entries := by
  induction hChain with
  | nil c => simp [traceNetDelta]
  | @cons c0 c1 cN e rest hPre hPost _ _ _ ih =>
    simp only [traceNetDelta, hPre, hPost, entryCapDelta]
    omega

/-- Every entry inside a `BoundedLedgerChain` satisfies `BoundedEventValid` and `event ≠ .closedFlat`. -/
theorem BoundedLedgerChain.all_valid {df : DeploymentFacts} {u pKey : Pubkey}
    {c0 cN : Chain} {entries : List PortfolioLedgerEntry}
    (hChain : BoundedLedgerChain df u pKey c0 cN entries) :
    ∀ e ∈ entries, BoundedEventValid df u pKey e.cBefore e.cAfter e.signers e.event ∧
      e.event ≠ .closedFlat := by
  induction hChain with
  | nil => intro _ hm; cases hm
  | cons hPre hPost hValid hNC _ ih =>
    intro e' hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hPre, hPost]; exact ⟨hValid, hNC⟩
    · exact ih e' hm'

/-- Helper: any active (non-`.closedFlat`) `BoundedEventValid` preserves `ChainActivePflOk`. -/
theorem boundedEventValid_preserves_active
    {df : DeploymentFacts} {u pKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {ev : BoundedStepEvent}
    (hValid : BoundedEventValid df u pKey c1 c2 signers ev)
    (hNotClosed : ev ≠ .closedFlat) :
    ChainActivePflOk df u pKey c2 := by
  cases ev with
  | noop =>
    rcases hValid with ⟨_, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | deposit _ =>
    rcases hValid with ⟨_, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | withdraw _ =>
    rcases hValid with ⟨_, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | refreshLeg _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | signedTrade _ _ _ _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | matcherTrade _ _ _ _ _ _ _ =>
    rcases hValid with ⟨_, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | liquidation _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | clearDeadLeg _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | forceClosePair _ _ _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, _, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | claimResolved _ _ _ _ _ _ =>
    rcases hValid with ⟨_, _, _, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩
    exact ⟨a2, h2, hL2, hD2, hO2⟩
  | closedFlat => exact absurd rfl hNotClosed

/-- Fold a `BoundedLedgerChain` (or permanent `ChainClosedPflOk`) for ANY active portfolio
    over ANY `PercolatorAgaveTrace c0 cN` (optionally tracking `u ∉ signers` per entry). -/
theorem fold_boundedLedgerChain_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0) :
    (ChainActivePflOk df u pKey cN ∧
      ∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
        (UserNeverSigns tcb allowedSigners allowedInboundPdas u →
          ∀ e ∈ entries, u ∉ e.signers)) ∨
    ChainClosedPflOk df pKey cN := by
  induction hTr with
  | refl =>
    exact Or.inl ⟨hAct0, [], BoundedLedgerChain.nil c0, fun _ _ h => by cases h⟩
  | @step c1 c2 signers hTr1 hS ih =>
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    rcases ih with ⟨hAct1, entries1, hChain1, hNoSig1⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨ev, hValid⟩ := w.core.pflBoundedEvent u pKey hAct1
      by_cases hCl : ev = .closedFlat
      · subst hCl
        rcases hValid with ⟨_, _, a2, _, h2, _, _, _, _, hCl2⟩
        exact Or.inr ⟨a2, h2, hCl2⟩
      · have hAct2 := boundedEventValid_preserves_active hValid hCl
        let e : PortfolioLedgerEntry := ⟨c1, c2, signers, ev⟩
        have hStepChain : BoundedLedgerChain df u pKey c1 c2 [e] :=
          BoundedLedgerChain.cons rfl rfl hValid hCl (BoundedLedgerChain.nil c2)
        refine Or.inl ⟨hAct2, entries1 ++ [e], hChain1.append hStepChain, fun hU e' he' => ?_⟩
        rcases List.mem_append.mp he' with hL | hR
        · exact hNoSig1 hU e' hL
        · have hEq : e' = e := List.mem_singleton.mp hR
          subst hEq; exact hS.user_not_signer hU
    · exact Or.inr (w.core.closedAbsorbing pKey a1 h1 hCl1)

/-- Corollary: if `pKey` is active at BOTH `c0` and `cN`, it NEVER closed along the trace
    and has an exact `BoundedLedgerChain`! -/
theorem fold_boundedLedgerChain_of_active
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0)
    (hActN : ChainActivePflOk df u pKey cN) :
    ∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
      (UserNeverSigns tcb allowedSigners allowedInboundPdas u →
        ∀ e ∈ entries, u ∉ e.signers) := by
  rcases fold_boundedLedgerChain_or_closed hDisp hAvoid hTr hAct0 with ⟨_, hRes⟩ | ⟨aN', hN', hCl⟩
  · exact hRes
  · rcases hActN with ⟨aN, hN, hLiveN, _, _⟩
    rw [hN] at hN'; cases hN'
    exact absurd (hCl.2.2.symm.trans hLiveN.2.2) magic_closed_ne_portfolio

/-- Non-signing portfolio owner-gating across ANY `PercolatorAgaveTrace`:
    without `u`'s signature, `pKey` NEVER closes and `owner`, `dex`, and `matcherCtx` NEVER change! -/
theorem pfl_ownerGated_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (h0 : c0.accts pKey = some a0) (hLive0 : isLivePflAcct df.percProgId a0)
    (hDex0 : acctPflDex a0 = df.dexKey) (hOwn0 : acctPflOwner a0 = u) :
    ∃ aN, cN.accts pKey = some aN ∧ isLivePflAcct df.percProgId aN ∧
      acctPflOwner aN = u ∧ acctPflDex aN = df.dexKey ∧
      acctPflMatcherCtx aN = acctPflMatcherCtx a0 := by
  induction hTr with
  | refl => exact ⟨a0, h0, hLive0, hOwn0, hDex0, rfl⟩
  | @step c1 c2 signers _ hS ih =>
    obtain ⟨a1, h1, hLive1, hOwn1, hDex1, hMc1⟩ := ih
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    have hNotSig : acctPflOwner a1 ∉ signers := by rw [hOwn1]; exact hS.user_not_signer hU
    obtain ⟨a2, h2, hLive2, hOwn2, hDex2, hMc2⟩ := w.core.pflOwnerGated pKey a1 h1 hLive1 hNotSig
    exact ⟨a2, h2, hLive2, hOwn2.trans hOwn1, hDex2.trans hDex1, hMc2.trans hMc1⟩

/-- Non-signing insurance receipt owner-gating across ANY `PercolatorAgaveTrace`:
    without `u`'s signature, `rKey` NEVER closes and `owner`, `market`, and `shares` NEVER change! -/
theorem ins_ownerGated_over_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u mKey rKey : Pubkey} {r0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (h0 : c0.accts rKey = some r0) (hLive0 : isLiveInsAcct df.percProgId r0)
    (hOwn0 : acctInsOwner r0 = u) (hMkt0 : acctInsMarket r0 = mKey) :
    ∃ rN, cN.accts rKey = some rN ∧ isLiveInsAcct df.percProgId rN ∧
      acctInsOwner rN = u ∧ acctInsMarket rN = mKey ∧
      acctInsShares rN = acctInsShares r0 := by
  induction hTr with
  | refl => exact ⟨r0, h0, hLive0, hOwn0, hMkt0, rfl⟩
  | @step c1 c2 signers _ hS ih =>
    obtain ⟨r1, h1, hLive1, hOwn1, hMkt1, hSh1⟩ := ih
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    have hNotSig : acctInsOwner r1 ∉ signers := by rw [hOwn1]; exact hS.user_not_signer hU
    obtain ⟨r2, h2, hLive2, hOwn2, hMkt2, hSh2⟩ := w.core.insOwnerGated rKey r1 h1 hLive1 hNotSig
    exact ⟨r2, h2, hLive2, hOwn2.trans hOwn1, hMkt2.trans hMkt1, hSh2.trans hSh1⟩

/-! ===========================================================================
    SECTION 4: ALL 13 PLAIN-ENGLISH USER PRODUCT-ACTION HEADLINE THEOREMS (P1–P12)
    =========================================================================== -/

/-! #### 1. Deposit / Custody (P7 Solvency + Prize 3 Idle Protection) -/

/-- **PROMISE 1 — Deposit & Vault Custody (`deposit_credited_and_vault_solvent`)**:
    Across ANY Agave trace (arbitrary interleaved trades, oracle updates, liquidations,
    external matcher CPIs under `CpiPolicyAgave`, and external SPL/System transactions):
    1. **Global 4-bucket vault solvency holds at every reachable state**:
       `C_tot + I_tot + R_tot + F_tot = V ≤ vaultTok.splAmount`, backed by the off-curve
       vault PDA with no SPL delegate.
    2. **Idle non-signing user funds are strictly protected**:
       for any non-signing user `u` with `matcherCtx = 0` and all 8 leg slots inactive,
       their portfolio stays live with identical `owner`, `dex`, `matcherCtx = 0`, all 8 legs
       inactive, and non-decreasing deposited capital (`cap₀ ≤ capₙ`). -/
theorem deposit_credited_and_vault_solvent
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0) :
    ChainDexConserved df cN ∧
    (∀ (u pKey : Pubkey) (a0 : ChainAcct),
      UserNeverSigns tcb allowedSigners allowedInboundPdas u →
      c0.accts pKey = some a0 →
      isLivePflAcct df.percProgId a0 →
      acctPflDex a0 = df.dexKey →
      acctPflOwner a0 = u →
      acctPflMatcherCtx a0 = Pubkey.zero →
      (∀ i < MAX_LEGS.toNat, acctLegActive a0 i = 0) →
      ∃ aN, cN.accts pKey = some aN ∧ isLivePflAcct df.percProgId aN ∧
        acctPflOwner aN = u ∧ acctPflDex aN = df.dexKey ∧
        acctPflMatcherCtx aN = Pubkey.zero ∧
        (acctPflCapital a0).toNat ≤ (acctPflCapital aN).toNat ∧
        (∀ i < MAX_LEGS.toNat, acctLegActive aN i = 0)) := by
  refine ⟨(hTr.preserves_globalInv hDisp hAvoid hInv0).1, ?_⟩
  intro u pKey a0 hU h0 hLive0 hDex0 hOwn0 hMc0 hNoLegs0
  induction hTr with
  | refl =>
    exact ⟨a0, h0, hLive0, hOwn0, hDex0, hMc0, Nat.le_refl _, hNoLegs0⟩
  | @step c1 c2 signers _ hS ih =>
    obtain ⟨a1, h1, hLive1, hOwn1, hDex1, hMc1, hCapLe1, hNoLegs1⟩ := ih
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    have hNoSig : u ∉ signers := hS.user_not_signer hU
    have hAct1 : ChainActivePflOk df u pKey c1 := ⟨a1, h1, hLive1, hDex1, hOwn1⟩
    obtain ⟨ev, hValid⟩ := w.core.pflBoundedEvent u pKey hAct1
    have hMcChain1 : chainPflMatcherCtx c1 pKey = Pubkey.zero := by
      unfold chainPflMatcherCtx Chain.acctOrEmpty; rw [h1]; exact hMc1
    have hLegsChain1 : ∀ i < MAX_LEGS.toNat, chainLegActive c1 pKey i = 0 := fun i hi => by
      unfold chainLegActive Chain.acctOrEmpty; rw [h1]; exact hNoLegs1 i hi
    have ⟨hCap12, hLegs2⟩ :=
      boundedEvent_idle_nonSigner_capital_mono hNoSig hMcChain1 hLegsChain1 hValid
    obtain ⟨a2, h2, hLive2, hOwn2, hDex2, hMc2⟩ :=
      w.core.pflOwnerGated pKey a1 h1 hLive1 (by rw [hOwn1]; exact hNoSig)
    have hCap12' : (acctPflCapital a1).toNat ≤ (acctPflCapital a2).toNat := by
      unfold chainPflCapital Chain.acctOrEmpty at hCap12
      rw [h1, h2] at hCap12; exact hCap12
    have hLegs2' : ∀ i < MAX_LEGS.toNat, acctLegActive a2 i = 0 := fun i hi => by
      have h := hLegs2 i hi
      unfold chainLegActive Chain.acctOrEmpty at h; rw [h2] at h; exact h
    exact ⟨a2, h2, hLive2, hOwn2.trans hOwn1, hDex2.trans hDex1, hMc2.trans hMc1,
      Nat.le_trans hCapLe1 hCap12', hLegs2'⟩

/-! #### 2. Withdraw (P7 Single-Tx Liveness + T2 Outflow Authorization) -/

/-- **PROMISE 2 — Withdraw Above Initial Margin in One Transaction (`withdraw_above_im_in_one_tx`)**:
    Combines `Liveness.p7_sanitized_withdraw_tx_exists` + `Liveness.p7_chain_withdraw_tx_exists` +
    `T2.op7_withdraw_outflow_authorized`:
    1. From ANY solvent `ChainWithdrawReady` state (0..8 fresh legs, `totCap - amount ≥ totalIm`),
       a user `u` with valid Ed25519 signature has a concrete `SanitizedTx` withdrawing `amount`
       in ONE transaction (`cap' = cap - amount`, `destTok' = destTok + amount`,
       `vault' = vault - amount`), with zero revert.
    2. Conversely, EVERY succeeding compiled `Program.handleWithdrawCollateral` execution requires
       `owner` to sign and pins `owner = pfl.owner`, `dex = pfl.dex`, `vaultPda = dex.vaultPda`,
       `mint = dex.quoteMint`, `tokProg = splTokenProgId`, `destTok ≠ vaultPda`, and `0 < amount`. -/
theorem withdraw_above_im_in_one_tx
    {verifySig : Ed25519Verifier} {msgBytes sig : ByteArray}
    {c : Chain} {progId dexKey pKey u destTokKey mintKey vaultKey : Pubkey}
    {trailMktKeys : List Pubkey} {amount : UInt64}
    {dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct}
    (hReady : Liveness.ChainWithdrawReady c progId dexKey pKey u destTokKey mintKey vaultKey
                trailMktKeys amount dexAcct pflAcct destTok mintAcct vaultTok)
    (hProgFresh : progId ∉ (dexKey :: pKey :: u :: destTokKey :: mintKey :: vaultKey :: splTokenProgId :: trailMktKeys))
    (hSig : verifySig u msgBytes sig) :
    (∃ (msg : SolanaMessage) (cix : CompiledIx),
      SanitizedTx verifySig msgBytes c msg [sig] ∧
      msg.instructions = [cix] ∧
      msgSigners msg = [u] ∧
      ixProgramId msg cix = progId ∧
      toTxAccMetas msg cix = Liveness.withdrawMetas dexKey pKey u destTokKey mintKey vaultKey trailMktKeys ∧
      cix.data = Liveness.withdrawIx amount ∧
      (∃ sPost, Program.dispatch ACC_MEM_LO
        (serializeTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data (ixProgramId msg cix)) = .ok () sPost) ∧
      let c' := executeChainTxn c (ixProgramId msg cix) Program.dispatch (toTxAccMetas msg cix) (msgSigners msg) cix.data
      Liveness.chainPflCapital c' pKey = Liveness.chainPflCapital c pKey - amount ∧
      (∃ destA', c'.accts destTokKey = some destA' ∧ destA'.splAmount = destTok.splAmount + amount) ∧
      (∃ vaultA', c'.accts vaultKey = some vaultA' ∧ vaultA'.splAmount = vaultTok.splAmount - amount)) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      Program.handleWithdrawCollateral input s = .ok () s' →
      ∃ (dex pfl owner destTokA mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pId : Ptr) (amt : UInt64),
        parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTokA, mint, vaultPda, tokProg, ix, pId) s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
        accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
        accKey s tokProg = splTokenProgId ∧
        accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        accKey s destTokA ≠ accKey s vaultPda ∧
        amt = s.readU64 (ix.ptr + 1) ∧
        0 < amt.toNat) :=
  ⟨Liveness.p7_sanitized_withdraw_tx_exists hReady hProgFresh hSig,
   fun _ _ _ hOk => T2.op7_withdraw_outflow_authorized hOk⟩

/-! #### 3. Trade Authorization (P10) -/

/-- Classification of every legitimate non-signer event on a portfolio `pKey`:
    either no-op/deposit, opted-in LP `matcherTrade` (`matcherCtx ≠ 0`, `bounds.valid`),
    below-MM `liquidation`, own-market `refreshLeg`/`clearDeadLeg`, or post-`exitWindow`
    `forceClosePair` / `claimResolved`. -/
def NonSignerStepAllowed (pKey : Pubkey) (e : PortfolioLedgerEntry) : Prop :=
  match e.event with
  | .noop => True
  | .deposit _ => True
  | .matcherTrade _ _ bounds _ _ _ isTaker =>
      isTaker = false ∧ bounds.valid ∧ chainPflMatcherCtx e.cBefore pKey ≠ Pubkey.zero
  | .liquidation mktKey _ rec liq =>
      rec.mktKey = mktKey ∧ rec.valid ∧ liq.valid
  | .refreshLeg mktKey _ rec _ =>
      rec.mktKey = mktKey ∧ rec.valid
  | .clearDeadLeg mktKey _ rec _ =>
      rec.mktKey = mktKey ∧ rec.valid
  | .forceClosePair mktKey _ rec _ windDownSlot exitWindow =>
      rec.mktKey = mktKey ∧ rec.valid ∧ windDownSlot + exitWindow ≤ e.cBefore.slot.toNat
  | .claimResolved _ _ posPnl resNum resDen payout =>
      payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen)
  | .withdraw _ => False
  | .signedTrade _ _ _ _ _ _ _ => False
  | .closedFlat => False

/-- **PROMISE 3 — Trade & Portfolio Authority (`only_you_or_your_opted_in_matcher_can_trade`)**:
    Without user `u`'s signature across ANY `PercolatorAgaveTrace c0 cN`:
    1. `u`'s portfolio stays live with permanently unchanged `owner`, `dex`, and `matcherCtx`.
    2. Every single step in the portfolio's exact `BoundedLedgerChain` satisfies
       `NonSignerStepAllowed`: NO withdrawal, NO signed trade, NO taker matcher trade,
       and NO account closure can EVER execute! Any leg-byte change or collateral decrease
       can ONLY come from:
       - `u`'s opted-in `matcherCtx ≠ 0` LP fill (bounded by `MatcherFillBounds.valid`),
       - below-MM liquidation (`CompiledLiqTriggerAndFee.valid`),
       - own-market `RefreshLeg`/`ClearDeadLeg` (bounded by `-(freeCap + leg.lockedMm)`), or
       - post-`exitWindow` `WindDown` force-close / `Resolved` claim. -/
theorem only_you_or_your_opted_in_matcher_can_trade
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (h0 : c0.accts pKey = some a0) (hLive0 : isLivePflAcct df.percProgId a0)
    (hDex0 : acctPflDex a0 = df.dexKey) (hOwn0 : acctPflOwner a0 = u) :
    (∃ aN, cN.accts pKey = some aN ∧ isLivePflAcct df.percProgId aN ∧
      acctPflOwner aN = u ∧ acctPflDex aN = df.dexKey ∧
      acctPflMatcherCtx aN = acctPflMatcherCtx a0) ∧
    (∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
      ∀ e ∈ entries, NonSignerStepAllowed pKey e) := by
  have hGated := pfl_ownerGated_over_trace hDisp hAvoid hTr hU h0 hLive0 hDex0 hOwn0
  obtain ⟨aN, hN, hLiveN, hOwnN, hDexN, hMcN⟩ := hGated
  have hAct0 : ChainActivePflOk df u pKey c0 := ⟨a0, h0, hLive0, hDex0, hOwn0⟩
  have hActN : ChainActivePflOk df u pKey cN := ⟨aN, hN, hLiveN, hDexN, hOwnN⟩
  obtain ⟨entries, hChain, hNoSigs⟩ := fold_boundedLedgerChain_of_active hDisp hAvoid hTr hAct0 hActN
  refine ⟨⟨aN, hN, hLiveN, hOwnN, hDexN, hMcN⟩, entries, hChain, fun e he => ?_⟩
  have ⟨hVal, hNC⟩ := hChain.all_valid e he
  have hNoSig := hNoSigs hU e he
  unfold NonSignerStepAllowed
  cases hEv : e.event with
  | noop => trivial
  | deposit _ => trivial
  | withdraw _ => rw [hEv] at hVal; exact absurd hVal.1 hNoSig
  | refreshLeg mktKey _ rec _ =>
    rw [hEv] at hVal; exact ⟨hVal.2.1, hVal.2.2.1⟩
  | signedTrade _ _ _ _ _ _ _ => rw [hEv] at hVal; exact absurd hVal.1 hNoSig
  | matcherTrade mktKey mode bounds fee sp sr isTaker =>
    rw [hEv] at hVal
    rcases hVal with ⟨_, hBnd, a1, _, h1, _, _, _, _, _, hTak, hLp, _⟩
    cases isTaker
    · refine ⟨rfl, hBnd, ?_⟩
      unfold chainPflMatcherCtx Chain.acctOrEmpty; rw [h1]; exact hLp rfl
    · exact absurd (hTak rfl) hNoSig
  | liquidation mktKey _ rec liq =>
    rw [hEv] at hVal; exact ⟨hVal.2.1, hVal.2.2.1, hVal.2.2.2.1⟩
  | clearDeadLeg mktKey _ rec _ =>
    rw [hEv] at hVal; exact ⟨hVal.2.1, hVal.2.2.1⟩
  | forceClosePair mktKey _ rec _ wd ew =>
    rw [hEv] at hVal; exact ⟨hVal.2.1, hVal.2.2.1, hVal.2.2.2.1⟩
  | claimResolved _ _ posPnl resNum resDen payout =>
    rw [hEv] at hVal; exact hVal.2.1
  | closedFlat => exact absurd hEv hNC

/-! #### 4. Trade Fees & Built-In Funding Bounds (P5 / S2) -/

/-- **PROMISE 4 — Trade Fee & Funding Rate Bounds (`trade_fee_and_funding_bounded`)**:
    1. Across ANY `PercolatorAgaveTrace c0 cN` from `ChainGlobalInv df c0`, on every live market
       `mKey`: `tradeFeeBps`, `rewardBps`, `fundingCfg`, and `rewardRecipient` are permanently
       frozen at their birth values, AND `rewardBps ≤ BPS_DEN`.
    2. Directly on compiled `Program.creditTradeFee` (`T10.compiled_creditTradeFee_s2_exact_split_and_conservation`):
       every trade fee splits exactly into `rewFee = ⌊totalFee * rewardBps / 10_000⌋` (rewards)
       and `remFee = totalFee - rewFee` (insurance), conserving all 4 DEX buckets.
    3. Directly on compiled `Program.checkFundingCfg` (`T5.checkFundingCfg_ok_spec`) and
       `Program.computeBuiltInFunding` (`KernelSpecs.kernel_computeBuiltInFunding_spec`):
       per-slot funding is bounded by `remBudget` AND by the birth-checked 8h rate cap. -/
theorem trade_fee_and_funding_bounded
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hDex0 : acctMktDex a0 = df.dexKey)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    (acctMktTradeFeeBps aN = acctMktTradeFeeBps a0 ∧
     acctMktRewardBps aN = acctMktRewardBps a0 ∧
     acctMktFundingCfg aN = acctMktFundingCfg a0 ∧
     acctMktRewardRecipient aN = acctMktRewardRecipient a0 ∧
     (acctMktRewardBps aN).toNat ≤ BPS_DEN.toNat) ∧
    (∀ (dData mData totalFee : UInt64) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (ACC_MEM_LO.toNat ≤ dData.toNat ∧ dData.toNat + DexOff.size.toNat ≤ 2 ^ 64) →
      (ACC_MEM_LO.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat ≤ 2 ^ 64) →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      (s.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat →
      Program.creditTradeFee dData mData totalFee s = .ok () s' →
      let rewBps := (s.readU64 (mData + MktOff.rewardBps)).toNat
      let rewFee := T10.floorMulDiv totalFee.toNat rewBps BPS_DEN.toNat
      let remFee := totalFee.toNat - rewFee
      rewFee + remFee = totalFee.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + remFee ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat = (s.readU64 (mData + MktOff.rewardAccrued)).toNat + rewFee ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat +
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat +
        (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat +
        (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (∀ (fundingCfg tradeFeeBps maxMoveBps rewardBps : UInt64) (s s' : SvmState),
      Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps rewardBps s = .ok () s' →
      s' = s ∧
      (fundingCfg ≠ 0 →
        let maxFundBps  := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
        let decaySlots  := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
        let irrecFeeBps := (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat
        let feeBudget   := irrecFeeBps * SLOTS_PER_8H.toNat
        rewardBps.toNat ≤ BPS_DEN.toNat ∧
        0 < irrecFeeBps ∧
        maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧
        maxFundBps * decaySlots ≤ feeBudget ∧
        maxMoveBps.toNat * decaySlots ≤ feeBudget)) ∧
    (∀ (fundingCfg premBiased oldPrice remBudget dt : UInt64)
       (fSign : UInt8) (fundE6 nextPrem : UInt64) (s s' : SvmState),
      KernelSpecs.StackRoom s 16 →
      Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
        .ok (fSign, fundE6, nextPrem) s' →
      fundE6.toNat ≤ remBudget.toNat ∧
      (((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat →
        dt.toNat ≤ SLOTS_PER_8H.toNat →
        fundE6.toNat ≤ mulDivNat oldPrice.toNat
          (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
          (POS_SCALE.toNat * SLOTS_PER_8H.toNat))) := by
  have hFrz := mktBirthFrozen_preserves_fields
    (liveMkt_birthFrozen_over_trace hDisp hAvoid hTr h0 hLive0 hN hLiveN)
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have hDexN : acctMktDex aN = df.dexKey := hFrz.2.2.1.trans hDex0
  refine ⟨⟨hFrz.2.2.2.2.2.2.2.2.2.1,
           hFrz.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hFrz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
           hFrz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hInvN.2.1 mKey aN hN hLiveN hDexN⟩, ?_, ?_, ?_⟩
  · intro dData mData totalFee s s' hSpLo hSpHi hDexOk hMktOk hDisj hBpsLe hOk
    have hSpec := T10.compiled_creditTradeFee_s2_exact_split_and_conservation
      dData mData totalFee s s' hSpLo hSpHi hDexOk hMktOk hDisj hBpsLe hOk
    exact ⟨hSpec.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2⟩
  · intro fundingCfg tradeFeeBps maxMoveBps rewardBps s s' hOk
    have hSpec := T5.checkFundingCfg_ok_spec fundingCfg tradeFeeBps maxMoveBps rewardBps s s' hOk
    refine ⟨hSpec.1, fun hnz => ?_⟩
    have h := hSpec.2 hnz
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · intro fundingCfg premBiased oldPrice remBudget dt fSign fundE6 nextPrem s s' hSp hOk
    have hSpec := KernelSpecs.kernel_computeBuiltInFunding_spec
      fundingCfg premBiased oldPrice remBudget dt fSign fundE6 nextPrem s s' hSp hOk
    exact ⟨hSpec.2.2.1, hSpec.2.2.2⟩

/-! #### 5. Price Speed Limit & Position Survival (P3 + T7 K=4 Blackout) -/

/-- **PROMISE 5 — Mark-Price Speed Limit & Position Survival (`price_speed_limit_and_survival`)**:
    Combines `T5.p3_compiled_handleUpdateOracle_speed_limit`,
    `T5.p3_compiled_oracle_clamp_and_survival_slots`, and `T7T8.kslot_blackout_no_bad_debt`:
    1. Across ANY `PercolatorAgaveTrace`, `oracleAuth`, `maxMoveBps`, `imBps`, and `mmBps` are
       permanently frozen on every live market.
    2. Directly on compiled `Program.handleUpdateOracle`: every update strictly advances
       `lastOracleSlot < slot`, authenticates `oracleAuth`, and clamps mark moves to
       `≤ oldPrice * maxMoveBps / BPS_DEN` (halved on consecutive `dt = 1` slots).
    3. Positions opened at IM survive 1 clamped step and `k` compounded steps above MM,
       and under a K=4 minority-leader blackout (`(10000 + 75)^5 ≤ 10381 * 10000^4`, < 381 bps),
       IM-margined positions incur ZERO bad debt (`loss + liqFee ≤ eq₀`). -/
theorem price_speed_limit_and_survival
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    (acctMktOracleAuth aN = acctMktOracleAuth a0 ∧
     acctMktMaxMoveBps aN = acctMktMaxMoveBps a0 ∧
     acctMktImBps aN = acctMktImBps a0 ∧
     acctMktMmBps aN = acctMktMmBps a0) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleUpdateOracle input s = .ok () s' →
      ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
        s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
        accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
        (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
         (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
          let mData := AccountView.dataPtr mkt
          let oldPrice := s.readU64 (mData + MktOff.markPrice)
          let newPrice := s'.readU64 (mData + MktOff.markPrice)
          let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
          let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
          (0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
           0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
           0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
           0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          T5.natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            T5.natAbsDiff newPrice.toNat oldPrice.toNat ≤
              (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat))) ∧
    (∀ (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat),
      T5.natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat →
      mmBps + effMaxMove ≤ imBps →
      T5.ceilDiv (T5.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀ →
      (T5.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
        T5.ceilDiv (effQty * T5.natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀) ∧
    ((10_000 + 75) ^ 5 ≤ 10_381 * 10_000 ^ 4 ∧
     ∀ (qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee : Nat),
       ΔP * BPS_DEN.toNat ≤ P₀ * moveBps →
       moveBps + liqFeeEffBps ≤ imBps →
       (T7T8.ceilDiv (qty * P₀) POS_SCALE.toNat * imBps) / BPS_DEN.toNat ≤ eq₀ →
       liqFee ≤ (T7T8.ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) / BPS_DEN.toNat →
       (qty * ΔP) / POS_SCALE.toNat + liqFee ≤ eq₀) := by
  have hFrz := mktBirthFrozen_preserves_fields
    (liveMkt_birthFrozen_over_trace hDisp hAvoid hTr h0 hLive0 hN hLiveN)
  refine ⟨⟨hFrz.2.2.2.1, hFrz.2.2.2.2.2.2.2.2.2.2.1,
           hFrz.2.2.2.2.2.2.1, hFrz.2.2.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro input s s' hSpLo hSpHi hOk
    obtain ⟨mkt, oa, ix, pid, hP, hSig, hAuth, hRest⟩ :=
      T5.p3_compiled_handleUpdateOracle_speed_limit hSpLo hSpHi hOk
    refine ⟨mkt, oa, ix, pid, hP, hSig, hAuth, fun hHi hNW hNE => ?_⟩
    have hR := (hRest hHi hNW).2.2.2.2 hNE
    exact ⟨hR.2.1, hR.2.2⟩
  · intro effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ hCl hBuf hIm
    exact (T5.p3_compiled_oracle_clamp_and_survival_slots
      effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ hCl hBuf hIm).2.2.1
  · exact ⟨T7T8.concrete_k4_five_slot_compound_under_381bps,
      fun qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee hM hB hI hF =>
        (T7T8.kslot_blackout_no_bad_debt qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee hM hB hI hF).2⟩

/-! #### 6. Cross-Market Rug Isolation (TRUE P1 — NO `hNoMktB`!) -/

/-- **PROMISE 6 — Cross-Market Rug Isolation (`cross_market_rug_isolation`, TRUE P1)**:
    Over **ANY** `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0` — with
    arbitrary interleaved transactions on **BOTH** rug market `R` AND user's market `B`
    (NO `hNoMktB` restriction!):
    1. **Own-market firewall shortfall bound**: total bad debt socialized on market `B`
       (`sumShortfallB`) is bounded strictly by
       `Σ_{r ∈ settleRecordsB} (r.loss - r.posPnl - r.lockedMm)` (truncated `Nat` subtraction),
       where **shared `freeCap` and other markets `R` NEVER appear**!
    2. **Zero-contagion corollary**: if market `B` starts clean (`deficitMode = 0`) and every
       `B`-leg settlement satisfies `r.loss ≤ r.posPnl + r.lockedMm` (even if rug market `R`
       wipes 100% of every cross-margined trader's `freeCap` to `0`!), then:
       - `sumShortfallB = 0`,
       - EVERY `MktValueEvent` on `B` has `e.shortfall = 0` AND `e.adlTriggered = false`,
       - `acctMktDeficitMode aN = 0`,
       - `acctMktOiLong aN = acctMktRawBasisLong aN`, `acctMktOiShort aN = acctMktRawBasisShort aN`,
       - `acctMktAdlLong aN = ADL_ONE` AND `acctMktAdlShort aN = ADL_ONE` (ZERO ADL)!
    3. **Per-step cross-market byte isolation**: any step settling only `R ≠ B` with `¬ dirtyKeys B`
       leaves `c2.accts B = c1.accts B` bit-for-bit identical. -/
theorem cross_market_rug_isolation
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {B : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (h0 : c0.accts B = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hDex0 : acctMktDex a0 = df.dexKey)
    (hN : cN.accts B = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    ∃ L : MktTraceLedger df B c0 cN,
      let sumShortfallB := listSum (L.events.map (·.shortfall))
      let sumFirewallB := listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm))
      sumShortfallB ≤ sumFirewallB ∧
      (acctMktDeficitMode a0 = 0 →
       (∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
       sumShortfallB = 0 ∧
       (∀ e ∈ L.events, e.shortfall = 0 ∧ e.adlTriggered = false) ∧
       acctMktDeficitMode aN = 0 ∧
       acctMktOiLong aN = acctMktRawBasisLong aN ∧
       acctMktOiShort aN = acctMktRawBasisShort aN ∧
       acctMktAdlLong aN = ADL_ONE ∧
       acctMktAdlShort aN = ADL_ONE) ∧
      (∀ (c1 c2 : Chain) (signers : List Pubkey) (w : PercolatorStepSummary df c1 c2 signers)
         (r : SettleRecord),
        r ∈ w.core.settleRecords → r.mktKey ≠ B → ¬ w.core.dirtyKeys B →
        c2.accts B = c1.accts B) := by
  rcases fold_mktTraceLedger_or_closed hDisp hAvoid hTr hInv0 h0 hLive0 hDex0 with
    ⟨aN', hN', _, _, ⟨L⟩⟩ | ⟨aN', hN', hCl⟩
  · rw [hN] at hN'; cases hN'
    have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
    have hFwBound : listSum (L.settleRecords.map (·.shortfall)) ≤
        listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) :=
      listSum_map_le L.settleRecords (·.shortfall) (fun r => r.loss - r.posPnl - r.lockedMm)
        (fun r hr => (L.recordsOk r hr).2.2)
    refine ⟨L, Nat.le_trans L.shortfallLe hFwBound, ?_, ?_⟩
    · intro hDef0 hAllSafe
      have hFwZero : listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) = 0 := by
        apply listSum_eq_zero_of_all_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        have hS := hAllSafe r hr; omega
      have hRecShZero : listSum (L.settleRecords.map (·.shortfall)) = 0 := by omega
      have hEvShZero : listSum (L.events.map (·.shortfall)) = 0 := by
        have := L.shortfallLe; omega
      have hEachRecZero : ∀ r ∈ L.settleRecords, r.shortfall = 0 := fun r hr =>
        all_zero_of_listSum_eq_zero _ hRecShZero r.shortfall (List.mem_map_of_mem hr)
      have hDefN : acctMktDeficitMode aN = 0 :=
        L.noDeficitIfNoShortfall a0 aN h0 hN hDef0 hEachRecZero
      have hNoBkN := (hInvN.2.2.2 B aN hN).1 hLiveN
      have ⟨hOiL, hOiS, hAdlL, hAdlS⟩ := hNoBkN.1 hDefN
      refine ⟨hEvShZero, fun e he => ?_, hDefN, hOiL, hOiS, hAdlL, hAdlS⟩
      have heSh0 : e.shortfall = 0 :=
        all_zero_of_listSum_eq_zero _ hEvShZero e.shortfall (List.mem_map_of_mem he)
      have heNoAdl : e.adlTriggered = false := by
        cases hTrig : e.adlTriggered with
        | false => rfl
        | true =>
          have hPos := (L.eventsOk e he).2 hTrig
          omega
      exact ⟨heSh0, heNoAdl⟩
    · intro c1 c2 signers w r hr hNeB hNotDirty
      exact w.core.settleCrossMktIso r hr B hNeB hNotDirty
  · rw [hN] at hN'; cases hN'
    exact absurd (hCl.2.2.symm.trans hLiveN.2.2) magic_closed_ne_market

/-! #### 7. Liquidation Trigger, Capped Fee & S1(a) Separation (P2) -/

/-- **PROMISE 7 — Liquidation Only Below MM with Capped Fee (`liquidation_only_below_mm_with_capped_fee`)**:
    1. Across ANY `PercolatorAgaveTrace c0 cN`, for any portfolio `pKey` active at `c0` and `cN`,
       every `.liquidation mktKey slotIdx rec liq` entry in its exact `BoundedLedgerChain` satisfies:
       - `rec.mktKey = mktKey ∧ rec.valid`,
       - `liq.valid`: trigger (`0 < shortfall ∨ freeCap + legLock + posPnl < legMm`),
         S1(a) mode separation (`mode = 0 → 0 < shortfall` AND `mode = 1 → shortfall = 0`),
         and capped deficit-scaled fee (`liqFee ≤ maxFee ∧ liqFee ≤ freeCap + legLock`),
       - ALL 7 OTHER LEGS (and their `lockedMm`) are bit-for-bit identical (`otherLegsBytesEq`),
       - collateral loss never exceeds `freeCap + legLock` of the liquidated leg!
    2. Directly on compiled `Program.handleLiquidate` (`T2.op12_liquidate_outflow_authorized`):
       liquidation requires `STATUS_ACTIVE` and pins all DEX/Market/Portfolio/Vault/Token accounts. -/
theorem liquidation_only_below_mm_with_capped_fee
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0)
    (hActN : ChainActivePflOk df u pKey cN) :
    (∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
      ∀ e ∈ entries, ∀ mktKey slotIdx rec liq,
        e.event = .liquidation mktKey slotIdx rec liq →
        slotIdx < MAX_LEGS.toNat ∧
        rec.mktKey = mktKey ∧ rec.valid ∧ liq.valid ∧
        (liq.mode = 0 → 0 < liq.shortfall) ∧
        (liq.mode = 1 → liq.shortfall = 0) ∧
        (∃ a1 a2, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
          otherLegsBytesEq a1 a2 slotIdx ∧
          acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤
            acctPflTotalCap a2)) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleLiquidate input s = .ok () s' →
      ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64)
        (mode : UInt8) (curSlot shortfall : UInt64) (sClk sSettle : SvmState),
        parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
        Program.loadOptU8 ix.ptr ix.len 1 s = .ok mode s ∧
        Program.getClockSlot s = .ok curSlot sClk ∧
        Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pfl) slotIdx curSlot false true sClk = .ok shortfall sSettle ∧
        mode ≤ 1 ∧
        (mode = 0 → 0 < shortfall.toNat) ∧
        (mode = 1 → shortfall = 0) ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
        accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
        accKey s tokProg = splTokenProgId ∧
        accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        accKey s liqTok ≠ accKey s vaultPda) := by
  obtain ⟨entries, hChain, _⟩ := fold_boundedLedgerChain_of_active hDisp hAvoid hTr hAct0 hActN
  refine ⟨⟨entries, hChain, fun e he mktKey slotIdx rec liq hEv => ?_⟩, ?_⟩
  · have ⟨hVal, _⟩ := hChain.all_valid e he
    rw [hEv] at hVal
    rcases hVal with ⟨hSlot, hMktEq, hRecV, hLiqV, a1, a2, h1, h2, _, _, _, _, _, _, hOther, hCap⟩
    have hMode0 : liq.mode = 0 → 0 < liq.shortfall := fun hm0 => by
      rcases hLiqV.2.2.1 with hm1 | hPos
      · rw [hm0] at hm1; cases hm1
      · exact hPos
    exact ⟨hSlot, hMktEq, hRecV, hLiqV, hMode0, hLiqV.2.2.2.1, a1, a2, h1, h2, hOther, hCap⟩
  · intro input s s' hSpLo hSpHi hOk
    obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, slotIdx, mode, curSlot,
      shortfall, sClk, sSettle, hP, _, _, _, _, _, _, hMode, hClk, hSet, hLe1, hM0, hM1,
      hMD, hPD, hTok, hM, hV, hNe, hAct, _⟩ :=
      T2.op12_liquidate_outflow_authorized hSpLo hSpHi hOk
    exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, slotIdx, mode, curSlot,
      shortfall, sClk, sSettle, hP, hMode, hClk, hSet, hLe1, hM0, hM1, hAct, hMD, hPD, hTok, hM, hV, hNe⟩

/-! #### 8. Whole-Trace ADL & Value-Haircut Conservation (TRUE WHOLE-TRACE P4 + S1(a)) -/

/-- **PROMISE 8 — Whole-Trace ADL Only on Own-Market Bankruptcy & Value Haircut Bound
    (`adl_only_on_own_market_bankruptcy_and_value_bounded`, TRUE P4)**:
    Across EVERY step of ANY `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0`,
    for ANY market `B` live at `c0` and `cN`:
    1. `ChainMktNoBankruptcyNoAdl` (`deficitMode = 0 → oiL = rL ∧ oiS = rS ∧ adlL = adlS = ADL_ONE`)
       AND `ChainMktAdlProRataInv` (`oi ≤ rawBasis`, `adl * rawBasis ≤ ADL_ONE * oi`) hold at `cN`
       (and every reachable state via `ChainGlobalInv`).
    2. **S1(a) across the entire trace**: EVERY `MktValueEvent` on `B` with `e.adlTriggered = true`
       MUST have `0 < e.shortfall`!
    3. **Exact whole-trace pure-`Nat` value conservation identity**:
       `sumHaircutB + P⁺_N + R_0 + sumLossB = P⁺_0 + R_N + sumDustB + sumGainB + sumShortfallB`.
    4. **Cumulative value haircut bound + P1 firewall link**: whenever `P⁺_0 = 0 ∧ R_0 = 0 ∧ sumGainB ≤ sumLossB`,
       - `sumHaircutB ≤ R_N + sumDustB + sumShortfallB`, AND
       - `sumHaircutB ≤ R_N + sumDustB + Σ_{r ∈ settleRecordsB} (r.loss - r.posPnl - r.lockedMm)`! -/
theorem adl_only_on_own_market_bankruptcy_and_value_bounded
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {B : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (h0 : c0.accts B = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hDex0 : acctMktDex a0 = df.dexKey)
    (hN : cN.accts B = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    ChainMktNoBankruptcyNoAdl df.percProgId aN ∧
    ChainMktAdlProRataInv df.percProgId aN ∧
    ∃ L : MktTraceLedger df B c0 cN,
      let sumGainB := listSum (L.events.map (·.gain))
      let sumLossB := listSum (L.events.map (·.loss))
      let sumShortfallB := listSum (L.events.map (·.shortfall))
      let sumHaircutB := listSum (L.events.map (·.haircut))
      let sumDustB := listSum (L.events.map (·.dust))
      let sumFirewallB := listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm))
      (∀ e ∈ L.events, e.adlTriggered = true → 0 < e.shortfall) ∧
      sumHaircutB + (acctMktTotalPosPnl aN).toNat + (acctMktRealizedPool a0).toNat + sumLossB =
        (acctMktTotalPosPnl a0).toNat + (acctMktRealizedPool aN).toNat + sumDustB + sumGainB + sumShortfallB ∧
      ((acctMktTotalPosPnl a0).toNat = 0 →
       (acctMktRealizedPool a0).toNat = 0 →
       sumGainB ≤ sumLossB →
       sumHaircutB ≤ (acctMktRealizedPool aN).toNat + sumDustB + sumShortfallB ∧
       sumHaircutB ≤ (acctMktRealizedPool aN).toNat + sumDustB + sumFirewallB) := by
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have ⟨hNoBkN, hAdlN⟩ := hInvN.2.2.2 B aN hN
  rcases fold_mktTraceLedger_or_closed hDisp hAvoid hTr hInv0 h0 hLive0 hDex0 with
    ⟨aN', hN', _, _, ⟨L⟩⟩ | ⟨aN', hN', hCl⟩
  · rw [hN] at hN'; cases hN'
    have hId := L.valueIdentity a0 aN h0 hN
    have hFw : listSum (L.events.map (·.shortfall)) ≤
        listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) :=
      Nat.le_trans L.shortfallLe
        (listSum_map_le L.settleRecords (·.shortfall) (fun r => r.loss - r.posPnl - r.lockedMm)
          (fun r hr => (L.recordsOk r hr).2.2))
    refine ⟨hNoBkN, hAdlN, L, fun e he => (L.eventsOk e he).2, hId, fun hP0 hR0 hGL => ?_⟩
    exact ⟨by omega, by omega⟩
  · rw [hN] at hN'; cases hN'
    exact absurd (hCl.2.2.symm.trans hLiveN.2.2) magic_closed_ne_market

/-! #### 9. Pro-Rata Winnings & No Queue-Jumping (P9) -/

/-- **PROMISE 9 — Winnings Paid Pro-Rata with No Queue-Jumping (`winnings_paid_prorata_no_queue_jumping`)**:
    1. **Escrow in deficit mode (`KernelSpecs.kernel_realizeWinnerPnl_spec`)**: whenever `deficitMode ≠ 0`
       (or `forceHaircut ∧ R < P⁺`) and open positions remain, `Program.realizeWinnerPnl` escrows
       winner PnL (`ret = posPnl ∧ pay = 0`) so early winners cannot drain the pool ahead of others.
    2. **Compiled haircut rounds down (`T10.compiled_haircutPayoutU64_rounds_down`)**:
       `pay * posPnlTot ≤ p * min(realizedPool, posPnlTot)`.
    3. **Order-independent non-dilutive pro-rata (`LeanSVM.Verify.proRata_*`)**:
       early claimers weakly improve later claimers' ratio (`⌊p2 * R / T⌋ ≤ ⌊p2 * (R - q) / (T - p)⌋`)
       and total floored payouts across all claimers never exceed the pool `R`.
    4. **Trace-level `ClaimResolved` exactness**: every `.claimResolved` entry in a `BoundedLedgerChain`
       pays exact `mulDivNat posPnl resNum resDen` (which is `≤ posPnl` whenever `resNum ≤ resDen`). -/
theorem winnings_paid_prorata_no_queue_jumping
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0)
    (hActN : ChainActivePflOk df u pKey cN) :
    (∀ (dData mData fData posPnl ret : UInt64) (forceHaircut : Bool) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData → KernelSpecs.PflPtrValid fData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size →
      KernelSpecs.StackRoom s 8 →
      Program.realizeWinnerPnl dData mData fData posPnl forceHaircut s = .ok ret s' →
      ((s.readU8 (mData + MktOff.deficitMode) ≠ 0 ∨
        (forceHaircut = true ∧ (s.readU64 (mData + MktOff.realizedPool)).toNat <
                               (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) →
       (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
        0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
       ret = posPnl ∧ (s'.readU64 (fData + PflOff.capital)).toNat - (s.readU64 (fData + PflOff.capital)).toNat = 0)) ∧
    (∀ (p realizedPool posPnlTot pay : UInt64) (s s' : SvmState),
      8 ≤ s.stackSp.toNat →
      Program.haircutPayoutU64 p realizedPool posPnlTot s = .ok pay s' →
      pay.toNat * posPnlTot.toNat ≤ p.toNat * min realizedPool.toNat posPnlTot.toNat) ∧
    (∀ (p p2 R T : Nat), p < T →
      mulDivNat p2 R T ≤ mulDivNat p2 (R - mulDivNat p R T) (T - p)) ∧
    (∀ (ps : List Nat) (R T : Nat), 0 < T → listSum ps ≤ T →
      listSum (ps.map (fun p => mulDivNat p R T)) ≤ R) ∧
    (∃ entries, BoundedLedgerChain df u pKey c0 cN entries ∧
      ∀ e ∈ entries, ∀ mktKey slotIdx posPnl resNum resDen payout,
        e.event = .claimResolved mktKey slotIdx posPnl resNum resDen payout →
        payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen) ∧
        (resNum ≤ resDen → payout ≤ posPnl)) := by
  obtain ⟨entries, hChain, _⟩ := fold_boundedLedgerChain_of_active hDisp hAvoid hTr hAct0 hActN
  refine ⟨?_, ?_, fun p p2 R T hp => proRata_later_claimer_non_decreasing p p2 R T hp,
          fun ps R T hT hSum => proRata_sum_le_pool ps R T hT hSum,
          ⟨entries, hChain, fun e he mktKey slotIdx posPnl resNum resDen payout hEv => ?_⟩⟩
  · intro dData mData fData posPnl ret forceHaircut s s' hd hm hf hDM hDF hMF hSp hOk hDef hOpen
    have hSpec := KernelSpecs.kernel_realizeWinnerPnl_spec
      dData mData fData posPnl ret forceHaircut s s' hd hm hf hDM hDF hMF hSp hOk
    have hEsc := hSpec.2.2.2.2.2.2.2.1 hDef hOpen
    exact ⟨hEsc.1, hEsc.2.1⟩
  · intro p rPool pTot pay s s' hSp hOk
    exact (T10.compiled_haircutPayoutU64_rounds_down p rPool pTot pay s s' hSp hOk).2
  · have ⟨hVal, _⟩ := hChain.all_valid e he
    rw [hEv] at hVal
    have hPayEq := hVal.2.1
    refine ⟨hPayEq, fun hLe => ?_⟩
    rw [hPayEq]
    split
    · exact Nat.zero_le _
    · next hNot =>
      have hDenPos : 0 < resDen := by omega
      exact mulDivNat_le_of_mul_le hDenPos (Nat.mul_le_mul_left posPnl hLe)

/-! #### 10. Bounded Outage Exit (P8) -/

/-- **PROMISE 10 — Bounded Outage Exit (`outage_exit_bounded_slots_and_txs`)**:
    Re-exports `Liveness.can_always_exit_stale_market_bounded` (`≤ oi₀ + 4` real compiled
    `Program.dispatch` transactions: `StartWindDown` → `≤ oi₀` `ForceClosePair` → `ResolveMarket`
    → `ClaimResolved` → `WithdrawCollateral`) AND `Liveness.unrelated_dead_market_never_blocks_exit`
    (an unrelated dead market can NEVER block exiting another market). -/
theorem outage_exit_bounded_slots_and_txs :
    (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
      Program.dispatch in14 s₀ = .ok () s₁ →
      (Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀) →
      Program.dispatch in16 s₂ = .ok () s₃ →
      Program.dispatch in17 s₃ = .ok () s₄ →
      Program.dispatch in7  s₄ = .ok () s₅ →
      ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs) ∧
    (∀ {α : Type} {R W : UInt64 → Prop} {m : SolanaM α},
      ReadsWithin R m → WritesWithin W m →
      ∀ (mktDead : AccountView),
        (∀ x, R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x) →
        ∀ {s₁ s₂ s₁' : SvmState} {a : α},
          (∀ x, ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x → s₁.mem x = s₂.mem x) →
          StateAgreeOn (fun _ => False) s₁ s₂ →
          m s₁ = .ok a s₁' →
          ∃ s₂', m s₂ = .ok a s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W) :=
  ⟨fun {_ _ _ _ _ _ _ _ _ _ _ _} h14 h15 h16 h17 h7 =>
     Liveness.can_always_exit_stale_market_bounded h14 h15 h16 h17 h7,
   fun {_ _ _ _} hR hW mktDead hDisj {_ _ _ _} hAgree hMeta hOk =>
     Liveness.unrelated_dead_market_never_blocks_exit hR hW mktDead hDisj hAgree hMeta hOk⟩

/-! #### 11. Insurance LP, Share-Pool Anti-Inflation, AMM Edge & Reward Auction (P11) -/

/-- Helper folding insurance per-share NAV monotonicity (`I₀ * Sₙ ≤ Iₙ * S₀`) over `PercolatorAgaveTrace`
    for a non-signing insurance LP with `0 < r.shares₀`. -/
private theorem fold_ins_nav_monotone_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u mKey rKey : Pubkey} {r0 m0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (hR0 : c0.accts rKey = some r0) (hLiveR0 : isLiveInsAcct df.percProgId r0)
    (hOwnR0 : acctInsOwner r0 = u) (hMktR0 : acctInsMarket r0 = mKey)
    (hPosSh : 0 < (acctInsShares r0).toNat)
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct df.percProgId m0)
    (hDexM0 : acctMktDex m0 = df.dexKey) :
    (∃ mN rN,
      cN.accts mKey = some mN ∧ isLiveMktAcct df.percProgId mN ∧ acctMktDex mN = df.dexKey ∧
      cN.accts rKey = some rN ∧ isLiveInsAcct df.percProgId rN ∧
      acctInsOwner rN = u ∧ acctInsMarket rN = mKey ∧ acctInsShares rN = acctInsShares r0 ∧
      0 < (acctMktTotalInsShares mN).toNat ∧
      (acctMktInsurance m0).toNat * (acctMktTotalInsShares mN).toNat ≤
        (acctMktInsurance mN).toNat * (acctMktTotalInsShares m0).toNat) ∨
    (∃ mN, cN.accts mKey = some mN ∧ isClosedAcct df.percProgId mN) := by
  induction hTr with
  | refl =>
    have hShLe0 := chainReceiptsBounded_single (hInv0.2.2.1 mKey) hR0 hM0 hLiveR0 hLiveM0 hMktR0
    exact Or.inl ⟨m0, r0, hM0, hLiveM0, hDexM0, hR0, hLiveR0, hOwnR0, hMktR0, rfl,
      Nat.lt_of_lt_of_le hPosSh hShLe0, Nat.le_refl _⟩
  | @step c1 c2 signers hTr1 hS ih =>
    have hInv1 := hTr1.preserves_globalInv hDisp hAvoid hInv0
    rcases hS.stepSummary hDisp hAvoid with ⟨w⟩
    have hInv2 := w.preserves_globalInv hInv1
    rcases ih with ⟨m1, r1, hM1, hLiveM1, hDexM1, hR1, hLiveR1, hOwnR1, hMktR1, hShR1, hTotPos1, hNav01⟩ | ⟨m1, hM1, hCl1⟩
    · obtain ⟨m2, hM2, hLiveM2 | hCl2⟩ := w.liveMktStayOrClose mKey m1 hM1 hLiveM1
      · have hFrz12 := w.core.mktBirthFrozen mKey m1 m2 hM1 hM2 hLiveM1 hLiveM2
        have hDexM2 : acctMktDex m2 = df.dexKey :=
          (mktBirthFrozen_preserves_fields hFrz12).2.2.1.trans hDexM1
        have hNoSig : acctInsOwner r1 ∉ signers := by rw [hOwnR1]; exact hS.user_not_signer hU
        obtain ⟨r2, hR2, hLiveR2, hOwnR2, hMktR2, hShR2⟩ :=
          w.core.insOwnerGated rKey r1 hR1 hLiveR1 hNoSig
        have hShLe2 := chainReceiptsBounded_single (hInv2.2.2.1 mKey) hR2 hM2 hLiveR2 hLiveM2 (hMktR2.trans hMktR1)
        have hTotPos2 : 0 < (acctMktTotalInsShares m2).toNat := by
          have : (acctInsShares r2).toNat = (acctInsShares r0).toNat := by rw [hShR2, hShR1]
          omega
        have hNav12 := w.core.insNavMonotone mKey m1 m2 hInv1.2.1 (hInv1.2.2.1 mKey)
          hM1 hM2 hLiveM1 hLiveM2 hDexM1 hTotPos1
        have hNav02 := T6.nav_ratio_trans hNav01 hNav12 hTotPos1
        exact Or.inl ⟨m2, r2, hM2, hLiveM2, hDexM2, hR2, hLiveR2,
          hOwnR2.trans hOwnR1, hMktR2.trans hMktR1, hShR2.trans hShR1, hTotPos2, hNav02⟩
      · exact Or.inr ⟨m2, hM2, hCl2⟩
    · exact Or.inr (w.core.closedAbsorbing mKey m1 hM1 hCl1)

/-- **PROMISE 11 — LP No Dilution, No Insurance Drain, AMM Edge & Reward Auction Bounds
    (`lp_no_dilution_or_self_trade_drain`)**:
    1. **Insurance LP monotonicity over ANY trace**: for any non-signing LP holding `0 < r.shares₀`
       on a market `mKey` live at `c0` and `cN`:
       - receipt stays live with exact share count (`shₙ = sh₀`),
       - per-share NAV is monotone (`I₀ * Sₙ ≤ Iₙ * S₀`, with `0 < S₀` and `0 < Sₙ`),
       - on-chain floored redemption value is non-decreasing (`(sh₀ * I₀) / S₀ ≤ (shₙ * Iₙ) / Sₙ`),
       - insurance NEVER fronts or absorbs bad debt (I3 Pure ADL).
    2. **Share-pool anti-inflation & no round-trip arbitrage (`T6`)**:
       `lp_roundtrip_no_profit`, `first_deposit_locks_donation`, and compiled `pv_withdraw_owner_gated`.
    3. **AMM full-edge & Pyth-staleness bounds (`T7T8`)**:
       non-reducing buys/sells preserve full `edgeBps` and never truncate to `0` spread.
    4. **Reward-module batch auction solvency (`T9`)**:
       exact 3-bucket conservation (`quotePaid + rollover = Q`), multi-bidder batch solvency,
       and quiet-epoch virtual-depth price cap (`payout * Bvirt ≤ Q * b`). -/
theorem lp_no_dilution_or_self_trade_drain
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u mKey rKey : Pubkey} {r0 m0 mN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (hR0 : c0.accts rKey = some r0) (hLiveR0 : isLiveInsAcct df.percProgId r0)
    (hOwnR0 : acctInsOwner r0 = u) (hMktR0 : acctInsMarket r0 = mKey)
    (hPosSh : 0 < (acctInsShares r0).toNat)
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct df.percProgId m0)
    (hDexM0 : acctMktDex m0 = df.dexKey)
    (hMN : cN.accts mKey = some mN) (hLiveMN : isLiveMktAcct df.percProgId mN) :
    (∃ rN, cN.accts rKey = some rN ∧ isLiveInsAcct df.percProgId rN ∧
      acctInsOwner rN = u ∧ acctInsMarket rN = mKey ∧
      acctInsShares rN = acctInsShares r0 ∧
      0 < (acctMktTotalInsShares m0).toNat ∧
      0 < (acctMktTotalInsShares mN).toNat ∧
      (acctMktInsurance m0).toNat * (acctMktTotalInsShares mN).toNat ≤
        (acctMktInsurance mN).toNat * (acctMktTotalInsShares m0).toNat ∧
      ((acctInsShares r0).toNat * (acctMktInsurance m0).toNat) / (acctMktTotalInsShares m0).toNat ≤
        ((acctInsShares rN).toNat * (acctMktInsurance mN).toNat) / (acctMktTotalInsShares mN).toNat) ∧
    (∀ amount totSh nav : Nat, 0 < totSh → 0 < nav →
      (((amount * totSh) / nav) * (nav + amount)) / (totSh + (amount * totSh) / nav) ≤ amount) ∧
    (∀ don amount deadSh : Nat, deadSh < amount →
      (amount * (don + amount)) / (don + amount) = amount ∧
      ((amount - deadSh) * (don + amount)) / (don + amount) = amount - deadSh) ∧
    (∀ (markP feedP confPad edgeBps markHi ask : Nat),
      T7T8.ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask →
      ask ≤ markHi ∧ max markP feedP + confPad + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat = ask) ∧
    (∀ (markP feedP confPad edgeBps markLo bid : Nat),
      T7T8.ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid →
      markLo ≤ bid ∧ 0 < bid) ∧
    (∀ (Q Bvirt : Nat) (bids : List Nat) (b : Nat), Bvirt > 0 →
      RewardModule.epochQuotePaidNat Q bids.sum Bvirt + RewardModule.epochRolloverNat Q bids.sum Bvirt = Q ∧
      (bids.map (fun bi => RewardModule.batchPayoutNat Q bi bids.sum Bvirt)).sum ≤
        RewardModule.epochQuotePaidNat Q bids.sum Bvirt ∧
      RewardModule.batchPayoutNat Q b bids.sum Bvirt * Bvirt ≤ Q * b) := by
  have hShLe0 := chainReceiptsBounded_single (hInv0.2.2.1 mKey) hR0 hM0 hLiveR0 hLiveM0 hMktR0
  have hTotPos0 : 0 < (acctMktTotalInsShares m0).toNat := Nat.lt_of_lt_of_le hPosSh hShLe0
  rcases fold_ins_nav_monotone_or_closed hDisp hAvoid hTr hInv0 hU hR0 hLiveR0 hOwnR0 hMktR0
      hPosSh hM0 hLiveM0 hDexM0 with
    ⟨mN', rN, hMN', _, _, hRN, hLiveRN, hOwnRN, hMktRN, hShRN, hTotPosN, hNav0N⟩ | ⟨mN', hMN', hCl⟩
  · rw [hMN] at hMN'; cases hMN'
    have hRedeem :
        ((acctInsShares r0).toNat * (acctMktInsurance m0).toNat) / (acctMktTotalInsShares m0).toNat ≤
          ((acctInsShares rN).toNat * (acctMktInsurance mN).toNat) / (acctMktTotalInsShares mN).toNat := by
      rw [hShRN]
      exact T6.nav_ratio_redemption_monotone (acctInsShares r0).toNat hTotPos0 hTotPosN hNav0N
    refine ⟨⟨rN, hRN, hLiveRN, hOwnRN, hMktRN, hShRN, hTotPos0, hTotPosN, hNav0N, hRedeem⟩,
      fun amt totSh nav hT hN => T6.lp_roundtrip_no_profit amt totSh nav hT hN,
      fun don amt dead hD =>
        let h := T6.first_deposit_locks_donation don amt dead hD
        ⟨h.1, h.2.1⟩,
      fun markP feedP confPad edgeBps markHi ask hQ =>
        let h := T7T8.amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hQ
        ⟨h.2.1, h.1.symm⟩,
      fun markP feedP confPad edgeBps markLo bid hQ =>
        let h := T7T8.amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hQ
        ⟨h.2.2.2.2.1, h.2.2.2.1⟩,
      fun Q Bvirt bids b hv =>
        let h := T9.reward_module_batch_solvency_and_auction_bound Q Bvirt bids b hv
        ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · rw [hMN] at hMN'; cases hMN'
    exact absurd (hCl.2.2.symm.trans hLiveMN.2.2) magic_closed_ne_market

/-! #### 12. Frozen Market Rules & Zero Admin Backdoors (P6) -/

/-- **PROMISE 12 — Frozen Market Rules & No Admin (`market_rules_frozen_no_admin`)**:
    1. Across ANY `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0`:
       - ALL `DexBirthFrozenOff` bytes on `df.dexKey` are permanently immutable,
       - ALL `MktBirthFrozenOff` bytes on EVERY live market are permanently immutable,
       - `MAGIC_CLOSED` is permanently absorbing on every account.
    2. Every deleted admin opcode unconditionally fails `PErr.invalidInstruction`:
       - Core `Program.dispatch`: Ops `1`, `3`, `20`, and `op ≥ 24` (`dispatch_dead_ops_always_fail`),
       - `OracleAdapter.dispatch`: Ops `2`, `3`, `4` (`T5.oracleAdapter_op_ge2_always_fails`),
       - `OracleAmmMatcher.dispatch`: Ops `1`, `3` (`T5.oracleAmm_op1_always_fails` / `op3`). -/
theorem market_rules_frozen_no_admin
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {d0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hd0 : c0.accts df.dexKey = some d0) :
    (∃ dN, cN.accts df.dexKey = some dN ∧ isLiveDexAcct df.percProgId dN ∧
      ∀ i, DexBirthFrozenOff i → byteArrayRead dN.data i = byteArrayRead d0.data i) ∧
    (∀ mKey a0 aN,
      c0.accts mKey = some a0 → isLiveMktAcct df.percProgId a0 →
      cN.accts mKey = some aN → isLiveMktAcct df.percProgId aN →
      ∀ i, MktBirthFrozenOff i → byteArrayRead aN.data i = byteArrayRead a0.data i) ∧
    (∀ k a0, c0.accts k = some a0 → isClosedAcct df.percProgId a0 →
      ∃ aN, cN.accts k = some aN ∧ isClosedAcct df.percProgId aN) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
       (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1 →
      1 ≤ ix.len.toNat →
      isDeadOp (s.readU8 ix.ptr) →
      Program.dispatch input s = .err PErr.invalidInstruction s) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
       (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1 →
      1 ≤ ix.len.toNat →
      2 ≤ (s.readU8 ix.ptr).toNat →
      OracleAdapter.dispatch input s = .err PErr.invalidInstruction s) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
       (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1 →
      1 ≤ ix.len.toNat →
      (s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 3) →
      OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s) := by
  refine ⟨dex_birthFrozen_over_trace hDisp hAvoid hTr hInv0 hd0,
    fun mKey a0 aN h0 hL0 hN hLN => liveMkt_birthFrozen_over_trace hDisp hAvoid hTr h0 hL0 hN hLN,
    fun k a0 h0 hCl0 => closed_absorbing_over_trace hDisp hAvoid hTr h0 hCl0,
    fun input s s1 n acc0 ix progId hP hLen hDead =>
      dispatch_dead_ops_always_fail input s s1 n acc0 ix progId hP hLen hDead,
    fun input s s1 n acc0 ix progId hP hLen hGe2 =>
      T5.oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hP hLen hGe2,
    fun input s s1 n acc0 ix progId hP hLen hOp => ?_⟩
  rcases hOp with h1 | h3
  · exact T5.oracleAmm_op1_always_fails input s s1 n acc0 ix progId hP hLen h1
  · exact T5.oracleAmm_op3_always_fails input s s1 n acc0 ix progId hP hLen h3

/-! #### 13. Exact & Bounded Account Balance Ledger (P12) -/

/-- **PROMISE 13 — Exact & Bounded Account Balance Ledger (`account_balance_ledger_exact_and_bounded`)**:
    Across ANY `PercolatorAgaveTrace c0 cN`, for ANY portfolio `pKey` owned by `u` that is
    active at `c0` and `cN`, there exists a concrete `entries : List PortfolioLedgerEntry` such that:
    1. `BoundedLedgerChain df u pKey c0 cN entries` (EVERY entry satisfies non-tautological
       `Spec.BoundedEventValid` — ZERO arbitrary `capDelta`!), AND
    2. Exact telescoping balance-history equation:
       `(chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) = traceNetDelta pKey entries`! -/
theorem account_balance_ledger_exact_and_bounded
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk df u pKey c0)
    (hActN : ChainActivePflOk df u pKey cN) :
    ∃ entries,
      BoundedLedgerChain df u pKey c0 cN entries ∧
      (chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) =
        traceNetDelta pKey entries := by
  obtain ⟨entries, hChain, _⟩ := fold_boundedLedgerChain_of_active hDisp hAvoid hTr hAct0 hActN
  exact ⟨entries, hChain, hChain.telescopes⟩

/-! ===========================================================================
    SECTION 5: W1 (`MessageLayer.SanitizedTx` / `execMultiIxTx`) &
               W4 (`ProgramDataExec.LoaderLinkedTrace`) LIFTS
    =========================================================================== -/

private theorem execCompiledIxs_refines_percolatorAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {msg : SolanaMessage} {sigs : List ByteArray}
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hCrypto : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = df.percProgId →
        1 ≤ ix.data.size ∧ byteArrayRead ix.data 0 = IxOp.tradeWithMatcher)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2) :
    ∀ (ixs : List CompiledIx) (c cFinal : Chain),
      (∀ ix ∈ ixs, ix ∈ msg.instructions) →
      SanitizedTx verifySig msgBytes c msg sigs →
      execCompiledIxs df.percProgId Program.dispatch hCpi extExec msg c ixs = some cFinal →
      PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c cFinal := by
  intro ixs
  induction ixs with
  | nil => intro c cFinal _ _ hEq; cases hEq; exact PercolatorAgaveTrace.refl c
  | cons ix rest ih =>
    intro c cFinal hSub hSan hEq
    unfold execCompiledIxs at hEq
    cases hOne : execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c ix with
    | none => rw [hOne] at hEq; cases hEq
    | some c1 =>
      rw [hOne] at hEq
      have hIxIn : ix ∈ msg.instructions := hSub ix List.mem_cons_self
      have hBound1 : ChainDataBounded c1 := hDataBoundStep ix hIxIn c c1 hSan.chainDataBound hOne
      have hSan1 : SanitizedTx verifySig msgBytes c1 msg sigs :=
        { hSan with chainDataBound := hBound1 }
      have hRest := ih c1 cFinal (fun x hx => hSub x (List.mem_cons_of_mem ix hx)) hSan1 hEq
      have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
      have hB : AgaveTxBounds c (toTxAccMetas msg ix) (msgSigners msg) ix.data :=
        sanitizedTx_implies_serializeBounds hSan hIxIn
      have hStep : ∃ s, PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c c1 s := by
        unfold execCompiledIx at hOne; dsimp only at hOne
        by_cases hPid : (ixProgramId msg ix == df.percProgId) = true
        · simp only [hPid, ↓reduceIte] at hOne
          have hPidEq : ixProgramId msg ix = df.percProgId := beq_iff_eq.mp hPid
          cases hRun : Program.dispatch ACC_MEM_LO
              (serializeTxWithCpi c (toTxAccMetas msg ix) (msgSigners msg) ix.data df.percProgId hCpi) with
          | err _ _ => rw [hRun] at hOne; cases hOne
          | ok u sPost =>
            cases u; rw [hRun] at hOne; cases hOne
            have hExec : executeChainTxnWithCpi c df.percProgId Program.dispatch
                (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi =
                commitTx c (toTxAccMetas msg ix) (msgSigners msg) sPost := by
              unfold executeChainTxnWithCpi; dsimp only; rw [hRun]
            rw [← hExec]
            rcases hCpiMode with rfl | hOp23All
            · exact ⟨msgSigners msg,
                PercolatorAgaveStep.targetTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data hB hSign⟩
            · exact ⟨msgSigners msg,
                PercolatorAgaveStep.matcherTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data
                  hCpi hPol (hOp23All ix hIxIn hPidEq) hB (fun k hk => Or.inl (hSign k hk))⟩
        · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
          have hNe : ixProgramId msg ix ≠ df.percProgId := fun heq => hPid (beq_iff_eq.mpr heq)
          exact ⟨[], PercolatorAgaveStep.externalTx (ixProgramId msg ix) hNe
            (hExtSound (ixProgramId msg ix) c (toTxAccMetas msg ix) (msgSigners msg) ix.data c1 hNe hSign hOne)⟩
      rcases hStep with ⟨_, hS⟩
      exact PercolatorAgaveTrace.trans (PercolatorAgaveTrace.single hS) hRest

/-- **W1+W2+W3 Refinement (`sanitized_multiIx_refines_percolatorAgaveTrace`)**:
    ANY Agave `SanitizedTx` under `Ed25519CryptoAssumptions` and `CpiPolicyAgave` — whether it
    commits ALL instructions sequentially OR rolls back atomically — refines `PercolatorAgaveTrace`
    (and therefore ALSO `LeanSVM.Verify.ExtendedChainTrace`)! -/
theorem sanitized_multiIx_refines_percolatorAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = df.percProgId →
        1 ≤ ix.data.size ∧ byteArrayRead ix.data 0 = IxOp.tradeWithMatcher)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      c (execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c) := by
  unfold execMultiIxTx
  cases hRun : execCompiledIxs df.percProgId Program.dispatch hCpi extExec msg c msg.instructions with
  | none => exact PercolatorAgaveTrace.refl c
  | some cFinal =>
    exact execCompiledIxs_refines_percolatorAgaveTrace hPol hCrypto hCpiMode hExtSound hDataBoundStep
      msg.instructions c cFinal (fun _ h => h) hSan hRun

/-- **W1 Zero-Extra-DataBound Single-Ix Refinement (`sanitized_singleIx_refines_percolatorAgaveTrace`)**:
    For a single-instruction `SanitizedTx` (`msg.instructions = [cix]`), `hSan.chainDataBound`
    alone suffices (zero `hDataBoundStep` needed)! -/
theorem sanitized_singleIx_refines_percolatorAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray} {cix : CompiledIx}
    (hSingle : msg.instructions = [cix])
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      (ixProgramId msg cix = df.percProgId →
        1 ≤ cix.data.size ∧ byteArrayRead cix.data 0 = IxOp.tradeWithMatcher))
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      c (execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c) := by
  unfold execMultiIxTx
  rw [hSingle]
  unfold execCompiledIxs
  cases hOne : execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c cix with
  | none => exact PercolatorAgaveTrace.refl c
  | some c1 =>
    unfold execCompiledIxs
    have hIxIn : cix ∈ msg.instructions := by rw [hSingle]; exact List.mem_cons_self
    have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
    have hB : AgaveTxBounds c (toTxAccMetas msg cix) (msgSigners msg) cix.data :=
      sanitizedTx_implies_serializeBounds hSan hIxIn
    unfold execCompiledIx at hOne; dsimp only at hOne
    by_cases hPid : (ixProgramId msg cix == df.percProgId) = true
    · simp only [hPid, ↓reduceIte] at hOne
      have hPidEq : ixProgramId msg cix = df.percProgId := beq_iff_eq.mp hPid
      cases hRun : Program.dispatch ACC_MEM_LO
          (serializeTxWithCpi c (toTxAccMetas msg cix) (msgSigners msg) cix.data df.percProgId hCpi) with
      | err _ _ => rw [hRun] at hOne; cases hOne
      | ok u sPost =>
        cases u; rw [hRun] at hOne; cases hOne
        have hExec : executeChainTxnWithCpi c df.percProgId Program.dispatch
            (toTxAccMetas msg cix) (msgSigners msg) cix.data hCpi =
            commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost := by
          unfold executeChainTxnWithCpi; dsimp only; rw [hRun]
        rw [← hExec]
        rcases hCpiMode with rfl | hOp23
        · exact PercolatorAgaveTrace.single
            (PercolatorAgaveStep.targetTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data hB hSign)
        · exact PercolatorAgaveTrace.single
            (PercolatorAgaveStep.matcherTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data
              hCpi hPol (hOp23 hPidEq) hB (fun k hk => Or.inl (hSign k hk)))
    · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
      have hNe : ixProgramId msg cix ≠ df.percProgId := fun heq => hPid (beq_iff_eq.mpr heq)
      exact PercolatorAgaveTrace.single
        (PercolatorAgaveStep.externalTx (ixProgramId msg cix) hNe
          (hExtSound (ixProgramId msg cix) c (toTxAccMetas msg cix) (msgSigners msg) cix.data c1 hNe hSign hOne))

/-- **W1 HEADLINE LIFT (`sanitized_multiIx_preserves_promises`)**:
    ANY Agave `SanitizedTx` executed atomically via `execMultiIxTx` preserves `ChainGlobalInv df`
    AND inherits EVERY trace-level user promise (`deposit_credited_and_vault_solvent`,
    `cross_market_rug_isolation`, `adl_only_on_own_market_bankruptcy_and_value_bounded`,
    `lp_no_dilution_or_self_trade_drain`, `market_rules_frozen_no_admin`,
    `account_balance_ledger_exact_and_bounded`) AND refines `ExtendedChainTrace`! -/
theorem sanitized_multiIx_preserves_promises
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = df.percProgId →
        1 ≤ ix.data.size ∧ byteArrayRead ix.data 0 = IxOp.tradeWithMatcher)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2)
    (hInv0 : ChainGlobalInv df c) :
    let c' := execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c c' ∧
    ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c c' ∧
    ChainGlobalInv df c' := by
  have hTr := sanitized_multiIx_refines_percolatorAgaveTrace
    (allowedInboundPdas := allowedInboundPdas) hSan hCrypto hPol hCpiMode hExtSound hDataBoundStep
  exact ⟨hTr, hTr.toExtendedChainTrace, hTr.preserves_globalInv hDisp hAvoid hInv0⟩

/-- Direct `MessageLayer.multiIxTx_preserves_of_trace_inv` bridge for ANY invariant proved
    over `LeanSVM.Verify.ExtendedChainTrace df.percProgId Program.dispatch`. -/
theorem extendedChainTrace_sanitized_multiIx_preserves
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {Inv : Chain → Prop} {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hInvTrace : ∀ c0 cN,
      ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
        (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c0 cN →
      Inv c0 → Inv cN)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave df.percProgId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    (hInit : Inv c) :
    Inv (execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c) :=
  multiIxTx_preserves_of_trace_inv hInvTrace hSan hCrypto hPol hExtSound hInit

/-! #### W4: `ProgramData`-Linked Execution (`PercolatorLoaderLinkedTrace`) & Certified ELF Freeze -/

/-- **W4 `ProgramData`-Linked Percolator Step (`PercolatorLoaderLinkedStep`)**:
    Dynamically executes `execOfBytes (liveElfBytes c progDataKey)` on every `targetTx`,
    `inboundCpi`, and `matcherTx` (with `progDataKey` read-only and `AgaveTxBounds`), interleaved
    with `tick`, `loaderOp` (`BpfLoaderStep`), `loaderClose` (`BPFUpgradeableLoader::Close`),
    and W3 `externalTx` (`AgaveExternalIxStep`)! -/
inductive PercolatorLoaderLinkedStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (progDataKey : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c c'
  | loaderOp {c c' : Chain}
      (hLoader : BpfLoaderStep progDataKey c c')
      (hNe : BPF_UPGRADEABLE_LOADER_ID ≠ df.percProgId)
      (hExt : AgaveExternalIxStep BPF_UPGRADEABLE_LOADER_ID tcb.isOffCurve
                (fun k => k = df.vaultPdaKey) allowedSigners c c') :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c c'
  | loaderClose {c c' : Chain} {a : ChainAcct} {auth : Pubkey} (signers : List Pubkey)
      (hGet : c.accts progDataKey = some a) (hPd : a.isProgramData)
      (hAuth : a.upgradeAuthority = some auth) (hSig : auth ∈ signers)
      (hClosed : c'.accts progDataKey = none)
      (hNe : BPF_UPGRADEABLE_LOADER_ID ≠ df.percProgId)
      (hExt : AgaveExternalIxStep BPF_UPGRADEABLE_LOADER_ID tcb.isOffCurve
                (fun k => k = df.vaultPdaKey) allowedSigners c c') :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c c'
  | externalTx {c c' : Chain} (extProgId : Pubkey)
      (hNe : extProgId ≠ df.percProgId)
      (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c c')
      (hPdOwned : ∀ a, c.accts progDataKey = some a → a.owner = BPF_UPGRADEABLE_LOADER_ID →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts progDataKey = some { a with lamports := lam' }) :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c c'
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
      (hPdRO : metaIsWritable metas progDataKey = false) :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId (execOfBytes (liveElfBytes c progDataKey))
          metas signers ix defaultCpiHandler)
  | inboundCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hPdRO : metaIsWritable metas progDataKey = false) :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId (execOfBytes (liveElfBytes c progDataKey))
          metas signers ix defaultCpiHandler)
  | matcherTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
      (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hPdRO : metaIsWritable metas progDataKey = false) :
      PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c
        (executeChainTxnWithCpi c df.percProgId (execOfBytes (liveElfBytes c progDataKey))
          metas signers ix hCpi)

/-- Multi-step W4 `ProgramData`-linked Percolator trace. -/
inductive PercolatorLoaderLinkedTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (progDataKey : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) :
      PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c c
  | step {c0 c1 c2 : Chain}
      (hTr : PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c0 c1)
      (hS : PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c1 c2) :
      PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c0 c2

private theorem agaveExternalIxStep_to_effects
    {progId extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hNe : extProgId ≠ progId)
    (hExt : AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
    AgaveExternalEffects progId isOffCurve isProgPda allowedSigners c c' := by
  refine ⟨fun k a hGet hOwn => hExt.ownerRule k a hGet (by rw [hOwn]; exact hNe.symm),
          fun k a' hNone hSome hOwn => hExt.assignZeroInit progId k a' hNe.symm (Or.inl hNone) hSome hOwn,
          fun k a hGet hInit hOwnNoSign hDelNoSign => ?_,
          hExt.slotMono⟩
  by_cases hSpl : extProgId = splTokenProgId
  · obtain ⟨signers, hValid, hRule⟩ := hExt.splTokenRule hSpl
    rcases hRule k a hGet hInit with hCred | hOwnIn | ⟨hDelNz, hDelIn⟩
    · exact hCred
    · exact absurd hOwnNoSign (hValid a.splOwner hOwnIn)
    · rcases hDelNoSign with hZ | hCannot
      · exact absurd hZ hDelNz
      · exact absurd hCannot (hValid a.splDelegate hDelIn)
  · obtain ⟨lam', _, hPost⟩ := hExt.ownerRule k a hGet (by rw [hInit.1]; exact Ne.symm hSpl)
    exact ⟨{ a with lamports := lam' }, hPost, hInit, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Every `PercolatorLoaderLinkedStep` embeds directly into `ProgramDataExec.LoaderLinkedStep`. -/
theorem PercolatorLoaderLinkedStep.toLoaderLinkedStep
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c1 c2 : Chain}
    (hS : PercolatorLoaderLinkedStep df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c1 c2) :
    LoaderLinkedStep df.percProgId progDataKey execOfBytes tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c1 c2 := by
  cases hS with
  | tick hSlot hAccts => exact LoaderLinkedStep.tick hSlot hAccts
  | loaderOp hL hNe hExt =>
    exact LoaderLinkedStep.loaderOp hL (agaveExternalIxStep_to_effects hNe hExt)
  | loaderClose signers hGet hPd hAuth hSig hCl hNe hExt =>
    exact LoaderLinkedStep.loaderClose signers hGet hPd hAuth hSig hCl
      (agaveExternalIxStep_to_effects hNe hExt)
  | externalTx _ hNe hExt hPdOwned =>
    exact LoaderLinkedStep.externalTx (agaveExternalIxStep_to_effects hNe hExt) hPdOwned
  | targetTx metas signers ix _ hSign hPdRO =>
    exact LoaderLinkedStep.targetTx c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) hSign hPdRO
  | inboundCpi metas signers ix _ hSign hPdRO =>
    exact LoaderLinkedStep.inboundCpi c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId) hSign hPdRO
  | matcherTx metas signers ix hCpi hPol _ _ hSign hPdRO =>
    exact LoaderLinkedStep.inboundCpi c1 metas signers ix hCpi hPol hSign hPdRO

/-- Every `PercolatorLoaderLinkedTrace` embeds directly into `ProgramDataExec.LoaderLinkedTrace`. -/
theorem PercolatorLoaderLinkedTrace.toLoaderLinkedTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain}
    (hTr : PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c0 cN) :
    LoaderLinkedTrace df.percProgId progDataKey execOfBytes tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | refl => exact LoaderLinkedTrace.refl _
  | step _ hS ih => exact LoaderLinkedTrace.step ih hS.toLoaderLinkedStep

/-- **W4 HEADLINE REFINEMENT (`frozen_loaderLinked_refines_percolatorAgaveTrace`)**:
    Once `progDataKey` is frozen (`isFrozenProgramData`, upgrade authority = `None`) and holds
    the certified `percolator.so` ELF bytes `binding.elfBytes` (`binding.entrypoint = Program.dispatch`),
    across **ANY** `PercolatorLoaderLinkedTrace c0 cN`:
    1. `progDataKey` stays permanently frozen with identical `liveElfBytes cN progDataKey = binding.elfBytes`,
    2. `ExtendedChainTrace df.percProgId Program.dispatch ... c0 cN` holds (via
       `frozen_loaderLinkedTrace_certified_elf_refines`), AND
    3. `PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN` holds! -/
theorem frozen_loaderLinked_refines_percolatorAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding df.percProgId}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c0 cN)
    (hPd0 : c0.accts progDataKey = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hHolds0 : programDataHoldsElf binding.elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size)
    (hBindEp : binding.entrypoint = Program.dispatch)
    (hExecElf : execOfBytes binding.elfBytes = Program.dispatch) :
    (∃ aN, cN.accts progDataKey = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf binding.elfBytes aN ∧
      liveElfBytes cN progDataKey = binding.elfBytes) ∧
    ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c0 cN ∧
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN := by
  have hLive0 : liveElfBytes c0 progDataKey = binding.elfBytes :=
    liveElfBytes_eq_of_programDataHoldsElf hPd0 hHolds0 hExactSize
  have hAgave : (∃ lamN, a0.lamports.toNat ≤ lamN.toNat ∧
      cN.accts progDataKey = some { a0 with lamports := lamN } ∧
      ({ a0 with lamports := lamN } : ChainAcct).isFrozenProgramData ∧
      liveElfBytes cN progDataKey = binding.elfBytes) ∧
      PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN := by
    induction hTr with
    | refl =>
      exact ⟨⟨a0.lamports, Nat.le_refl _, hPd0, hFrozen0, hLive0⟩, PercolatorAgaveTrace.refl c0⟩
    | @step c1 c2 _ hS ih =>
      rcases ih with ⟨⟨lam1, hLamLe1, hPd1, hFrz1, hElf1⟩, hTr1⟩
      cases hS with
      | tick hSlot hAccts =>
        exact ⟨⟨lam1, hLamLe1, by rw [hAccts]; exact hPd1, hFrz1,
          (liveElfBytes_eq_of_acct_eq (by rw [hAccts])).trans hElf1⟩,
          PercolatorAgaveTrace.step hTr1 (PercolatorAgaveStep.tick hSlot hAccts)⟩
      | loaderOp hLoader hNe hExt =>
        cases hLoader with
        | upgrade _ hGet _ hAuth =>
          rw [hPd1] at hGet; cases hGet
          rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
        | setAuthority _ hGet _ hAuth =>
          rw [hPd1] at hGet; cases hGet
          rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
        | noop hSame =>
          exact ⟨⟨lam1, hLamLe1, hSame.trans hPd1, hFrz1,
            (liveElfBytes_eq_of_acct_eq hSame).trans hElf1⟩,
            PercolatorAgaveTrace.step hTr1
              (PercolatorAgaveStep.externalTx BPF_UPGRADEABLE_LOADER_ID hNe hExt)⟩
      | loaderClose _ hGet _ hAuth =>
        rw [hPd1] at hGet; cases hGet
        rw [ChainAcct.isFrozenProgramData_auth_none hFrz1] at hAuth; cases hAuth
      | externalTx extProgId hNe hExt hPdOwned =>
        obtain ⟨lam2, hLam12, hPd2⟩ := hPdOwned { a0 with lamports := lam1 } hPd1 hFrz1.1.1
        exact ⟨⟨lam2, Nat.le_trans hLamLe1 hLam12, hPd2,
          ChainAcct.isFrozenProgramData_with_lamports lam2 hFrozen0,
          (liveElfBytes_eq_of_lamports_update hPd0 hPd2).trans hLive0⟩,
          PercolatorAgaveTrace.step hTr1 (PercolatorAgaveStep.externalTx extProgId hNe hExt)⟩
      | targetTx metas signers ix hB hSign hPdRO =>
        have hEp : execOfBytes (liveElfBytes c1 progDataKey) = Program.dispatch := by
          rw [hElf1, hExecElf]
        have hROEq := executeChainTxnWithCpi_readOnly_eq c1 df.percProgId
          (execOfBytes (liveElfBytes c1 progDataKey)) metas signers ix defaultCpiHandler hPdRO
        refine ⟨⟨lam1, hLamLe1, hROEq.trans hPd1, hFrz1,
          (liveElfBytes_eq_of_acct_eq hROEq).trans hElf1⟩,
          PercolatorAgaveTrace.step (signers := signers) hTr1 ?_⟩
        rw [hEp]; exact PercolatorAgaveStep.targetTx c1 metas signers ix hB hSign
      | inboundCpi metas signers ix hB hSign hPdRO =>
        have hEp : execOfBytes (liveElfBytes c1 progDataKey) = Program.dispatch := by
          rw [hElf1, hExecElf]
        have hROEq := executeChainTxnWithCpi_readOnly_eq c1 df.percProgId
          (execOfBytes (liveElfBytes c1 progDataKey)) metas signers ix defaultCpiHandler hPdRO
        refine ⟨⟨lam1, hLamLe1, hROEq.trans hPd1, hFrz1,
          (liveElfBytes_eq_of_acct_eq hROEq).trans hElf1⟩,
          PercolatorAgaveTrace.step (signers := signers) hTr1 ?_⟩
        rw [hEp]; exact PercolatorAgaveStep.inboundCpi c1 metas signers ix hB hSign
      | matcherTx metas signers ix hCpi hPol hOp23 hB hSign hPdRO =>
        have hEp : execOfBytes (liveElfBytes c1 progDataKey) = Program.dispatch := by
          rw [hElf1, hExecElf]
        have hROEq := executeChainTxnWithCpi_readOnly_eq c1 df.percProgId
          (execOfBytes (liveElfBytes c1 progDataKey)) metas signers ix hCpi hPdRO
        refine ⟨⟨lam1, hLamLe1, hROEq.trans hPd1, hFrz1,
          (liveElfBytes_eq_of_acct_eq hROEq).trans hElf1⟩,
          PercolatorAgaveTrace.step (signers := signers) hTr1 ?_⟩
        rw [hEp]; exact PercolatorAgaveStep.matcherTx c1 metas signers ix hCpi hPol hOp23 hB hSign
  have hBase := frozen_loaderLinkedTrace_certified_elf_refines hTr.toLoaderLinkedTrace
    hPd0 hFrozen0 hHolds0 hExactSize (by rw [hBindEp]; exact hExecElf)
  refine ⟨hBase.1, ?_, hAgave.2⟩
  rw [← hBindEp]; exact hBase.2

/-- **W4 HEADLINE LIFT (`frozen_loaderLinked_preserves_promises`)**:
    Once `progDataKey` is frozen with certified `percolator.so` ELF bytes (`binding.entrypoint = Program.dispatch`),
    EVERY `PercolatorLoaderLinkedTrace` preserves:
    - permanent `ProgramData` freeze and exact `liveElfBytes = binding.elfBytes`,
    - `ChainGlobalInv df cN` (4-bucket vault solvency, `rewardBps ≤ BPS_DEN`, receipt bounds,
      S1(a) `ChainMktNoBankruptcyNoAdl`, and `ChainMktAdlProRataInv`), AND
    - `PercolatorAgaveTrace df tcb ... c0 cN` (directly instantiating ALL headline promises P1–P12)! -/
theorem frozen_loaderLinked_preserves_promises
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {binding : CertifiedElfBinding df.percProgId}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    (hTr : PercolatorLoaderLinkedTrace df tcb progDataKey execOfBytes allowedSigners allowedInboundPdas c0 cN)
    (hPd0 : c0.accts progDataKey = some a0) (hFrozen0 : a0.isFrozenProgramData)
    (hHolds0 : programDataHoldsElf binding.elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size)
    (hBindEp : binding.entrypoint = Program.dispatch)
    (hExecElf : execOfBytes binding.elfBytes = Program.dispatch)
    (hInv0 : ChainGlobalInv df c0) :
    (∃ aN, cN.accts progDataKey = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf binding.elfBytes aN ∧
      liveElfBytes cN progDataKey = binding.elfBytes) ∧
    ChainGlobalInv df cN ∧
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN := by
  obtain ⟨hFrzN, _, hAgave⟩ := frozen_loaderLinked_refines_percolatorAgaveTrace
    hTr hPd0 hFrozen0 hHolds0 hExactSize hBindEp hExecElf
  exact ⟨hFrzN, hAgave.preserves_globalInv hDisp hAvoid hInv0, hAgave⟩

/-- **W4 Concrete Mainnet Freeze Specialization (`mainnet_frozen_loaderLinked_preserves_promises`)**:
    Instantiates `frozen_loaderLinked_preserves_promises` on concrete Solana Mainnet-Beta
    (`MainnetFacts.mainnetDeploymentFacts`, `MainnetFacts.mainnetPercolatorTCB`,
     `MainnetFacts.mainnetAllowedInboundPdas`, `MainnetFacts.mainnetAllProgramsFrozen`) with
    ZERO external PDA-separation hypotheses (discharged by kernel `decide` in `MainnetFacts`)! -/
theorem mainnet_frozen_loaderLinked_preserves_promises
    (hUnique : PdaTargetSeedUnique MainnetFacts.MAINNET_VAULT_PDA
      (pda3SeedsBytes TAG_DEX_VAULT MainnetFacts.MAINNET_DEX MainnetFacts.MAINNET_VAULT_BUMP)
      (pubkeyToBytes MainnetFacts.MAINNET_PERCOLATOR_PROG))
    {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hDisp : PercolatorDispatchStepSummary MainnetFacts.mainnetDeploymentFacts
      (MainnetFacts.mainnetPercolatorTCB hUnique))
    (hTr : PercolatorLoaderLinkedTrace MainnetFacts.mainnetDeploymentFacts
      (MainnetFacts.mainnetPercolatorTCB hUnique) pdPerc execOfBytes
      allowedSigners MainnetFacts.mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0)
    (hAllFrozen : MainnetFacts.mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch)
    (hInv0 : ChainGlobalInv MainnetFacts.mainnetDeploymentFacts c0) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf elfBytes aN ∧
      liveElfBytes cN pdPerc = elfBytes) ∧
    ChainGlobalInv MainnetFacts.mainnetDeploymentFacts cN ∧
    PercolatorAgaveTrace MainnetFacts.mainnetDeploymentFacts
      (MainnetFacts.mainnetPercolatorTCB hUnique)
      allowedSigners MainnetFacts.mainnetAllowedInboundPdas c0 cN := by
  rcases hAllFrozen.1 with ⟨aF, hPdF, hFrzF⟩
  rw [hPd0] at hPdF; cases hPdF
  exact frozen_loaderLinked_preserves_promises
    (binding := MainnetFacts.mainnetPercolatorBinding elfBytes)
    hDisp MainnetFacts.mainnetAllowedInboundPdas_ne_vault
    hTr hPd0 hFrzF hHolds0 hExactSize rfl hExecElf hInv0

end Percolator.Verify.Promises
