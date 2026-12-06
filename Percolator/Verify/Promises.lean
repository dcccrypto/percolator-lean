/-
  Percolator.Verify.Promises
  Headline Plain-English User Product-Action Promises (P1–P12), Constructive Genesis
  Reachability (Item 4), Cross-Margin + Bounded-Fronting Headline Scenarios, &
  Full W1–W4 Lifts (delegated to `LeanSVM.Verify.ProgramTrace`) for `percolator-lean` v2:

    - Reuses `LeanSVM.Verify.ProgramTrace` (`ProgramAgaveStep`, `ProgramAgaveTrace`,
      `KeyNeverSigns`, `TraceLedger`, `trace_preserves_inv`, `programTrace_to_ledger`,
      `multiIxTx_to_programTrace`, `singleIxTx_to_programTrace`,
      `ProgramLoaderLinkedStep`, `ProgramLoaderLinkedTrace`,
      `loaderLinkedTrace_to_programTrace`, `loaderLinkedTrace_preserves_of_programTrace_inv`).

    - Integrates Core insurance custody (`ChainMktMaxFrontValid`, `MktInsStepLaw`,
      `acctMktInsuranceAuth`), standalone `InsuranceModule` (`T11.insurance_lp_unconditional_cash_floor`),
      bounded fronting (`frontWriteOff`, `I + F` combined conservation), and Audit Items 1, 2, 4, 5:
        * Item 1: Byte-linked `SettleRecord` (`r.linkedToChain`) & whole-trace `OracleMarkClamped`,
        * Item 2: Bounded `.signedTrade` & multi-leg `.matcherTrade` capital lower bounds,
        * Item 4: Constructive genesis reachability (`exists_chainGlobalInv_genesis` &
                  `initDex_establishes_chainGlobalInv` on compiled `Program.dispatch` Op 0),
        * Item 5: Exact 1-ULP per-user ADL scaling bracket (`AdlScaleBound`,
                  `perUser_adl_chain_bounds`, `perUser_adl_effQty_bounds`).

    - All 15 Headline User Product-Action Promises:
        1.  `deposit_credited_and_vault_solvent`                          (Deposit / P7 + Prize 3)
        2.  `withdraw_above_im_in_one_tx`                                 (Withdraw / P7 + T2)
        3.  `only_you_or_your_opted_in_matcher_can_trade`                 (Trade / P10 + Item 2)
        4.  `trade_fee_and_funding_bounded`                               (Fees & Funding / P5)
        5.  `price_speed_limit_and_survival`                              (Hold / P3 + Item 1)
        6.  `cross_market_rug_isolation`                                  (TRUE P1 + Item 1)
        7.  `liquidation_only_below_mm_with_capped_fee`                   (Liquidation / P2 + S1(a))
        8.  `adl_only_on_own_market_bankruptcy_and_value_bounded`         (TRUE P4 + Fronting + Item 5)
        9.  `winnings_paid_prorata_no_queue_jumping`                      (Pro-rata / P9)
        10. `outage_exit_bounded_slots_and_txs`                           (Outage exit / P8)
        11. `lp_no_dilution_or_self_trade_drain`                          (Core Custody + T11 LP Cash Floor / P11)
        12. `market_rules_frozen_no_admin`                                (Frozen rules / P6)
        13. `account_balance_ledger_exact_and_bounded`                    (Exact ledger / P12 + Item 2)
        14. `good_market_users_and_insurance_immune_to_bad_market_blowup` (Cross-margin + Fronting isolation)
        15. `fronted_profit_reusable_across_markets`                      (1-tx Fronting + Senior repay)
        +   `exists_chainGlobalInv_genesis` & `initDex_establishes_chainGlobalInv` (Item 4)
        +   `sanitized_multiIx_preserves_promises` & `frozen_loaderLinked_preserves_promises` (W1 + W4)

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 unconstrained existentials, 0 `UserSecurity.*` references.
-/
import LeanSVM.Verify.ProgramTrace
import Percolator.Verify.Spec
import Percolator.Verify.MainnetFacts
import Percolator.Verify.KernelSpecs
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T6ShareMath
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T9RewardModule
import Percolator.Verify.T10Rounding
import Percolator.Verify.T11InsuranceModule
import Percolator.Verify.T12LimitMatcher
import Percolator.Verify.Liveness
import Percolator.Verify.HandlerFramesA

namespace Percolator.Verify.Promises

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec

/-! ===========================================================================
    SECTION 1: STEP SUMMARY INTERFACE, `ProgramTrace` INSTANTIATION, & `ChainGlobalInv`
    =========================================================================== -/

/-- Op 23 (`tradeWithMatcher`) instruction guard for W2 arbitrary isolated external matchers. -/
abbrev percOp23Guard (ix : ByteArray) : Prop :=
  1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher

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
    and `u` is either on-curve (`¬ tcb.isOffCurve u`) or excluded from `allowedInboundPdas`.
    Directly delegates to `LeanSVM.Verify.KeyNeverSigns`. -/
abbrev UserNeverSigns {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (u : Pubkey) : Prop :=
  KeyNeverSigns tcb.isOffCurve allowedSigners allowedInboundPdas u

theorem userNeverSigns_not_mem_extended
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u : Pubkey} {signers : List Pubkey}
    (hU : UserNeverSigns tcb allowedSigners allowedInboundPdas u)
    (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers) :
    u ∉ signers :=
  keyNeverSigns_not_mem_extended hU hSign

/-- **Global Inductive Chain Invariant (`ChainGlobalInv`)**:
    Holds across every reachable state of `PercolatorAgaveTrace`, `SanitizedTx`/`execMultiIxTx` (W1),
    and frozen `LoaderLinkedTrace` (W4):
    1. 4-bucket global vault solvency (`C + I + R + F = V ≤ vaultTok.splAmount`),
    2. S1(a) `ChainMktNoBankruptcyNoAdl`, `ChainMktAdlProRataInv` (yielding `AdlScaleBound`),
       Core max-fronting configuration validity `ChainMktMaxFrontValid`, and Refactor #3
       Pot Mutex `ChainMktPotMutex` (`realizedPool = 0 ∨ insFronted = 0`) on every live market. -/
def ChainGlobalInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ChainDexConserved df c ∧
  (∀ mKey a, c.accts mKey = some a →
    ChainMktNoBankruptcyNoAdl df.percProgId a ∧
    ChainMktAdlProRataInv df.percProgId a ∧
    ChainMktMaxFrontValid df.percProgId a ∧
    ChainMktPotMutex df.percProgId a)

/-- Direct `AdlScaleBound` extraction from `ChainGlobalInv` for any live market. -/
theorem ChainGlobalInv.mktAdlScaleBound {df : DeploymentFacts} {c : Chain} {m : Pubkey} {a : ChainAcct}
    (hInv : ChainGlobalInv df c) (hGet : c.accts m = some a) (hLive : isLiveMktAcct df.percProgId a) :
    AdlScaleBound a :=
  let ⟨hNb, hAdl, _, _⟩ := hInv.2 m a hGet
  adlScaleBound_of_invs hLive hNb hAdl

/-- **Percolator Agave Chain Step (`PercolatorAgaveStep`)**:
    Direct instantiation of `LeanSVM.Verify.ProgramAgaveStep` covering all 5 Solana runtime
    transitions (`tick`, W3 `externalTx`, `targetTx`, `inboundCpi`, W2 `matcherTx` on Op 23). -/
abbrev PercolatorAgaveStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → List Pubkey → Prop :=
  ProgramAgaveStep df.percProgId Program.dispatch tcb.isOffCurve
    (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas percOp23Guard

/-- Multi-step Agave chain trace over `PercolatorAgaveStep` (`LeanSVM.Verify.ProgramAgaveTrace`). -/
abbrev PercolatorAgaveTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop :=
  ProgramAgaveTrace df.percProgId Program.dispatch tcb.isOffCurve
    (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas percOp23Guard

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

private theorem magic_market_ne_zero : MAGIC_MARKET ≠ 0 := by decide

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
    · obtain ⟨lam', hLam, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hOwn1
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
    (System Program, SPL Token v1, third-party DeFi) satisfies ALL `Spec.ChainStepSummary`
    properties plus the 3 lifecycle properties with ZERO extra assumptions! -/
noncomputable def PercolatorStepSummary.ofAgaveExternalIxStep
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {extProgId : Pubkey} {c1 c2 : Chain}
    (hNe : extProgId ≠ df.percProgId)
    (hExt : AgaveExternalIxStep extProgId tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2) :
    PercolatorStepSummary df c1 c2 [] where
  core := {
    dexConservedPres := fun hCons => by
      rcases hCons with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩
      obtain ⟨lamD, _, hd2⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hd hlive.1
      obtain ⟨v2, hv2, hinit2, hvm2, hvo2, hdel2, _, hAmtLe⟩ := ext_splVault_preserved hExt hv hinit hvo hdel
      exact ⟨hVt, { d with lamports := lamD }, v2, hd2, hlive, hm, hp, h4,
        hv2, hinit2, hvm2.trans hvm, hvo2.trans hvo, hdel2.trans hdel, Nat.le_trans hle hAmtLe⟩
    dirtyKeys := fun k => c2.accts k ≠ c1.accts k
    untouchedPres := fun _ hNot => Classical.not_not.mp hNot
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun _ a1 a2 h1 h2 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2; exact fun _ _ => rfl
    closedAbsorbing := fun _ a1 h1 hCl1 => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hCl1.1
      exact ⟨{ a1 with lamports := lam' }, hPost, hCl1⟩
    pflOwnerGated := fun _ a1 h1 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      exact ⟨{ a1 with lamports := lam' }, hPost, hLive1, rfl, rfl, rfl⟩
    mktMaxFrontPres := fun _ a1 a2 h1 h2 hFr1 hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'; exact hFr1 hLive2
    mktPotMutexPres := fun _ a1 a2 h1 h2 hPot1 hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'; exact hPot1 hLive2
    mktInsStep := fun _ a1 a2 h1 h2 _ hLive1 hLive2 => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2
      exact mktInsStepLaw_of_unchanged rfl rfl hLive1 hLive2
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun _ m1 m2 h1 h2 hLive1 _ => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun _ a1 a2 h1 h2 hNoBk1 _ hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'; exact hNoBk1 hLive2
    mktAdlProRataPres := fun _ a1 a2 h1 h2 _ hAdl1 hLive2 => by
      obtain ⟨a1', _, h1', _, _, rfl⟩ :=
        ext_live_backtrack hNe hExt h2 hLive2.1 (by rw [hLive2.2.2]; exact magic_market_ne_zero)
      rw [h1] at h1'; cases h1'; exact hAdl1 hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 hLive1 _ _ _ _ _ => by
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      rw [hPost] at h2; cases h2
      exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun _ _ hOk => by
      rcases hOk with ⟨a1, h1, hLive1, hDex1, hOwn1⟩
      obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
      exact ⟨.noop, ⟨a1, { a1 with lamports := lam' }, h1, hPost, hLive1, hLive1,
        hDex1, hOwn1, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  }
  noNoneToLiveMkt := fun m a2 h1 h2 hLive2 => by
    have hZ := hExt.assignZeroInit df.percProgId m a2 hNe.symm (Or.inl h1) h2 hLive2.1
    exact magic_market_ne_zero (hLive2.2.2.symm.trans (acctMagic_zero_of_allZero hZ))
  liveMktStayOrClose := fun _ a1 h1 hLive1 => by
    obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
    exact ⟨{ a1 with lamports := lam' }, hPost, Or.inl hLive1⟩
  noDeficitWithoutShortfall := fun _ a1 a2 h1 h2 hLive1 _ h0 hNe0 => by
    obtain ⟨lam', _, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt h1 hLive1.1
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
  | externalTx _ hNe hExt =>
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
  rcases hInv with ⟨hCons, hMkts⟩
  refine ⟨w.core.dexConservedPres hCons, fun m a2 h2 => ?_⟩
  cases h1 : c1.accts m with
  | none =>
    have hNotLive := w.noNoneToLiveMkt m a2 h1 h2
    exact ⟨fun hL => absurd hL hNotLive, fun hL => absurd hL hNotLive,
           fun hL => absurd hL hNotLive, fun hL => absurd hL hNotLive⟩
  | some a1 =>
    have ⟨hNoBk1, hAdl1, hMaxFr1, hPot1⟩ := hMkts m a1 h1
    exact ⟨w.core.mktNoBankruptcyNoAdlPres m a1 a2 h1 h2 hNoBk1 hAdl1,
           w.core.mktAdlProRataPres m a1 a2 h1 h2 hNoBk1 hAdl1,
           w.core.mktMaxFrontPres m a1 a2 h1 h2 hMaxFr1,
           w.core.mktPotMutexPres m a1 a2 h1 h2 hPot1⟩

/-- Multi-step preservation of `ChainGlobalInv` over ANY `PercolatorAgaveTrace`
    (delegated to `LeanSVM.Verify.trace_preserves_inv`). -/
theorem PercolatorAgaveTrace.preserves_globalInv
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0) :
    ChainGlobalInv df cN :=
  trace_preserves_inv
    (fun _ _ _ hInv hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      exact w.preserves_globalInv hInv)
    hInv0 hTr

/-! ===========================================================================
    SECTION 2: CONSTRUCTIVE GENESIS REACHABILITY (AUDIT ITEM 4)
    =========================================================================== -/

private theorem ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by decide) : (b + c).toNat = b.toNat + n := by
  rw [UInt64.toNat_add, hc]; exact Nat.mod_eq_of_lt h

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx => h x (by unfold inSpan at hx; unfold inSpanNat; have : (4 : UInt64).toNat = 4 := rfl; exact hx)

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => h x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact hx)

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => h x (by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; exact hx)

private theorem readU64_writeU64_self (s : SvmState) (a v : UInt64) (_hNW : a.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 a v).readU64 a = v := readU64_writeU64_same' s a v

private theorem readU64_writeU64_disjoint (s : SvmState) (b a v : UInt64)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hDisj : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_writeU64_disjoint_span s a b v ha hb (by
    unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl
    rcases hDisj with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega))

private theorem mem_writeU32_outside_span (s : SvmState) (a x : UInt64) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64) (h : ¬ inSpan a 4 x) :
    (s.writeU32 a v).mem x = s.mem x := mem_writeU32_outside s a x v hNW h

private theorem readByteArray_size (s : SvmState) (base : Ptr) (len : Nat) :
    (readByteArray s base len).size = len := by
  simp [readByteArray, ByteArray.size]

private theorem byteArrayReadU32_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 4 ≤ len) (hNW : base.toNat + off + 4 ≤ 2 ^ 64) :
    byteArrayReadU32 (readByteArray s base len) off = s.readU32 (base + UInt64.ofNat off) := by
  have hAdd : ∀ c : Nat, c < 4 → base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := fun c hc =>
    UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega),
          u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega)]; omega)
  unfold byteArrayReadU32 SvmState.readU32
  rw [byteArrayRead_readByteArray s base len off (by omega),
      byteArrayRead_readByteArray s base len (off + 1) (by omega),
      byteArrayRead_readByteArray s base len (off + 2) (by omega),
      byteArrayRead_readByteArray s base len (off + 3) (by omega),
      hAdd 1 (by decide), hAdd 2 (by decide), hAdd 3 (by decide)]; rfl

private theorem byteArrayReadPubkey_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 32 ≤ len) (hNW : base.toNat + off + 32 ≤ 2 ^ 64) :
    byteArrayReadPubkey (readByteArray s base len) off = readPubkey s (base + UInt64.ofNat off) := by
  have hAdd : ∀ c : Nat, c ≤ 24 → base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := fun c hc =>
    UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega),
          u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega)]; omega)
  unfold byteArrayReadPubkey readPubkey
  rw [byteArrayReadU64_readByteArray s base len off (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 8) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 16) (by omega) (by omega),
      byteArrayReadU64_readByteArray s base len (off + 24) (by omega) (by omega),
      hAdd 8 (by decide), hAdd 16 (by decide), hAdd 24 (by decide)]; rfl

/-- Concrete 128 B post-`InitDex` `Dex` account (`vaultBalance = 0`, 4 buckets = 0,
    `nextMarketId = 1`, `nextPortfolioId = 1`). -/
def genesisDexAcct (df : DeploymentFacts) (vaultBump decimals allowFreeze : UInt8) : ChainAcct :=
  let s0 := (((((SvmState.empty.writeU32 0 MAGIC_DEX).writeU8 4 2).writeU8 5 vaultBump).writeU8 6 decimals).writeU8 7 allowFreeze)
  let s1 := writePubkey (writePubkey s0 8 df.quoteMintKey) 40 df.vaultPdaKey
  let s2 := (s1.writeU64 72 1).writeU64 80 1
  { key := df.dexKey, owner := df.percProgId, lamports := 2_039_280,
    data := readByteArray s2 0 128, executable := false }

/-- Concrete 165 B initialized empty SPL Token v1 vault account (`splAmount = 0`, `delOpt = 0`,
    `state = 1`, `isNative = 0`, `mint = df.quoteMintKey`, `owner = df.vaultPdaKey`). -/
def genesisVaultTokAcct (df : DeploymentFacts) : ChainAcct :=
  let s := (writePubkey (writePubkey SvmState.empty 0 df.quoteMintKey) 32 df.vaultPdaKey).writeU8 108 1
  { key := df.vaultPdaKey, owner := splTokenProgId, lamports := 2_039_280,
    data := readByteArray s 0 165, executable := false }

/-- Concrete genesis `Chain` containing ONLY `genesisDexAcct` at `df.dexKey` and
    `genesisVaultTokAcct` at `df.vaultPdaKey` — ZERO markets, ZERO portfolios, ZERO receipts. -/
def genesisChain (df : DeploymentFacts) (vaultBump decimals allowFreeze : UInt8) : Chain where
  slot := 0
  accts := fun k =>
    if k = df.dexKey then some (genesisDexAcct df vaultBump decimals allowFreeze)
    else if k = df.vaultPdaKey then some (genesisVaultTokAcct df)
    else none
  keysConsistent := fun k a h => by
    split at h
    · next hEq => cases h; exact hEq.symm
    · split at h
      · next hEq => cases h; exact hEq.symm
      · cases h

/-- **ITEM 4 — Constructive Genesis Non-Vacuity (`exists_chainGlobalInv_genesis`)**:
    For ANY `DeploymentFacts` with `df.vaultTokKey = df.vaultPdaKey` and `df.dexKey ≠ df.vaultPdaKey`,
    the concrete 2-account `genesisChain` satisfies `ChainGlobalInv df c0` with a live `Dex`
    (`vaultBalance = 0`, `4 buckets = 0`), initialized empty SPL vault (`splAmount = 0`), and
    ZERO markets, portfolios, or receipts. -/
theorem exists_chainGlobalInv_genesis (df : DeploymentFacts)
    (vaultBump decimals allowFreeze : UInt8)
    (hVt : df.vaultTokKey = df.vaultPdaKey) (hNe : df.dexKey ≠ df.vaultPdaKey) :
    let c0 := genesisChain df vaultBump decimals allowFreeze
    ChainGlobalInv df c0 ∧
    (∃ d0, c0.accts df.dexKey = some d0 ∧ isLiveDexAcct df.percProgId d0 ∧
      acctDexVaultBalance d0 = 0 ∧ acctDexFourBuckets d0 = 0) ∧
    (∃ v0, c0.accts df.vaultTokKey = some v0 ∧ v0.isInitSplTokenV1 ∧ v0.splAmount = 0) := by
  dsimp only
  let sD0 := (((((SvmState.empty.writeU32 0 MAGIC_DEX).writeU8 4 2).writeU8 5 vaultBump).writeU8 6 decimals).writeU8 7 allowFreeze)
  let sD1 := writePubkey (writePubkey sD0 8 df.quoteMintKey) 40 df.vaultPdaKey
  let sD2 := (sD1.writeU64 72 1).writeU64 80 1
  let sV  := (writePubkey (writePubkey SvmState.empty 0 df.quoteMintKey) 32 df.vaultPdaKey).writeU8 108 1
  let d0 := genesisDexAcct df vaultBump decimals allowFreeze
  let v0 := genesisVaultTokAcct df
  have hdGet : (genesisChain df vaultBump decimals allowFreeze).accts df.dexKey = some d0 := by
    simp [genesisChain, d0]
  have hvGet : (genesisChain df vaultBump decimals allowFreeze).accts df.vaultTokKey = some v0 := by
    rw [hVt]; simp [genesisChain, Ne.symm hNe, v0]
  have hDNo80 : ∀ x : UInt64, x.toNat < 72 ∨ 88 ≤ x.toNat → sD2.mem x = sD1.mem x := fun x hx => by
    dsimp only [sD2]
    rw [mem_writeU64_outside_span _ 80 x 1 (by decide) (by unfold inSpan; have : (80 : UInt64).toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU64_outside_span _ 72 x 1 (by decide) (by unfold inSpan; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)]
  have hDNo40 : ∀ x : UInt64, x.toNat < 40 ∨ 72 ≤ x.toNat → sD1.mem x = (writePubkey sD0 8 df.quoteMintKey).mem x := fun x hx =>
    mem_writePubkey_outside_span _ 40 x _ (by decide) (by unfold inSpan; have : (40 : UInt64).toNat = 40 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hDNo8 : ∀ x : UInt64, x.toNat < 8 ∨ 40 ≤ x.toNat → (writePubkey sD0 8 df.quoteMintKey).mem x = sD0.mem x := fun x hx =>
    mem_writePubkey_outside_span _ 8 x _ (by decide) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hDNo48 : ∀ x : UInt64, x.toNat < 4 ∨ 8 ≤ x.toNat → sD0.mem x = (SvmState.empty.writeU32 0 MAGIC_DEX).mem x := fun x hx => by
    dsimp only [sD0]
    rw [mem_writeU8_ne _ 7 x _ (by intro h; rw [h] at hx; have : (7 : UInt64).toNat = 7 := rfl; omega),
        mem_writeU8_ne _ 6 x _ (by intro h; rw [h] at hx; have : (6 : UInt64).toNat = 6 := rfl; omega),
        mem_writeU8_ne _ 5 x _ (by intro h; rw [h] at hx; have : (5 : UInt64).toNat = 5 := rfl; omega),
        mem_writeU8_ne _ 4 x _ (by intro h; rw [h] at hx; have : (4 : UInt64).toNat = 4 := rfl; omega)]
  have hdLive : isLiveDexAcct df.percProgId d0 := by
    refine ⟨rfl, readByteArray_size _ _ _, ?_⟩
    unfold acctMagic d0 genesisDexAcct
    rw [byteArrayReadU32_readByteArray sD2 0 128 0 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 0 = 0 from rfl]
    rw [readU32_eq_of_mem_agree (s2 := SvmState.empty.writeU32 0 MAGIC_DEX) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (0 : UInt64).toNat = 0 := rfl
          rw [hDNo80 x (by omega), hDNo40 x (by omega), hDNo8 x (by omega), hDNo48 x (by omega)],
        readU32_writeU32_same _ 0 MAGIC_DEX]
  have hdMint : acctDexQuoteMint d0 = df.quoteMintKey := by
    change byteArrayReadPubkey (readByteArray sD2 0 128) 8 = df.quoteMintKey
    rw [byteArrayReadPubkey_readByteArray sD2 0 128 8 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 8 = 8 from rfl]
    rw [readPubkey_eq_of_mem_agree (s2 := writePubkey sD0 8 df.quoteMintKey) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (8 : UInt64).toNat = 8 := rfl
          rw [hDNo80 x (by omega), hDNo40 x (by omega)],
        readPubkey_writePubkey_same _ 8 df.quoteMintKey (by decide)]
  have hdVp : acctDexVaultPda d0 = df.vaultPdaKey := by
    change byteArrayReadPubkey (readByteArray sD2 0 128) 40 = df.vaultPdaKey
    rw [byteArrayReadPubkey_readByteArray sD2 0 128 40 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 40 = 40 from rfl]
    rw [readPubkey_eq_of_mem_agree (s2 := sD1) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (40 : UInt64).toNat = 40 := rfl; exact hDNo80 x (by omega),
        readPubkey_writePubkey_same _ 40 df.vaultPdaKey (by decide)]
  have hdZeroU64 : ∀ off, 88 ≤ off → off + 8 ≤ 128 → byteArrayReadU64 d0.data off = 0 := fun off hLo hHi => by
    unfold d0 genesisDexAcct
    have hOff : ((0 : UInt64) + UInt64.ofNat off).toNat = off := by rw [UInt64.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [byteArrayReadU64_readByteArray sD2 0 128 off (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)]
    rw [readU64_eq_of_mem_agree (s2 := SvmState.empty) (by omega) fun x hx => by
          unfold inSpanNat at hx
          rw [hDNo80 x (by omega), hDNo40 x (by omega), hDNo8 x (by omega), hDNo48 x (by omega),
              mem_writeU32_outside _ 0 x _ (by decide) (by unfold inSpan; have : (0 : UInt64).toNat = 0 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)]]
    simp [SvmState.readU64, SvmState.readU32, SvmState.empty]
  have hdVB : acctDexVaultBalance d0 = 0 := hdZeroU64 88 (by decide) (by decide)
  have hd4 : acctDexFourBuckets d0 = 0 := by
    change (byteArrayReadU64 d0.data 96).toNat + (byteArrayReadU64 d0.data 104).toNat +
      (byteArrayReadU64 d0.data 112).toNat + (byteArrayReadU64 d0.data 120).toNat = 0
    rw [hdZeroU64 96 (by decide) (by decide), hdZeroU64 104 (by decide) (by decide),
        hdZeroU64 112 (by decide) (by decide), hdZeroU64 120 (by decide) (by decide)]; rfl
  have hvInit : v0.isInitSplTokenV1 := by
    refine ⟨rfl, readByteArray_size _ _ _, ?_⟩
    unfold ChainAcct.splState v0 genesisVaultTokAcct
    rw [byteArrayRead_readByteArray sV 0 165 108 (by decide), show (0 : UInt64) + UInt64.ofNat 108 = 108 from rfl]
    exact mem_writeU8_same _ 108 1
  have hvMint : v0.splMint = df.quoteMintKey := by
    unfold ChainAcct.splMint v0 genesisVaultTokAcct
    rw [byteArrayReadPubkey_readByteArray sV 0 165 0 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 0 = 0 from rfl]
    rw [readPubkey_eq_of_mem_agree (s2 := writePubkey SvmState.empty 0 df.quoteMintKey) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (0 : UInt64).toNat = 0 := rfl
          dsimp only [sV]
          rw [mem_writeU8_ne _ 108 x _ (by intro h; rw [h] at hx; have : (108 : UInt64).toNat = 108 := rfl; omega),
              mem_writePubkey_outside_span _ 32 x _ (by decide) (by unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega)],
        readPubkey_writePubkey_same _ 0 df.quoteMintKey (by decide)]
  have hvOwn : v0.splOwner = df.vaultPdaKey := by
    unfold ChainAcct.splOwner v0 genesisVaultTokAcct
    rw [byteArrayReadPubkey_readByteArray sV 0 165 32 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 32 = 32 from rfl]
    rw [readPubkey_eq_of_mem_agree (s2 := writePubkey (writePubkey SvmState.empty 0 df.quoteMintKey) 32 df.vaultPdaKey) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl
          exact mem_writeU8_ne _ 108 x _ (by intro h; rw [h] at hx; have : (108 : UInt64).toNat = 108 := rfl; omega),
        readPubkey_writePubkey_same _ 32 df.vaultPdaKey (by decide)]
  have hVOut64 : ∀ x : UInt64, 64 ≤ x.toNat → x.toNat < 108 → sV.mem x = SvmState.empty.mem x := fun x h1 h2 => by
    dsimp only [sV]
    rw [mem_writeU8_ne _ 108 x _ (by intro h; rw [h] at h2; have : (108 : UInt64).toNat = 108 := rfl; omega),
        mem_writePubkey_outside_span _ 32 x _ (by decide) (by unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega),
        mem_writePubkey_outside_span _ 0 x _ (by decide) (by unfold inSpan; have : (0 : UInt64).toNat = 0 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega)]
  have hvAmt : v0.splAmount = 0 := by
    unfold ChainAcct.splAmount v0 genesisVaultTokAcct
    rw [byteArrayReadU64_readByteArray sV 0 165 64 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 64 = 64 from rfl,
        readU64_eq_of_mem_agree (s2 := SvmState.empty) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (64 : UInt64).toNat = 64 := rfl; exact hVOut64 x (by omega) (by omega)]
    unfold SvmState.readU64 SvmState.readU32 SvmState.empty; decide
  have hvDel : v0.splDelegateOpt = 0 := by
    unfold ChainAcct.splDelegateOpt v0 genesisVaultTokAcct
    rw [byteArrayReadU32_readByteArray sV 0 165 72 (by decide) (by decide), show (0 : UInt64) + UInt64.ofNat 72 = 72 from rfl,
        readU32_eq_of_mem_agree (s2 := SvmState.empty) (by decide) fun x hx => by
          unfold inSpanNat at hx; have : (72 : UInt64).toNat = 72 := rfl; exact hVOut64 x (by omega) (by omega)]
    unfold SvmState.readU32 SvmState.empty; decide
  have hNoMkt : ∀ k a, (genesisChain df vaultBump decimals allowFreeze).accts k = some a →
      ¬ isLiveMktAcct df.percProgId a := by
    intro k a hk
    unfold genesisChain at hk; dsimp only at hk
    split at hk
    · cases hk
      have hSz : d0.data.size = 128 := readByteArray_size _ _ _
      exact fun h => by have := h.2.1; rw [hSz] at this; exact absurd this (by decide)
    · split at hk
      · cases hk
        have hSz : v0.data.size = 165 := readByteArray_size _ _ _
        exact fun h => by have := h.2.1; rw [hSz] at this; exact absurd this (by decide)
      · cases hk
  refine ⟨⟨⟨hVt, d0, v0, hdGet, hdLive, hdMint, hdVp, by rw [hd4, hdVB]; rfl,
            hvGet, hvInit, hvMint, hvOwn, hvDel, by rw [hdVB, hvAmt]; exact Nat.le_refl _⟩,
          fun m a hGet =>
            let hNm := hNoMkt m a hGet
            ⟨fun hL => absurd hL hNm, fun hL => absurd hL hNm,
             fun hL => absurd hL hNm, fun hL => absurd hL hNm⟩⟩,
          ⟨d0, hdGet, hdLive, hdVB, hd4⟩, ⟨v0, hvGet, hvInit, hvAmt⟩⟩

/-! #### Compiled `Program.dispatch` Op 0 (`InitDex`) Establishes `ChainGlobalInv` (Item 4) -/

private theorem checkFreshAccount_ok_iff (acc : AccountView) (progId exactLen : UInt64) (s s' : SvmState) :
    Program.checkFreshAccount acc progId exactLen s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧ s' = s := by
  unfold Program.checkFreshAccount
  constructor
  · intro h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s1, hW, h⟩
    rcases (prog_requireWritable_ok_iff acc s s1).mp hW with ⟨hw, hs1⟩; rw [hs1] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s2, hK, h⟩
    rcases (prog_requireKeyEq_ok_iff _ _ _ s s2).mp hK with ⟨ho, hs2⟩; rw [hs2] at h
    rcases KernelSpecs.bind_pureM_ok (PureM.dataLen _) h with ⟨len, hDL, h⟩
    rcases KernelSpecs.bind_require_ok h with ⟨hl, h⟩
    have h := KernelSpecs.bind_loadU32_ok h
    rcases (require_ok_iff _ _ () s s').mp h with ⟨hm, hs'⟩
    unfold AccountView.dataLen at hDL; rw [rawLoadU64_ok_iff] at hDL
    have hDL' : s.readU64 (acc + ABI.accDataLenOffset) = exactLen := hDL.1.symm.trans (beq_iff_eq.mp hl)
    exact ⟨hw, ho, hDL', beq_iff_eq.mp hm, hs'⟩
  · rintro ⟨hw, ho, hl, hm, hs'⟩; rw [hs']
    rw [bind_ok_iff]; refine ⟨(), s, (prog_requireWritable_ok_iff acc s s).mpr ⟨hw, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), s, (prog_requireKeyEq_ok_iff _ _ _ s s).mpr ⟨ho, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨exactLen, s, by unfold AccountView.dataLen; exact (rawLoadU64_ok_iff _ _ s s).mpr ⟨hl.symm, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), s, (require_ok_iff _ _ () s s).mpr ⟨beq_iff_eq.mpr rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨0, s, (loadU32_ok_iff _ _ _ s s).mpr ⟨hm.symm, rfl⟩, ?_⟩
    exact (require_ok_iff _ _ () s s).mpr ⟨beq_iff_eq.mpr rfl, rfl⟩

private theorem checkSysProg_ok_iff (sysProg : AccountView) (s s' : SvmState) :
    Program.checkSysProg sysProg s = .ok () s' ↔
      accKey s sysProg = systemProgId ∧ s' = s := by
  unfold Program.checkSysProg; rw [bind_ok_iff]; constructor
  · rintro ⟨r, s1, hZ, hReq⟩
    rcases (prog_pubkeyIsZero_ok_iff (AccountView.keyPtr sysProg) r s s1).mp hZ with ⟨rfl, hs1⟩
    rw [hs1] at hReq
    rcases (require_ok_iff _ _ () s s').mp hReq with ⟨hEq, hs'⟩
    exact ⟨of_decide_eq_true hEq, hs'⟩
  · rintro ⟨hEq, hs'⟩; rw [hs']
    exact ⟨true, s, (prog_pubkeyIsZero_ok_iff _ true s s).mpr ⟨(decide_eq_true hEq).symm, rfl⟩,
      (require_ok_iff true _ () s s).mpr ⟨rfl, rfl⟩⟩

private theorem writeU64_zero_byte_lt8 (s : SvmState) (p : Ptr) (j : Nat)
    (_hNW : p.toNat + 8 ≤ 2 ^ 64) (hj : j < 8) :
    (s.writeU64 p 0).mem (p + UInt64.ofNat j) = 0 := by
  have h3 : p + 2 + 1 = p + 3 := by rw [u64_add_assoc]; rfl
  have h5 : p + 4 + 1 = p + 5 := by rw [u64_add_assoc]; rfl
  have h6 : p + 4 + 2 = p + 6 := by rw [u64_add_assoc]; rfl
  have h7 : p + 4 + 2 + 1 = p + 7 := by rw [u64_add_assoc, u64_add_assoc]; rfl
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  match j, hj with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp [h3]
  | 4, _ => simp
  | 5, _ => simp [h5]
  | 6, _ => simp [h6]
  | 7, _ => simp [h7]

private theorem zeroWordsLoop_zero_bytes (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNW : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (s s' : SvmState) (hok : Program.zeroWordsLoop base off nWords s = .ok () s') :
    ∀ x : UInt64, inSpanNat (base + off) (nWords.toNat * 8) x → s'.mem x = 0 := by
  suffices ∀ (k : Nat) (o nw : UInt64), nw.toNat = k →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 → o.toNat + nw.toNat * 8 < 2 ^ 64 →
      ∀ st st', Program.zeroWordsLoop base o nw st = .ok () st' →
      ∀ x : UInt64, inSpanNat (base + o) (nw.toNat * 8) x → st'.mem x = 0 from
    this nWords.toNat off nWords rfl hNW hOffNW s s' hok
  intro k; induction k with
  | zero => intro o nw hnw _ _ _ _ _ x hx; rw [hnw] at hx; unfold inSpanNat at hx; omega
  | succ k' ih =>
    intro o nw hnw hNW' hOffNW' st st' hok' x hx
    have hne : (nw == 0) = false := beq_false_of_ne (fun h => by rw [h] at hnw; cases hnw)
    unfold Program.zeroWordsLoop at hok'; simp only [hne] at hok'
    rcases (bind_ok_iff _ _ _ _ _).mp hok' with ⟨⟨⟩, s1, hst, hrec⟩
    rw [storeU64_ok_iff] at hst; subst s1
    have hnw1 : (nw - 1).toNat = k' := by
      rw [u64_sub_toNat_noWrap (by change 1 ≤ nw.toNat; omega)]; change nw.toNat - 1 = k'; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := ptr_add 8 8 (by omega)
    by_cases hFirst : x.toNat < (base + o).toNat + 8
    · have hOut : st'.mem x = (st.writeU64 (base + o) 0).mem x := by
        cases k' with
        | zero =>
          have h0' : (nw - 1 == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hnw1)
          unfold Program.zeroWordsLoop at hrec; simp only [h0', ↓reduceDIte, pure_ok_iff] at hrec; rw [hrec.2]
        | succ _ =>
          have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
            rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm, ptr_add 8 8 (by omega)]
          exact KernelSpecs.zeroWordsLoop_writesWithin base (o + 8) (nw - 1) (by omega) (by omega)
            (st.writeU64 (base + o) 0) () st' hrec x (by unfold inSpanNat; omega)
      rw [hOut]
      have hOff : x = (base + o) + UInt64.ofNat (x.toNat - (base + o).toNat) :=
        UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by unfold inSpanNat at hx; omega)]
          unfold inSpanNat at hx; omega)
      rw [hOff]; exact writeU64_zero_byte_lt8 st (base + o) _ (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega)
    · have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
        unfold inSpanNat at hx
        rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm,
            ptr_add 8 8 (by have := x.toNat_lt; omega)]
      exact ih (o + 8) (nw - 1) hnw1 (by omega) (by omega) _ _ hrec x ⟨by omega, by unfold inSpanNat at hx; omega⟩

private theorem pubkeyCopy_ok_spec (dst src : Ptr) (s s' : SvmState)
    (hDst : dst.toNat + 32 ≤ 2 ^ 64) (hSrc : src.toNat + 32 ≤ 2 ^ 64)
    (hDisj : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hok : pubkeyCopy dst src s = .ok () s') :
    readPubkey s' dst = readPubkey s src ∧
    ∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x := by
  unfold pubkeyCopy at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨w0, s0, hl0, hok⟩; rw [rawLoadU64_ok_iff] at hl0; rcases hl0 with ⟨rfl, hs0eq⟩; rw [hs0eq] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨⟨⟩, t0, hs0, hok⟩; rw [rawStoreU64_ok_iff] at hs0; rw [hs0] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨w1, s1, hl1, hok⟩; rw [rawLoadU64_ok_iff] at hl1; rcases hl1 with ⟨rfl, hs1eq⟩; rw [hs1eq] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨⟨⟩, t1, hs1, hok⟩; rw [rawStoreU64_ok_iff] at hs1; rw [hs1] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨w2, s2, hl2, hok⟩; rw [rawLoadU64_ok_iff] at hl2; rcases hl2 with ⟨rfl, hs2eq⟩; rw [hs2eq] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨⟨⟩, t2, hs2, hok⟩; rw [rawStoreU64_ok_iff] at hs2; rw [hs2] at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨w3, s3, hl3, hs3⟩; rw [rawLoadU64_ok_iff] at hl3; rcases hl3 with ⟨rfl, hs3eq⟩; rw [hs3eq] at hs3
  rw [rawStoreU64_ok_iff] at hs3; rw [hs3]
  have hd8 : (dst + 8).toNat = dst.toNat + 8 := ptr_add 8 8 (by omega)
  have hd16 : (dst + 16).toNat = dst.toNat + 16 := ptr_add 16 16 (by omega)
  have hd24 : (dst + 24).toNat = dst.toNat + 24 := ptr_add 24 24 (by omega)
  have hs8 : (src + 8).toNat = src.toNat + 8 := ptr_add 8 8 (by omega)
  have hs16 : (src + 16).toNat = src.toNat + 16 := ptr_add 16 16 (by omega)
  have hs24 : (src + 24).toNat = src.toNat + 24 := ptr_add 24 24 (by omega)
  have hW1 : (s.writeU64 dst (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) :=
    readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  rw [hW1]
  have hW2 : ((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).readU64 (src + 16) = s.readU64 (src + 16) := by
    rw [readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))]
  rw [hW2]
  have hW3 : (((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64 (dst + 16) (s.readU64 (src + 16))).readU64 (src + 24) = s.readU64 (src + 24) := by
    rw [readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (by rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))]
  rw [hW3]
  refine ⟨?_, fun x hx => by
    unfold inSpanNat at hx
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)]⟩
  unfold readPubkey
  have hR0 : ((((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
      (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))).readU64 dst = s.readU64 src := by
    rw [readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_self _ _ _ (by omega)]
  have hR1 : ((((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
      (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))).readU64 (dst + 8) = s.readU64 (src + 8) := by
    rw [readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_self _ _ _ (by omega)]
  have hR2 : ((((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
      (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))).readU64 (dst + 16) = s.readU64 (src + 16) := by
    rw [readU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU64_self _ _ _ (by omega)]
  have hR3 : ((((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
      (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24))).readU64 (dst + 24) = s.readU64 (src + 24) :=
    readU64_writeU64_self _ _ _ (by omega)
  simp only [hR0, hR1, hR2, hR3]

/-- Factored spec for the 10-step `Dex` initialization tail of `handleInitDex` (`zeroWordsLoop`
    + magic/version/bump/decimals/allowFreeze + 2 `pubkeyCopy`s + `nextMarketId`/`nextPortfolioId`). -/
private theorem initDex_writeHeader_spec (dData kMint kVault : Ptr)
    (vBump dec allowFrz : UInt8) (s0 sPost : SvmState)
    (hDNW : dData.toNat + 128 < 2 ^ 64)
    (hMNW : kMint.toNat + 32 ≤ 2 ^ 64) (hVNW : kVault.toNat + 32 ≤ 2 ^ 64)
    (hDM : dData.toNat + 128 ≤ kMint.toNat ∨ kMint.toNat + 32 ≤ dData.toNat)
    (hDV : dData.toNat + 128 ≤ kVault.toNat ∨ kVault.toNat + 32 ≤ dData.toNat)
    (hok : (do
      Program.zeroWordsLoop dData 0 (DexOff.size >>> 3)
      storeU32 dData DexOff.magic MAGIC_DEX
      storeU8  dData DexOff.version 2
      storeU8  dData DexOff.vaultBump vBump
      storeU8  dData DexOff.decimals dec
      storeU8  dData DexOff.allowFreeze allowFrz
      pubkeyCopy (dData + DexOff.quoteMint) kMint
      pubkeyCopy (dData + DexOff.vaultPda)  kVault
      storeU64 dData DexOff.nextMarketId 1
      storeU64 dData DexOff.nextPortfolioId 1) s0 = .ok () sPost) :
    (∀ x : UInt64, ¬ inSpanNat dData 128 x → sPost.mem x = s0.mem x) ∧
    sPost.readU32 dData = MAGIC_DEX ∧
    readPubkey sPost (dData + 8) = readPubkey s0 kMint ∧
    readPubkey sPost (dData + 40) = readPubkey s0 kVault ∧
    sPost.readU64 (dData + 72) = 1 ∧
    sPost.readU64 (dData + 80) = 1 ∧
    (∀ off : Nat, 88 ≤ off → off + 8 ≤ 128 → sPost.readU64 (dData + UInt64.ofNat off) = 0) := by
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, z0, hz0, hok⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u1, hu1, hok⟩; rw [storeU32_ok_iff] at hu1; subst u1
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u2, hu2, hok⟩; rw [storeU8_ok_iff] at hu2; subst u2
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u3, hu3, hok⟩; rw [storeU8_ok_iff] at hu3; subst u3
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u4, hu4, hok⟩; rw [storeU8_ok_iff] at hu4; subst u4
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u5, hu5, hok⟩; rw [storeU8_ok_iff] at hu5; subst u5
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u6, hu6, hok⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u7, hu7, hok⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, u8, hu8, hu9⟩; rw [storeU64_ok_iff] at hu8 hu9; subst u8 sPost
  have hZW128 : (DexOff.size >>> 3).toNat * 8 = 128 := by decide
  have hZW := KernelSpecs.zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3)
    (by rw [u64_add_0, hZW128]; omega) (by decide) s0 () z0 hz0
  have hZBytes := zeroWordsLoop_zero_bytes dData 0 (DexOff.size >>> 3)
    (by rw [u64_add_0, hZW128]; omega) (by decide) s0 z0 hz0
  have hPC6 := pubkeyCopy_ok_spec (dData + DexOff.quoteMint) kMint _ u6
    (by rw [ptr_add DexOff.quoteMint 8 (by omega)]; omega) hMNW
    (by rw [ptr_add DexOff.quoteMint 8 (by omega)]; rcases hDM with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) hu6
  have hPC7 := pubkeyCopy_ok_spec (dData + DexOff.vaultPda) kVault u6 u7
    (by rw [ptr_add DexOff.vaultPda 40 (by omega)]; omega) hVNW
    (by rw [ptr_add DexOff.vaultPda 40 (by omega)]; rcases hDV with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) hu7
  have hNo80 : ∀ x : UInt64, x.toNat < dData.toNat + 72 ∨ dData.toNat + 88 ≤ x.toNat →
      ((u7.writeU64 (dData + DexOff.nextMarketId) 1).writeU64 (dData + DexOff.nextPortfolioId) 1).mem x = u7.mem x := fun x hx => by
    rw [mem_writeU64_outside_span _ _ _ _ (by rw [ptr_add DexOff.nextPortfolioId 80 (by omega)]; omega)
          (by unfold inSpan; rw [ptr_add DexOff.nextPortfolioId 80 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU64_outside_span _ _ _ _ (by rw [ptr_add DexOff.nextMarketId 72 (by omega)]; omega)
          (by unfold inSpan; rw [ptr_add DexOff.nextMarketId 72 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)]
  have hNo48 : ∀ x : UInt64, x.toNat < dData.toNat + 4 ∨ dData.toNat + 8 ≤ x.toNat →
      ((((z0.writeU32 (dData + DexOff.magic) MAGIC_DEX).writeU8 (dData + DexOff.version) 2).writeU8
          (dData + DexOff.vaultBump) vBump).writeU8 (dData + DexOff.decimals) dec |>.writeU8
          (dData + DexOff.allowFreeze) allowFrz).mem x = (z0.writeU32 (dData + DexOff.magic) MAGIC_DEX).mem x := fun x hx => by
    rw [mem_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [ptr_add DexOff.allowFreeze 7 (by omega)] at this; omega),
        mem_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [ptr_add DexOff.decimals 6 (by omega)] at this; omega),
        mem_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [ptr_add DexOff.vaultBump 5 (by omega)] at this; omega),
        mem_writeU8_ne _ _ _ _ (by intro h; have := congrArg UInt64.toNat h; rw [ptr_add DexOff.version 4 (by omega)] at this; omega)]
  have hPre5Out : ∀ x : UInt64, x.toNat < dData.toNat ∨ dData.toNat + 8 ≤ x.toNat →
      ((((z0.writeU32 (dData + DexOff.magic) MAGIC_DEX).writeU8 (dData + DexOff.version) 2).writeU8
          (dData + DexOff.vaultBump) vBump).writeU8 (dData + DexOff.decimals) dec |>.writeU8
          (dData + DexOff.allowFreeze) allowFrz).mem x = z0.mem x := fun x hx => by
    rw [hNo48 x (by omega),
        mem_writeU32_outside_span _ _ _ _ (by rw [ptr_add DexOff.magic 0 (by omega)]; omega)
          (by unfold inSpan; rw [ptr_add DexOff.magic 0 (by omega)]; have : (4 : UInt64).toNat = 4 := rfl; omega)]
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, fun off hLo hHi => ?_⟩
  · have hxO : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hx; omega
    rw [hNo80 x (by omega), hPC7.2 x (by unfold inSpanNat; rw [ptr_add DexOff.vaultPda 40 (by omega)]; omega),
        hPC6.2 x (by unfold inSpanNat; rw [ptr_add DexOff.quoteMint 8 (by omega)]; omega),
        hPre5Out x (by omega),
        hZW x (by rw [u64_add_0, hZW128]; exact hx)]
  · rw [readU32_eq_of_mem_agree (s2 := z0.writeU32 (dData + DexOff.magic) MAGIC_DEX) (by omega) fun x hx => by
          unfold inSpanNat at hx
          rw [hNo80 x (by omega), hPC7.2 x (by unfold inSpanNat; rw [ptr_add DexOff.vaultPda 40 (by omega)]; omega),
              hPC6.2 x (by unfold inSpanNat; rw [ptr_add DexOff.quoteMint 8 (by omega)]; omega), hNo48 x (by omega)],
        show dData + DexOff.magic = dData from u64_add_0 dData, readU32_writeU32_same]
  · rw [readPubkey_eq_of_mem_agree (s2 := u6) (by rw [ptr_add 8 8 (by omega)]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [ptr_add 8 8 (by omega)] at hx
          rw [hNo80 x (by omega), hPC7.2 x (by unfold inSpanNat; rw [ptr_add DexOff.vaultPda 40 (by omega)]; omega)]]
    change readPubkey u6 (dData + DexOff.quoteMint) = readPubkey s0 kMint
    rw [hPC6.1]
    exact readPubkey_eq_of_mem_agree hMNW fun x hx => by
      unfold inSpanNat at hx
      rw [hPre5Out x (by rcases hDM with h | h <;> omega),
          hZW x (by rw [u64_add_0, hZW128]; unfold inSpanNat; rcases hDM with h | h <;> omega)]
  · rw [readPubkey_eq_of_mem_agree (s2 := u7) (by rw [ptr_add 40 40 (by omega)]; omega) fun x hx => by
          unfold inSpanNat at hx; rw [ptr_add 40 40 (by omega)] at hx; exact hNo80 x (by omega)]
    change readPubkey u7 (dData + DexOff.vaultPda) = readPubkey s0 kVault
    rw [hPC7.1]
    exact readPubkey_eq_of_mem_agree hVNW fun x hx => by
      unfold inSpanNat at hx
      rw [hPC6.2 x (by unfold inSpanNat; rw [ptr_add DexOff.quoteMint 8 (by omega)]; rcases hDV with h | h <;> omega),
          hPre5Out x (by rcases hDV with h | h <;> omega),
          hZW x (by rw [u64_add_0, hZW128]; unfold inSpanNat; rcases hDV with h | h <;> omega)]
  · rw [readU64_writeU64_disjoint _ _ _ _ (by rw [ptr_add 72 72 (by omega)]; omega)
          (by rw [ptr_add DexOff.nextPortfolioId 80 (by omega)]; omega)
          (Or.inl (by rw [ptr_add 72 72 (by omega), ptr_add DexOff.nextPortfolioId 80 (by omega)]; omega))]
    exact readU64_writeU64_same' _ _ _
  · exact readU64_writeU64_same' _ _ _
  · have hOffAdd : (dData + UInt64.ofNat off).toNat = dData.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
    have hEq0 : ((u7.writeU64 (dData + DexOff.nextMarketId) 1).writeU64 (dData + DexOff.nextPortfolioId) 1).readU64
        (dData + UInt64.ofNat off) = SvmState.empty.readU64 (dData + UInt64.ofNat off) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hNo80 x (by omega), hPC7.2 x (by unfold inSpanNat; rw [ptr_add DexOff.vaultPda 40 (by omega)]; omega),
            hPC6.2 x (by unfold inSpanNat; rw [ptr_add DexOff.quoteMint 8 (by omega)]; omega),
            hPre5Out x (by omega)]
        exact hZBytes x (by rw [u64_add_0, hZW128]; unfold inSpanNat; omega)
    rw [hEq0]; simp [SvmState.readU64, SvmState.readU32, SvmState.empty]

private theorem serializeTx_ix_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix) (off : Nat)
    (hFit : off + 8 ≤ ix.size) :
    (serializeTx c metas signers ix progId).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) =
    byteArrayReadU64 ix off := by
  have hB8 : ∀ k : Nat, k < 8 →
      (serializeTx c metas signers ix progId).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
      byteArrayRead ix (off + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc, UInt64.ofNat_add]
    rw [hEq]
    exact serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off + k) (by omega)
  have hB4 : ∀ k : Nat, k < 4 →
      (serializeTx c metas signers ix progId).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + 4 + UInt64.ofNat k) =
      byteArrayRead ix (off + 4 + k) := fun k hk => by
    have hEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off + 4 + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat (off + 4 + k) := by
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_assoc, u64_add_assoc,
          ← UInt64.ofNat_add, ← UInt64.ofNat_add, Nat.add_assoc]
    rw [hEq]
    exact serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := off + 4 + k) (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have h0 := hB8 0 (by decide); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  have h1 := hB8 1 (by decide); change _ = _ at h1
  have h2 := hB8 2 (by decide); change _ = _ at h2
  have h3 := hB8 3 (by decide); change _ = _ at h3
  have h4 := hB4 0 (by decide); rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h4
  have h5 := hB4 1 (by decide); change _ = _ at h5
  have h6 := hB4 2 (by decide); change _ = _ at h6
  have h7 := hB4 3 (by decide); change _ = _ at h7
  have hN1 : UInt64.ofNat 1 = 1 := rfl
  have hN2 : UInt64.ofNat 2 = 2 := rfl
  have hN3 : UInt64.ofNat 3 = 3 := rfl
  rw [hN1] at h1 h5; rw [hN2] at h2 h6; rw [hN3] at h3 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl

/-- **ITEM 4 — Compiled `Program.dispatch` Op 0 (`InitDex`) Establishes `ChainGlobalInv`
    (`initDex_establishes_chainGlobalInv`)**:
    Executing the actual compiled `Percolator.Program.dispatch` with Op 0 (`IxOp.initDex`) from
    ANY clean pre-genesis chain `cPre` (zero live markets, rent-prefunded `vaultPda`) with
    `metas` pointing to
    `[df.dexKey, admin, df.quoteMintKey, df.vaultPdaKey, splTokenProgId, systemProgId]`
    produces `cPost := executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler`
    satisfying:
    1. `ChainGlobalInv df cPost` (full 4-bucket solvency and all 3 market invariants),
    2. Live `Dex` at `df.dexKey` (`vaultBalance = 0`, `4 buckets = 0`, `nextMarketId = 1`, `nextPortfolioId = 1`),
    3. Initialized 165 B SPL Token v1 vault at `df.vaultTokKey` (`splAmount = 0`, `splDelegateOpt = 0`). -/
theorem initDex_establishes_chainGlobalInv
    (df : DeploymentFacts) (cPre : Chain)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVt : df.vaultTokKey = df.vaultPdaKey)
    (hCleanPre : ∀ k a, cPre.accts k = some a → ¬ isLiveMktAcct df.percProgId a)
    (hB : AgaveTxBounds cPre metas signers ix)
    (hOp0 : 12 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.initDex)
    (hPreFunded : byteArrayReadU64 ix 4 ≤ (cPre.acctOrEmpty df.vaultPdaKey).lamports)
    (hMetasLen : 6 ≤ metas.length)
    (hKey0 : (metas[0]'(by omega)).key = df.dexKey)
    (hKey2 : (metas[2]'(by omega)).key = df.quoteMintKey)
    (hKey3 : (metas[3]'(by omega)).key = df.vaultPdaKey)
    (hRun : Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix df.percProgId) = .ok () sPost) :
    let cPost := executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler
    ChainGlobalInv df cPost ∧
    (∃ dPost, cPost.accts df.dexKey = some dPost ∧ isLiveDexAcct df.percProgId dPost ∧
      acctDexQuoteMint dPost = df.quoteMintKey ∧ acctDexVaultPda dPost = df.vaultPdaKey ∧
      acctDexVaultBalance dPost = 0 ∧ acctDexFourBuckets dPost = 0 ∧
      acctDexNextMarketId dPost = 1 ∧ acctDexNextPortfolioId dPost = 1) ∧
    (∃ vPost, cPost.accts df.vaultTokKey = some vPost ∧ vPost.isInitSplTokenV1 ∧
      vPost.splMint = df.quoteMintKey ∧ vPost.splOwner = df.vaultPdaKey ∧
      vPost.splAmount = 0 ∧ vPost.splDelegateOpt = 0) := by
  dsimp only
  let sPre := serializeTx cPre metas signers ix df.percProgId
  let specs := txAccSpecs cPre metas signers
  have hExecEq : executeChainTxnWithCpi cPre df.percProgId Program.dispatch metas signers ix defaultCpiHandler =
      commitTx cPre metas signers sPost := by
    unfold executeChainTxnWithCpi; dsimp only; rw [serializeTxWithCpi_default, hRun]
  rw [hExecEq]
  -- Unwrap `Program.dispatch` → `Program.handleInitDex`
  have hv := serializeTx_valid_input_of_bounds cPre metas signers ix df.percProgId hB
  have hCall : Program.handleInitDex ACC_MEM_LO sPre = .ok () sPost := by
    unfold Program.dispatch at hRun
    rw [bind_ok_iff] at hRun; rcases hRun with ⟨⟨n, acc0, ixSl, pid⟩, s1, hP, hRest⟩
    rw [hv.parseIxOnly_valid] at hP; cases hP
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨⟨⟩, s1', hReq, hRest⟩
    rcases (require_ok_iff _ _ () _ _).mp hReq with ⟨_, rfl⟩
    rw [bind_ok_iff] at hRest; rcases hRest with ⟨op, s2, hLd, hBr⟩
    rw [loadU8_ok_iff] at hLd; rcases hLd with ⟨rfl, rfl⟩
    have hByte : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = IxOp.initDex := by
      rw [u64_add_0]; unfold SvmState.readU8
      simpa [u64_add_0, hOp0.2] using serializeTx_ix_byte cPre metas signers ix df.percProgId hB.2.2 (i := 0) (by omega)
    rw [hByte] at hBr; simpa using hBr
  -- Unwrap `Program.handleInitDex`
  unfold Program.handleInitDex at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, admin, mint, vaultPda, tokProg, sysProg, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parseStrict6_ok hP with ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩
  have h0 : 0 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  rcases KernelSpecs.bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases KernelSpecs.bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtV0, hCall⟩
  rcases KernelSpecs.bind_pureM_ok (PureM.isSigner _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sChk, hChkD, hCall⟩
  rcases (checkFreshAccount_ok_iff _ _ _ _ _).mp hChkD with ⟨hWrt0Raw, hOwn0Raw, hLen0Raw, _, rfl⟩
  rcases KernelSpecs.bind_pureM_ok (pureM_prog_checkTokenProg _) hCall with ⟨_, hChkTok, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sSys, hChkSys, hCall⟩
  rcases (checkSysProg_ok_iff _ _ _).mp hChkSys with ⟨hSysKey, rfl⟩
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId :=
    ((prog_checkTokenProg_ok_iff _ _ _).mp hChkTok).1
  have hWrt0 : metaIsWritable metas (metas[0]'h0).key = true :=
    metaIsWritable_of_slot_writable cPre metas signers ix df.percProgId hB h0 hnd0 hWrt0Raw
  have hWrt3 : metaIsWritable metas (metas[3]'h3).key = true :=
    metaIsWritable_of_slot_writable cPre metas signers ix df.percProgId hB h3 hnd3
      ((prog_requireWritable_ok_iff _ _ _).mp hWrtV0).1
  have hCall := KernelSpecs.bind_loadU8_ok hCall
  have hCall := KernelSpecs.bind_loadU8_ok hCall
  have hCall := KernelSpecs.bind_loadU8_ok hCall
  have hCall := KernelSpecs.bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  rcases KernelSpecs.bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases KernelSpecs.bind_pureM_ok (PureM.dataLen _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  have hCall := KernelSpecs.bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  have hCall := KernelSpecs.bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := KernelSpecs.bind_require_ok hCall
  rcases KernelSpecs.do_if_jp_ok hCall with ⟨sFrz, hFrz, hCall⟩
  have hsFrz : sFrz = sPre := by
    split at hFrz
    · exact ((require_ok_iff _ _ _ _ _).mp hFrz).2
    · exact ((pure_ok_iff () () sPre sFrz).mp hFrz).2
  subst sFrz
  rcases KernelSpecs.bind_pureM_ok (PureM.lamports _) hCall with ⟨curLam, hCurLam, hCall⟩
  let p0 := accPtr ACC_MEM_LO specs 0
  let p2 := accPtr ACC_MEM_LO specs 2
  let p3 := accPtr ACC_MEM_LO specs 3
  let p4 := accPtr ACC_MEM_LO specs 4
  let p5 := accPtr ACC_MEM_LO specs 5
  have hI0 := serializeTx_slot_info cPre metas signers ix df.percProgId hB h0 hnd0
  have hI2 := serializeTx_slot_info cPre metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info cPre metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info cPre metas signers ix df.percProgId hB h4 hnd4
  have hI5 := serializeTx_slot_info cPre metas signers ix df.percProgId hB h5 hnd5
  have h0Lo : ACC_MEM_LO.toNat ≤ p0.toNat := hI0.1
  have h0Hi : p0.toNat + 88 + (cPre.acctOrEmpty (metas[0]'h0).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have h2Lo : ACC_MEM_LO.toNat ≤ p2.toNat := hI2.1
  have h2Hi : p2.toNat + 88 + (cPre.acctOrEmpty (metas[2]'h2).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
  have h3Lo : ACC_MEM_LO.toNat ≤ p3.toNat := hI3.1
  have h3Hi : p3.toNat + 88 + (cPre.acctOrEmpty (metas[3]'h3).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI3.2.1
  have h4Lo : ACC_MEM_LO.toNat ≤ p4.toNat := hI4.1
  have h4Hi : p4.toNat + 88 + (cPre.acctOrEmpty (metas[4]'h4).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI4.2.1
  have h5Lo : ACC_MEM_LO.toNat ≤ p5.toNat := hI5.1
  have h5Hi : p5.toNat + 88 + (cPre.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI5.2.1
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId
  -- Step 1: Rent check skipped because `vaultPda` is pre-funded (`hPreFunded`)
  have hCurLamEq : curLam = (cPre.acctOrEmpty df.vaultPdaKey).lamports := by
    unfold AccountView.lamports at hCurLam; rw [rawLoadU64_ok_iff] at hCurLam
    rw [hCurLam.1, hI3.2.2.2.2.2.1, hKey3]
  have hRentEq : sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 4) = byteArrayReadU64 ix 4 :=
    serializeTx_ix_readU64 cPre metas signers ix df.percProgId hB 4 (by omega)
  have hNotLt : ¬ (curLam < sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 4)) := by
    rw [hCurLamEq, hRentEq]; intro hLt
    exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hPreFunded) (UInt64.lt_iff_toNat_lt.mp hLt)
  rcases KernelSpecs.do_if_jp_ok hCall with ⟨sT, hTr, hCall⟩
  dsimp only at hTr
  have hsT : sT = sPre := by
    split at hTr
    · next hLt => exact absurd hLt hNotLt
    · exact ((pure_ok_iff () () sPre sT).mp hTr).2
  rw [hsT] at hCall
  have hNot3OfNe : ∀ {j : Nat} (hj : j < metas.length)
      (hnd : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 3 → ∀ x, inSlotFull (accPtr ACC_MEM_LO specs j) (cPre.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpanNat (AccountView.dataPtr p3) 165 x ∧
      ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := fun {j} hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne cPre metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
        (by change inSlotFull p3 _ x; unfold inSlotFull inSpanNat; unfold inSpan at h
            rw [ptr_add (b := p3) ABI.accDataLenOffset 80 (by omega)] at h
            have : (8 : UInt64).toNat = 8 := rfl; omega) hx,
     fun h => inSlotFull_disjoint_of_ne cPre metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
        (by change inSlotFull p3 _ x; unfold inSlotFull; unfold inSpanNat at h ⊢
            rw [dataPtr_toNat_of_lt (a := p3) (by omega)] at h; omega) hx,
     fun h => inSlotFull_disjoint_of_ne cPre metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
        (by change inSlotFull p3 _ x; unfold inSlotFull; unfold inSpanNat at h ⊢
            rw [ownerPtr_toNat_of_lt (a := p3) (by omega)] at h; omega) hx⟩
  -- Steps 2–4: Vault Creation (`systemAllocateSigned` + `systemAssignSigned` + `tokenInitializeAccount3`)
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sA, hAl, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sAs, hAs, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sTok, hInitTok, hCall⟩
  have hK0Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p0).toNat ∧ (AccountView.keyPtr p0).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hK3Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p3).toNat ∧ (AccountView.keyPtr p3).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hK4Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p4).toNat ∧ (AccountView.keyPtr p4).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hStkBig : 1000 ≤ STACK_MEM_HI.toNat := by decide
  rcases systemAllocateSigned_ok hPol rfl (by rw [hSpPre]; omega) (by rw [hSpPre]; omega)
      h5Lo (by omega) hSysKey h3Lo (by have : (165 : UInt64).toNat = 165 := rfl; omega)
      hK0Ok.1 hK0Ok.2 hAl with ⟨hSpA, hCpiA, _, _, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = STACK_MEM_HI.toNat - 200 := by
    rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sPre.stackSp.toNat; omega), hSpPre]; rfl
  have hSys2 : accKey sA p5 = systemProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => by
      have hIn5 : inSlotFull p5 (cPre.acctOrEmpty (metas[5]'h5).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, _⟩ := hNot3OfNe h5 hnd5 (by omega) x hIn5
      exact hFr2 x (by unfold inSlotFull inSpanNat at hIn5; omega) hN1 hN2]
    exact hSysKey
  rcases systemAssignSigned_ok hPol hCpiA (by omega) (by omega)
      h5Lo (by omega) hSys2 h3Lo (by omega)
      hK4Ok.1 hK4Ok.2 hK0Ok.1 hK0Ok.2 hAs with ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by
    rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; omega)]; rfl
  have hTok3 : accKey sAs p4 = splTokenProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => by
      have hIn4 : inSlotFull p4 (cPre.acctOrEmpty (metas[4]'h4).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h4 hnd4 (by omega) x hIn4
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn4; omega
      exact (hFr3 x hLo hN3).trans (hFr2 x hLo hN1 hN2)]
    exact hTokKey
  rcases tokenInitializeAccount3_ok hPol (hCpiAs.trans hCpiA)
      (by omega) (by omega)
      h4Lo (by omega) hTok3 h3Lo (by omega)
      h2Lo (by omega) hK3Ok.1 hK3Ok.2 hInitTok with
    ⟨_, _, _, hVOwn, hVPostDL, _, hVMint, hVSplOwn, hVBal, hVState, hVDel, _, hFr4⟩
  have hMintKeyAs : accKey sAs p2 = df.quoteMintKey := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => by
      have hIn2 : inSlotFull p2 (cPre.acctOrEmpty (metas[2]'h2).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h2 hnd2 (by omega) x hIn2
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn2; omega
      exact (hFr3 x hLo hN3).trans (hFr2 x hLo hN1 hN2)]
    exact hI2.2.2.2.1.trans hKey2
  have hVaultKeyAs : readPubkey sAs (AccountView.keyPtr p3) = df.vaultPdaKey := by
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => by
      have hK3 := keyPtr_toNat_of_lt (a := p3) (by omega)
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      have hNoOwn : ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := by
        unfold inSpanNat at hx ⊢; rw [ownerPtr_toNat_of_lt (by omega)]; omega
      have hNoDL : ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x := by
        unfold inSpan; rw [ptr_add ABI.accDataLenOffset 80 (by omega)]
        unfold inSpanNat at hx; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hNoD : ¬ inSpanNat (AccountView.dataPtr p3) 165 x := by
        unfold inSpanNat at hx ⊢; rw [dataPtr_toNat_of_lt (by omega)]; omega
      exact (hFr3 x hLo hNoOwn).trans (hFr2 x hLo hNoDL hNoD)]
    exact hI3.2.2.2.1.trans hKey3
  -- Step 5: Factored `Dex` header write (`initDex_writeHeader_spec`)
  have hSz0 : (cPre.acctOrEmpty (metas[0]'h0).key).data.size = 128 := by
    have h1' := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans hLen0Raw)
    have hLt0 := hB.2.1 (metas[0]'h0) (List.getElem_mem h0); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
  let dData := AccountView.dataPtr p0
  have hDD : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by omega)
  have hD02 := serializeTx_nonDup_disj_slots cPre metas signers ix df.percProgId hB h0 h2 (by omega) hnd0 hnd2
  have hD03 := serializeTx_nonDup_disj_slots cPre metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
  change p0.toNat + 88 + _ + _ ≤ p2.toNat ∨ p2.toNat + 88 + _ + _ ≤ p0.toNat at hD02
  change p0.toNat + 88 + _ + _ ≤ p3.toNat ∨ p3.toNat + 88 + _ + _ ≤ p0.toNat at hD03
  obtain ⟨hDexWriteOut, hMagW, hMintW, hVpW, hNMW, hNPW, hZeroW⟩ :=
    initDex_writeHeader_spec dData (AccountView.keyPtr p2) (AccountView.keyPtr p3) _ _ _ sTok sPost
      (by omega)
      (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (by rw [keyPtr_toNat_of_lt (by omega)]; rcases hD02 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      (by rw [keyPtr_toNat_of_lt (by omega)]; rcases hD03 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      hCall
  have hMintKeyTok : readPubkey sTok (AccountView.keyPtr p2) = df.quoteMintKey :=
    (readPubkey_eq_of_mem_agree (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
      hFr4 x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
        (hNot3OfNe h2 hnd2 (by omega) x (by
          change inSlotFull p2 _ x
          unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega)).2.1).trans hMintKeyAs
  have hVaultKeyTok : readPubkey sTok (AccountView.keyPtr p3) = df.vaultPdaKey :=
    (readPubkey_eq_of_mem_agree (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx =>
      hFr4 x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega) (by
        unfold inSpanNat at hx ⊢
        rw [dataPtr_toNat_of_lt (by omega)]; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)).trans hVaultKeyAs
  -- Frame of untouched slots & `commitTx` reads for `dPost` (slot 0) and `vPost` (slot 3)
  let DirtyKeys : Pubkey → Prop := fun k => k = (metas[0]'h0).key ∨ k = (metas[3]'h3).key
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), (specs[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (cPre.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo => by
    have hIn0D : inSpanNat dData 128 x → inSlotFull p0 (cPre.acctOrEmpty (metas[0]'h0).key).data.size x := fun h => by
      unfold inSlotFull; unfold inSpanNat at h ⊢; omega
    have hIn3L : inSpan (p3 + ABI.accDataLenOffset) 8 x → inSlotFull p3 (cPre.acctOrEmpty (metas[3]'h3).key).data.size x := fun h => by
      unfold inSlotFull inSpanNat; unfold inSpan at h
      rw [ptr_add (b := p3) ABI.accDataLenOffset 80 (by omega)] at h
      have : (8 : UInt64).toNat = 8 := rfl; omega
    have hIn3D : inSpanNat (AccountView.dataPtr p3) 165 x → inSlotFull p3 (cPre.acctOrEmpty (metas[3]'h3).key).data.size x := fun h => by
      unfold inSlotFull; unfold inSpanNat at h ⊢
      rw [dataPtr_toNat_of_lt (a := p3) (by omega)] at h; omega
    have hIn3O : inSpanNat (AccountView.ownerPtr p3) 32 x → inSlotFull p3 (cPre.acctOrEmpty (metas[3]'h3).key).data.size x := fun h => by
      unfold inSlotFull; unfold inSpanNat at h ⊢
      rw [ownerPtr_toNat_of_lt (a := p3) (by omega)] at h; omega
    rw [hDexWriteOut x (fun h => hNo 0 h0 hnd0 (Or.inl rfl) (hIn0D h)),
        hFr4 x hx (fun h => hNo 3 h3 hnd3 (Or.inr rfl) (hIn3D h)),
        hFr3 x hx (fun h => hNo 3 h3 hnd3 (Or.inr rfl) (hIn3O h)),
        hFr2 x hx (fun h => hNo 3 h3 hnd3 (Or.inr rfl) (hIn3L h))
          (fun h => hNo 3 h3 hnd3 (Or.inr rfl) (hIn3D h))]
  have hCommit0 := commitTx_writable_at_slot cPre metas signers sPost hWrt0 h0 rfl hnd0
  let dPost := readChainAcctFromSlot sPost (metas[0]'h0).key p0 (cPre.acctOrEmpty (metas[0]'h0).key).executable
  have hdGet : (commitTx cPre metas signers sPost).accts df.dexKey = some dPost := by rw [← hKey0]; exact hCommit0
  have h0PreAgree : ∀ x, inSlotFull p0 128 x → ¬ inSpanNat dData 128 x → sPost.mem x = sPre.mem x := fun x hx hNotD => by
    have hIn0 : inSlotFull p0 (cPre.acctOrEmpty (metas[0]'h0).key).data.size x := by rw [hSz0]; exact hx
    have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h0 hnd0 (by omega) x hIn0
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn0; omega
    rw [hDexWriteOut x hNotD, hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D]
  have hdLenPost : sPost.readU64 (p0 + ABI.accDataLenOffset) = 128 := by
    have h80 := ptr_add (b := p0) ABI.accDataLenOffset 80 (by omega)
    rw [readU64_eq_of_mem_agree (s2 := sPre) (by omega) fun x hx =>
          h0PreAgree x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega) (by unfold inSpanNat at hx ⊢; omega),
        hLen0Raw]; rfl
  have hdSzPost : dPost.data.size = 128 := by unfold dPost; rw [readChainAcctFromSlot_size, hdLenPost]; rfl
  have hdOwnPost : dPost.owner = df.percProgId := by
    unfold dPost readChainAcctFromSlot; dsimp only
    have hOw := ownerPtr_toNat_of_lt (a := p0) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by omega) fun x hx =>
          h0PreAgree x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega) (by unfold inSpanNat at hx ⊢; omega)]
    exact hOwn0Raw.trans (serializeTx_progId_eq cPre metas signers ix df.percProgId hB)
  have hdMagPost : acctMagic dPost = MAGIC_DEX := by
    unfold acctMagic dPost
    rw [readChainAcctFromSlot_readU32 sPost _ p0 _ 0 (by rw [hdLenPost]; decide) (by rw [hdLenPost]; change dData.toNat + (128 : UInt64).toNat < 2 ^ 64; have : (128 : UInt64).toNat = 128 := rfl; omega),
        show UInt64.ofNat 0 = 0 from rfl, u64_add_0]; exact hMagW
  have hdMintPost : acctDexQuoteMint dPost = df.quoteMintKey := by
    change byteArrayReadPubkey dPost.data 8 = df.quoteMintKey
    unfold dPost
    rw [readChainAcctFromSlot_readPubkey sPost _ p0 _ 8 (by rw [hdLenPost]; decide) (by rw [hdLenPost]; change dData.toNat + (128 : UInt64).toNat < 2 ^ 64; have : (128 : UInt64).toNat = 128 := rfl; omega)]
    exact hMintW.trans hMintKeyTok
  have hdVpPost : acctDexVaultPda dPost = df.vaultPdaKey := by
    change byteArrayReadPubkey dPost.data 40 = df.vaultPdaKey
    unfold dPost
    rw [readChainAcctFromSlot_readPubkey sPost _ p0 _ 40 (by rw [hdLenPost]; decide) (by rw [hdLenPost]; change dData.toNat + (128 : UInt64).toNat < 2 ^ 64; have : (128 : UInt64).toNat = 128 := rfl; omega)]
    exact hVpW.trans hVaultKeyTok
  have hdNM : acctDexNextMarketId dPost = 1 := by
    change byteArrayReadU64 dPost.data 72 = 1
    unfold dPost
    rw [readChainAcctFromSlot_readU64 sPost _ p0 _ 72 (by rw [hdLenPost]; decide) (by change dData.toNat + 72 + 8 ≤ 2 ^ 64; omega)]; exact hNMW
  have hdNP : acctDexNextPortfolioId dPost = 1 := by
    change byteArrayReadU64 dPost.data 80 = 1
    unfold dPost
    rw [readChainAcctFromSlot_readU64 sPost _ p0 _ 80 (by rw [hdLenPost]; decide) (by change dData.toNat + 80 + 8 ≤ 2 ^ 64; omega)]; exact hNPW
  have hdZeroField : ∀ off : Nat, 88 ≤ off → off + 8 ≤ 128 → byteArrayReadU64 dPost.data off = 0 := fun off hLo hHi => by
    unfold dPost
    rw [readChainAcctFromSlot_readU64 sPost _ p0 _ off (by rw [hdLenPost]; change off + 8 ≤ 128; omega) (by change dData.toNat + off + 8 ≤ 2 ^ 64; omega)]
    exact hZeroW off hLo hHi
  have hdVB : acctDexVaultBalance dPost = 0 := hdZeroField 88 (by decide) (by decide)
  have hd4 : acctDexFourBuckets dPost = 0 := by
    change (byteArrayReadU64 dPost.data 96).toNat + (byteArrayReadU64 dPost.data 104).toNat +
      (byteArrayReadU64 dPost.data 112).toNat + (byteArrayReadU64 dPost.data 120).toNat = 0
    rw [hdZeroField 96 (by decide) (by decide), hdZeroField 104 (by decide) (by decide),
        hdZeroField 112 (by decide) (by decide), hdZeroField 120 (by decide) (by decide)]; rfl
  -- Post-state SPL Vault at slot 3 (`df.vaultTokKey = df.vaultPdaKey`)
  have hCommit3 := commitTx_writable_at_slot cPre metas signers sPost hWrt3 h3 rfl hnd3
  let vPost := readChainAcctFromSlot sPost (metas[3]'h3).key p3 (cPre.acctOrEmpty (metas[3]'h3).key).executable
  have hvGet : (commitTx cPre metas signers sPost).accts df.vaultTokKey = some vPost := by rw [hVt, ← hKey3]; exact hCommit3
  have h3TokAgree : ∀ x, inSpanNat p3 253 x → sPost.mem x = sTok.mem x := fun x hx =>
    hDexWriteOut x fun hin => by unfold inSpanNat at hx hin; rcases hD03 with h | h <;> omega
  have hvLenPost : sPost.readU64 (p3 + ABI.accDataLenOffset) = 165 := by
    have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by omega)
    rw [readU64_eq_of_mem_agree (s2 := sTok) (by omega) fun x hx => h3TokAgree x (by unfold inSpanNat at hx ⊢; omega), hVPostDL]
  have hvSzPost : vPost.data.size = 165 := by unfold vPost; rw [readChainAcctFromSlot_size, hvLenPost]; rfl
  have hvOwnProg : vPost.owner = splTokenProgId := by
    unfold vPost readChainAcctFromSlot; dsimp only
    have hOw := ownerPtr_toNat_of_lt (a := p3) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := sTok) (by omega) fun x hx => h3TokAgree x (by unfold inSpanNat at hx ⊢; omega)]
    exact hVOwn
  have hVD := dataPtr_toNat_of_lt (a := p3) (by omega)
  have hVDataNW : (AccountView.dataPtr p3).toNat + (sPost.readU64 (p3 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hvLenPost]; have : (165 : UInt64).toNat = 165 := rfl; omega
  have hvState : vPost.splState = 1 := by
    unfold ChainAcct.splState vPost
    rw [readChainAcctFromSlot_byte sPost _ p3 _ 108 (by rw [hvLenPost]; decide)]
    exact (h3TokAgree _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)).trans hVState
  have hvMint : vPost.splMint = df.quoteMintKey := by
    unfold ChainAcct.splMint vPost
    rw [readChainAcctFromSlot_readPubkey sPost _ p3 _ 0 (by rw [hvLenPost]; decide) hVDataNW,
        show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        readPubkey_eq_of_mem_agree (s2 := sTok) (by omega) fun x hx => h3TokAgree x (by unfold inSpanNat at hx ⊢; omega)]
    unfold splMint SPL_TOKEN_MINT_OFF at hVMint; rw [u64_add_0] at hVMint; exact hVMint.trans hMintKeyAs
  have hvSplOwn : vPost.splOwner = df.vaultPdaKey := by
    unfold ChainAcct.splOwner vPost
    rw [readChainAcctFromSlot_readPubkey sPost _ p3 _ 32 (by rw [hvLenPost]; decide) hVDataNW,
        readPubkey_eq_of_mem_agree (s2 := sTok) (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun x hx =>
          h3TokAgree x (by unfold inSpanNat at hx ⊢; rw [u64_add_ofNat_toNat_noWrap (by omega)] at hx; omega)]
    exact hVSplOwn.trans hVaultKeyAs
  have hvAmt : vPost.splAmount = 0 := by
    unfold ChainAcct.splAmount vPost
    rw [readChainAcctFromSlot_readU64 sPost _ p3 _ 64 (by rw [hvLenPost]; decide) (by omega),
        readU64_eq_of_mem_agree (s2 := sTok) (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun x hx =>
          h3TokAgree x (by unfold inSpanNat at hx ⊢; rw [u64_add_ofNat_toNat_noWrap (by omega)] at hx; omega)]
    exact hVBal
  have hvDel : vPost.splDelegateOpt = 0 := by
    unfold ChainAcct.splDelegateOpt vPost
    rw [readChainAcctFromSlot_readU32 sPost _ p3 _ 72 (by rw [hvLenPost]; decide) hVDataNW,
        readU32_eq_of_mem_agree (s2 := sTok) (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) fun x hx =>
          h3TokAgree x (by unfold inSpanNat at hx ⊢; rw [u64_add_ofNat_toNat_noWrap (by omega)] at hx; omega)]
    exact hVDel
  have hPostNoMkt : ∀ k a, (commitTx cPre metas signers sPost).accts k = some a →
      ¬ isLiveMktAcct df.percProgId a := by
    intro k a ha
    by_cases hDirty : DirtyKeys k
    · rcases hDirty with rfl | rfl
      · rw [hCommit0] at ha; cases ha
        exact fun h => by have := h.2.1; rw [hdSzPost] at this; exact absurd this (by decide)
      · rw [hCommit3] at ha; cases ha
        exact fun h => by have := h.2.1; rw [hvSzPost] at this; exact absurd this (by decide)
    · cases hPre : cPre.accts k with
      | some a0 =>
        have hUnch := commitTx_unchanged_of_not_dirtyKey_some cPre metas signers ix df.percProgId sPost DirtyKeys hB hMem hDirty hPre
        rw [hUnch] at ha; cases ha; exact hCleanPre k a hPre
      | none =>
        have hSz0' := commitTx_noNoneToLive_of_not_dirtyKey cPre metas signers ix df.percProgId sPost DirtyKeys hB hMem hDirty hPre ha
        exact fun h => by have := h.2.1; rw [hSz0'.1] at this; exact absurd this (by decide)
  have hdLive : isLiveDexAcct df.percProgId dPost := ⟨hdOwnPost, hdSzPost, hdMagPost⟩
  have hvInit : vPost.isInitSplTokenV1 := ⟨hvOwnProg, hvSzPost, hvState⟩
  refine ⟨⟨⟨hVt, dPost, vPost, hdGet, hdLive, hdMintPost, hdVpPost, by rw [hd4, hdVB]; rfl,
            hvGet, hvInit, hvMint, hvSplOwn, hvDel, by rw [hdVB, hvAmt]; exact Nat.le_refl _⟩,
          fun m a hGet =>
            let hNm := hPostNoMkt m a hGet
            ⟨fun hL => absurd hL hNm, fun hL => absurd hL hNm,
             fun hL => absurd hL hNm, fun hL => absurd hL hNm⟩⟩,
          ⟨dPost, hdGet, hdLive, hdMintPost, hdVpPost, hdVB, hd4, hdNM, hdNP⟩,
          ⟨vPost, hvGet, hvInit, hvMint, hvSplOwn, hvAmt, hvDel⟩⟩

/-! ===========================================================================
    SECTION 3: SINGLE-PASS TRACE FOLDS (USING `ProgramTrace.TraceLedger`!)
    =========================================================================== -/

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
    ∃ aN, cN.accts k = some aN ∧ isClosedAcct df.percProgId aN :=
  trace_preserves_inv (Inv := fun c => ∃ a, c.accts k = some a ∧ isClosedAcct df.percProgId a)
    (fun _ _ _ ⟨a1, h1, hCl1⟩ hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      exact w.core.closedAbsorbing k a1 h1 hCl1)
    ⟨a0, h0, hCl0⟩ hTr

/-- Live-or-closed dichotomy for any `Market` across `PercolatorAgaveTrace`. -/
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
    (∃ aN, cN.accts mKey = some aN ∧ isClosedAcct df.percProgId aN) :=
  trace_preserves_inv
    (Inv := fun c =>
      (∃ a, c.accts mKey = some a ∧ isLiveMktAcct df.percProgId a ∧
        ∀ i, MktBirthFrozenOff i → byteArrayRead a.data i = byteArrayRead a0.data i) ∨
      (∃ a, c.accts mKey = some a ∧ isClosedAcct df.percProgId a))
    (fun _ _ _ ih hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      rcases ih with ⟨a1, h1, hLive1, hFrz1⟩ | ⟨a1, h1, hCl1⟩
      · obtain ⟨a2, h2, hLive2 | hCl2⟩ := w.liveMktStayOrClose mKey a1 h1 hLive1
        · have hFrz12 := w.core.mktBirthFrozen mKey a1 a2 h1 h2 hLive1 hLive2
          exact Or.inl ⟨a2, h2, hLive2, fun i hi => (hFrz12 i hi).trans (hFrz1 i hi)⟩
        · exact Or.inr ⟨a2, h2, hCl2⟩
      · exact Or.inr (w.core.closedAbsorbing mKey a1 h1 hCl1))
    (Or.inl ⟨a0, h0, hLive0, fun _ _ => rfl⟩) hTr

/-- Corollary: if `mKey` is live at BOTH `c0` and `cN`, ALL `MktBirthFrozenOff` bytes are
    permanently unchanged! -/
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
    exact absurd hCl (isLiveMktAcct_not_closed hLiveN)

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
  have hInit : ChainGlobalInv df c0 ∧
      ∃ d, c0.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧
        ∀ i, DexBirthFrozenOff i → byteArrayRead d.data i = byteArrayRead d0.data i := by
    rcases hInv0.1 with ⟨_, d', _, hd', hLive', _⟩
    rw [hd0] at hd'; cases hd'
    exact ⟨hInv0, d0, hd0, hLive', fun _ _ => rfl⟩
  exact (trace_preserves_inv
    (Inv := fun c => ChainGlobalInv df c ∧
      ∃ d, c.accts df.dexKey = some d ∧ isLiveDexAcct df.percProgId d ∧
        ∀ i, DexBirthFrozenOff i → byteArrayRead d.data i = byteArrayRead d0.data i)
    (fun _ _ _ ⟨hInv1, d1, hd1, hLive1, hFrz1⟩ hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      have hInv2 := w.preserves_globalInv hInv1
      rcases hInv2.1 with ⟨_, d2, _, hd2, _, _⟩
      have ⟨hLive2, hFrz12⟩ := w.core.dexBirthFrozen d1 d2 hd1 hd2 hLive1
      exact ⟨hInv2, d2, hd2, hLive2, fun i hi => (hFrz12 i hi).trans (hFrz1 i hi)⟩)
    hInit hTr).2

/-- Atomic pre/post chain pair recorded in a `TraceLedger` for whole-trace oracle clamp audits. -/
structure ChainStepPair where
  cBefore : Chain
  cAfter  : Chain

/-- Single-step relation asserting `Spec.OracleMarkClamped` between `p.cBefore` and `p.cAfter`. -/
def OracleClampedStep (df : DeploymentFacts) (c1 c2 : Chain) (p : ChainStepPair) : Prop :=
  p.cBefore = c1 ∧ p.cAfter = c2 ∧ OracleMarkClamped df.percProgId c1 c2

/-- **ITEM 1 — Whole-Trace `OracleMarkClamped` Ledger (`trace_oracleMarkClamped`)**:
    Every atomic step `(c1, c2)` along ANY `PercolatorAgaveTrace c0 cN` satisfies
    `Spec.OracleMarkClamped df.percProgId c1 c2` (bounding `|ΔmarkPrice|`, `|ΔkLong|`, and
    `|ΔkShort|` by `effOracleMaxMoveBps` + 1-update-per-slot rate limit), lifted via
    `LeanSVM.Verify.programTrace_to_ledger`! -/
theorem trace_oracleMarkClamped
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN) :
    ∃ steps : List ChainStepPair,
      TraceLedger (OracleClampedStep df) c0 cN steps ∧
      ∀ p ∈ steps, OracleMarkClamped df.percProgId p.cBefore p.cAfter := by
  have hStep : ∀ c1 c2 signers, True →
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c1 c2 signers →
      True ∧ ∃ p : ChainStepPair, OracleClampedStep df c1 c2 p := fun c1 c2 _ _ hS => by
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    exact ⟨trivial, ⟨c1, c2⟩, rfl, rfl, w.core.oracleMarkClamped⟩
  obtain ⟨_, steps, hL⟩ := programTrace_to_ledger (Inv := fun _ => True) hStep trivial hTr
  refine ⟨steps, hL, ?_⟩
  clear hTr hStep
  induction hL with
  | nil => intro _ hm; cases hm
  | snoc _ hS ih =>
    intro p hp
    rcases List.mem_append.mp hp with hL' | hR'
    · exact ih p hL'
    · have heq := List.mem_singleton.mp hR'; subst heq
      rw [hS.1, hS.2.1]; exact hS.2.2

/-- **Cumulative Market Trace Ledger (`MktTraceLedger`)** for market `mKey` across `c0 →* cN`:
    Records EVERY byte-linked `SettleRecord` (paired with its exact step pre-state `Chain`) and
    `MktValueEvent` on `mKey`, proving:
    1. Item 1 byte linkage: every `(cStep, r) ∈ linkedRecords` satisfies
       `r.mktKey = mKey ∧ r.valid ∧ r.linkedToChain df.percProgId cStep`, with
       `settleRecords = linkedRecords.map Prod.snd`.
    2. S1(a): every `e ∈ events` has `e.mktKey = mKey ∧ (e.adlTriggered = true → 0 < e.shortfall)`.
    3. P1/P4 shortfall coupling: `sumShortfall ≤ listSum (settleRecords.map (·.shortfall))`.
    4. Exact pure-`Nat` whole-trace value + fronting conservation identity:
       `sumHaircut + sumFrontWriteOff + P⁺_N + R_0 + F_N + sumLoss = P⁺_0 + R_N + F_0 + sumDust + sumGain + sumShortfall`.
    5. Zero-shortfall deficit-latch preservation: if `deficitMode_0 = 0` and all `settleRecords`
       have `shortfall = 0`, then `deficitMode_N = 0`. -/
structure MktTraceLedger (df : DeploymentFacts) (mKey : Pubkey) (c0 cN : Chain) where
  linkedRecords : List (Chain × SettleRecord)
  events        : List MktValueEvent
  linkedOk      : ∀ p ∈ linkedRecords, p.2.mktKey = mKey ∧ p.2.valid ∧ p.2.linkedToChain df.percProgId p.1
  eventsOk      : ∀ e ∈ events, e.mktKey = mKey ∧ (e.adlTriggered = true → 0 < e.shortfall)
  shortfallLe   : listSum (events.map (·.shortfall)) ≤ listSum ((linkedRecords.map Prod.snd).map (·.shortfall))
  valueIdentity :
    ∀ a0 aN, c0.accts mKey = some a0 → cN.accts mKey = some aN →
      listSum (events.map (·.haircut)) + listSum (events.map (·.frontWriteOff)) +
        (acctMktTotalPosPnl aN).toNat + (acctMktRealizedPool a0).toNat +
        (acctMktInsFronted aN).toNat + listSum (events.map (·.loss)) =
      (acctMktTotalPosPnl a0).toNat + (acctMktRealizedPool aN).toNat +
        (acctMktInsFronted a0).toNat + listSum (events.map (·.dust)) +
        listSum (events.map (·.gain)) + listSum (events.map (·.shortfall))
  noDeficitIfNoShortfall :
    ∀ a0 aN, c0.accts mKey = some a0 → cN.accts mKey = some aN →
      acctMktDeficitMode a0 = 0 →
      (∀ r ∈ linkedRecords.map Prod.snd, r.shortfall = 0) →
      acctMktDeficitMode aN = 0
  composedValid :
    ∀ a0 aN, c0.accts mKey = some a0 → cN.accts mKey = some aN →
      (events.foldl MktValueEvent.compose (MktValueEvent.zero mKey)).valid a0 aN

private theorem foldl_compose_shortfall_eq (es : List MktValueEvent) (acc : MktValueEvent) :
    (es.foldl MktValueEvent.compose acc).shortfall = acc.shortfall + listSum (es.map (·.shortfall)) := by
  induction es generalizing acc with
  | nil => simp [listSum]
  | cons e rest ih =>
    simp only [List.foldl_cons, List.map_cons, listSum, ih, MktValueEvent.compose]
    omega

/-- Convenience projection: flat list of `SettleRecord`s in a `MktTraceLedger`. -/
def MktTraceLedger.settleRecords {df : DeploymentFacts} {mKey : Pubkey} {c0 cN : Chain}
    (L : MktTraceLedger df mKey c0 cN) : List SettleRecord :=
  L.linkedRecords.map Prod.snd

/-- Whole-trace `NoNonBankruptcyAdlDilution` projection from `MktTraceLedger.composedValid`:
    whenever `AdlScaleBound a0` and cumulative shortfall across the trace is `0`, neither
    `adlLong` nor `adlShort` can ever decrease (`adl₀ ≤ adlₙ`), even if `deficitMode ≠ 0`. -/
theorem MktTraceLedger.adlNoDilute {df : DeploymentFacts} {mKey : Pubkey} {c0 cN : Chain}
    (L : MktTraceLedger df mKey c0 cN) {a0 aN : ChainAcct}
    (h0 : c0.accts mKey = some a0) (hN : cN.accts mKey = some aN)
    (hScale0 : AdlScaleBound a0)
    (hSf0 : listSum (L.events.map (·.shortfall)) = 0) :
    (acctMktAdlLong a0).toNat ≤ (acctMktAdlLong aN).toNat ∧
    (acctMktAdlShort a0).toNat ≤ (acctMktAdlShort aN).toNat := by
  have hCv := (L.composedValid a0 aN h0 hN).2.2.2.2
  have hCompSf : (L.events.foldl MktValueEvent.compose (MktValueEvent.zero mKey)).shortfall = 0 := by
    rw [foldl_compose_shortfall_eq, hSf0]; rfl
  exact hCv hCompSf hScale0

theorem MktTraceLedger.recordsOk {df : DeploymentFacts} {mKey : Pubkey} {c0 cN : Chain}
    (L : MktTraceLedger df mKey c0 cN) :
    ∀ r ∈ L.settleRecords, r.mktKey = mKey ∧ r.valid ∧ ∃ cStep, (cStep, r) ∈ L.linkedRecords ∧ r.linkedToChain df.percProgId cStep := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨⟨cStep, r'⟩, hMem, hEq⟩
  dsimp only at hEq; subst hEq
  have ⟨hM, hV, hL⟩ := L.linkedOk (cStep, r') hMem
  exact ⟨hM, hV, cStep, hMem, hL⟩

/-- Single-pass fold producing a `MktTraceLedger` (or permanent `isClosedAcct`) for ANY market `mKey`
    starting live at `c0` across ANY `PercolatorAgaveTrace c0 cN`. -/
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
      linkedRecords := []
      events := []
      linkedOk := fun _ h => by cases h
      eventsOk := fun _ h => by cases h
      shortfallLe := Nat.le_refl 0
      valueIdentity := fun a0' aN' h1 h2 => by
        rw [h0] at h1 h2; cases h1; cases h2; simp [listSum]
      noDeficitIfNoShortfall := fun a0' aN' h1 h2 hD _ => by
        rw [h0] at h1 h2; cases h1; cases h2; exact hD
      composedValid := fun a0' aN' h1 h2 => by
        rw [h0] at h1 h2; cases h1; cases h2
        exact MktValueEvent.zero_valid mKey a0
    }⟩⟩
  | @step c1 c2 signers hTr1 hS ih =>
    have hInv1 := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr1 hInv0
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨a1, h1, hLive1, hDex1, ⟨L1⟩⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨a2, h2, hLive2 | hCl2⟩ := w.liveMktStayOrClose mKey a1 h1 hLive1
      · left
        have hFrz12 := w.core.mktBirthFrozen mKey a1 a2 h1 h2 hLive1 hLive2
        have hDex2 : acctMktDex a2 = df.dexKey :=
          (mktBirthFrozen_preserves_fields hFrz12).2.2.1.trans hDex1
        have ⟨hNoBk1, hAdl1, hMaxFr1, _⟩ := hInv1.2 mKey a1 h1
        obtain ⟨e, heSrc, heMkt, heValid⟩ :=
          w.core.mktValueConserved mKey a1 a2 h1 h2 hLive1 hLive2 hDex1 hNoBk1 hAdl1 hMaxFr1
        let stepRecs := w.core.settleRecords.filter (fun r => r.mktKey == mKey)
        let stepPairs := stepRecs.map (fun r => (c1, r))
        have hStepPairsMap : stepPairs.map Prod.snd = stepRecs := by
          simp [stepPairs, List.map_map, Function.comp_def]
        have hStepPairsOk : ∀ p ∈ stepPairs, p.2.mktKey = mKey ∧ p.2.valid ∧ p.2.linkedToChain df.percProgId p.1 := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
          rw [List.mem_filter] at hr
          have ⟨hV, hL⟩ := w.core.settleRecordsValid r hr.1
          exact ⟨beq_iff_eq.mp hr.2, hV, hL⟩
        have heShortLe : e.shortfall ≤ listSum (stepRecs.map (·.shortfall)) := by
          rcases heSrc with heIn | heZero
          · have hFold := w.core.mktShortfallFromSettle e heIn
            rw [heMkt] at hFold
            rw [foldl_shortfall_eq_listSum stepRecs 0, Nat.zero_add] at hFold
            exact hFold
          · rw [heZero]; exact Nat.zero_le _
        have hVal1 := L1.valueIdentity a0 a1 h0 h1
        have hVal12 := heValid.2.1
        refine ⟨a2, h2, hLive2, hDex2, ⟨{
          linkedRecords := L1.linkedRecords ++ stepPairs
          events := L1.events ++ [e]
          linkedOk := fun p hp => by
            rcases List.mem_append.mp hp with hL | hR
            · exact L1.linkedOk p hL
            · exact hStepPairsOk p hR
          eventsOk := fun ev hev => by
            rcases List.mem_append.mp hev with hL | hR
            · exact L1.eventsOk ev hL
            · have hEq : ev = e := List.mem_singleton.mp hR
              subst hEq; exact ⟨heMkt, heValid.1⟩
          shortfallLe := by
            simp only [List.map_append, hStepPairsMap, listSum_append, List.map_cons, List.map_nil, listSum, Nat.add_zero]
            exact Nat.add_le_add L1.shortfallLe heShortLe
          valueIdentity := fun a0' a2' h0' h2' => by
            rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            simp only [List.map_append, List.map_cons, List.map_nil, listSum_append, listSum, Nat.add_zero]
            omega
          noDeficitIfNoShortfall := fun a0' a2' h0' h2' hDef0 hAllZ => by
            rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            rw [List.map_append, hStepPairsMap] at hAllZ
            have hDef1 : acctMktDeficitMode a1 = 0 :=
              L1.noDeficitIfNoShortfall a0 a1 h0 h1 hDef0
                (fun r hr => hAllZ r (List.mem_append_left stepRecs hr))
            exact Classical.byContradiction fun hDef2Ne => by
              obtain ⟨r, hrIn, hrMkt, hrPos⟩ :=
                w.noDeficitWithoutShortfall mKey a1 a2 h1 h2 hLive1 hLive2 hDef1 hDef2Ne
              have hrStep : r ∈ stepRecs :=
                List.mem_filter.mpr ⟨hrIn, beq_iff_eq.mpr hrMkt⟩
              have hrZero := hAllZ r (List.mem_append_right (L1.linkedRecords.map Prod.snd) hrStep)
              omega
          composedValid := fun a0' a2' h0' h2' => by
            rw [h0] at h0'; cases h0'; rw [h2] at h2'; cases h2'
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact MktValueEvent.compose_valid (L1.composedValid a0 a1 h0 h1) heValid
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

/-- Single-step relation for a non-closed `PortfolioLedgerEntry` on `pKey`. -/
def BoundedLedgerStep (df : DeploymentFacts) (u pKey : Pubkey)
    (c1 c2 : Chain) (e : PortfolioLedgerEntry) : Prop :=
  e.cBefore = c1 ∧ e.cAfter = c2 ∧
  BoundedEventValid df u pKey c1 c2 e.signers e.event ∧
  e.event ≠ .closedFlat

/-- **Bounded Per-Portfolio Ledger Chain (`BoundedLedgerChain`)**:
    Direct instantiation of `LeanSVM.Verify.TraceLedger (BoundedLedgerStep df u pKey)` proving
    that EVERY step from `c0` to `cN` on portfolio `pKey` (owned by `u`) is explained by an
    active, compiled-verified `Spec.BoundedEventValid` entry (never `.closedFlat`). -/
abbrev BoundedLedgerChain (df : DeploymentFacts) (u pKey : Pubkey) :
    Chain → Chain → List PortfolioLedgerEntry → Prop :=
  TraceLedger (BoundedLedgerStep df u pKey)

/-- **Exact Telescoping Theorem (`BoundedLedgerChain.telescopes`)**:
    Total portfolio collateral change `(totalCap_N : Int) - (totalCap_0 : Int)` equals
    `traceNetDelta pKey entries` EXACTLY! -/
theorem BoundedLedgerChain.telescopes {df : DeploymentFacts} {u pKey : Pubkey}
    {c0 cN : Chain} {entries : List PortfolioLedgerEntry}
    (hChain : BoundedLedgerChain df u pKey c0 cN entries) :
    (chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) =
      traceNetDelta pKey entries := by
  induction hChain with
  | nil => simp [traceNetDelta]
  | snoc _ hStep ih =>
    rw [traceNetDelta_append]
    simp only [traceNetDelta, hStep.1, hStep.2.1, entryCapDelta]
    omega

/-- Every entry inside a `BoundedLedgerChain` satisfies `BoundedEventValid` and `event ≠ .closedFlat`. -/
theorem BoundedLedgerChain.all_valid {df : DeploymentFacts} {u pKey : Pubkey}
    {c0 cN : Chain} {entries : List PortfolioLedgerEntry}
    (hChain : BoundedLedgerChain df u pKey c0 cN entries) :
    ∀ e ∈ entries, BoundedEventValid df u pKey e.cBefore e.cAfter e.signers e.event ∧
      e.event ≠ .closedFlat := by
  induction hChain with
  | nil => intro _ hm; cases hm
  | snoc _ hStep ih =>
    intro e' hm
    rcases List.mem_append.mp hm with hL | hR
    · exact ih e' hL
    · have hEq := List.mem_singleton.mp hR; subst hEq
      rw [hStep.1, hStep.2.1]; exact ⟨hStep.2.2.1, hStep.2.2.2⟩

/-- Helper: any active (non-`.closedFlat`) `BoundedEventValid` preserves `ChainActivePflOk`. -/
theorem boundedEventValid_preserves_active
    {df : DeploymentFacts} {u pKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {ev : BoundedStepEvent}
    (hValid : BoundedEventValid df u pKey c1 c2 signers ev)
    (hNotClosed : ev ≠ .closedFlat) :
    ChainActivePflOk df u pKey c2 := by
  cases ev with
  | noop => rcases hValid with ⟨_, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | deposit _ => rcases hValid with ⟨_, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | withdraw _ => rcases hValid with ⟨_, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | refreshLeg _ _ _ _ => rcases hValid with ⟨_, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | signedTrade _ _ _ _ _ _ _ _ => rcases hValid with ⟨_, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | matcherTrade _ _ => rcases hValid with ⟨_, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | liquidation _ _ _ _ => rcases hValid with ⟨_, _, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | clearDeadLeg _ _ _ _ => rcases hValid with ⟨_, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | forceClosePair _ _ _ _ _ _ => rcases hValid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | claimResolved _ _ _ _ _ _ => rcases hValid with ⟨_, _, _, _, _, _, _, _, _, a2, _, h2, _, hL2, hD2, hO2, _⟩; exact ⟨a2, h2, hL2, hD2, hO2⟩
  | closedFlat => exact absurd rfl hNotClosed

/-- Fold a `BoundedLedgerChain` (or permanent `ChainClosedPflOk`) for ANY active portfolio
    over ANY `PercolatorAgaveTrace c0 cN`. -/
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
    exact Or.inl ⟨hAct0, [], TraceLedger.nil c0, fun _ _ h => by cases h⟩
  | @step c1 c2 signers _ hS ih =>
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨hAct1, entries1, hChain1, hNoSig1⟩ | ⟨a1, h1, hCl1⟩
    · obtain ⟨ev, hValid⟩ := w.core.pflBoundedEvent u pKey hAct1
      by_cases hCl : ev = .closedFlat
      · subst hCl
        rcases hValid with ⟨_, _, a2, _, h2, _, _, _, _, hCl2⟩
        exact Or.inr ⟨a2, h2, hCl2⟩
      · have hAct2 := boundedEventValid_preserves_active hValid hCl
        let e : PortfolioLedgerEntry := ⟨c1, c2, signers, ev⟩
        refine Or.inl ⟨hAct2, entries1 ++ [e],
          TraceLedger.snoc hChain1 ⟨rfl, rfl, hValid, hCl⟩, fun hU e' he' => ?_⟩
        rcases List.mem_append.mp he' with hL | hR
        · exact hNoSig1 hU e' hL
        · have hEq : e' = e := List.mem_singleton.mp hR
          subst hEq; exact hS.signer_not_mem hU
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
    exact absurd hCl (isLivePflAcct_not_closed hLiveN)

/-- Non-signing portfolio owner-gating across ANY `PercolatorAgaveTrace`. -/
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
      acctPflMatcherCtx aN = acctPflMatcherCtx a0 :=
  trace_preserves_inv
    (Inv := fun c => ∃ a, c.accts pKey = some a ∧ isLivePflAcct df.percProgId a ∧
      acctPflOwner a = u ∧ acctPflDex a = df.dexKey ∧ acctPflMatcherCtx a = acctPflMatcherCtx a0)
    (fun _ _ signers ⟨a1, h1, hLive1, hOwn1, hDex1, hMc1⟩ hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      have hNotSig : acctPflOwner a1 ∉ signers := by rw [hOwn1]; exact hS.signer_not_mem hU
      obtain ⟨a2, h2, hLive2, hOwn2, hDex2, hMc2⟩ := w.core.pflOwnerGated pKey a1 h1 hLive1 hNotSig
      exact ⟨a2, h2, hLive2, hOwn2.trans hOwn1, hDex2.trans hDex1, hMc2.trans hMc1⟩)
    ⟨a0, h0, hLive0, hOwn0, hDex0, rfl⟩ hTr

/-- Predicate asserting market `mKey` does not enter `STATUS_RESOLVED` at any intermediate state
    along a trace `c0 →* cN` (e.g., an active live market). -/
def MktNeverResolvedOnTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop)
    (mKey : Pubkey) (c0 cN : Chain) : Prop :=
  ∀ cMid aMid,
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cMid →
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas cMid cN →
    cMid.accts mKey = some aMid → isLiveMktAcct df.percProgId aMid →
    acctMktStatus aMid ≠ STATUS_RESOLVED

/-- Resolved-phase suffix trace: every step `c2 → c3` along `cPre →* cN` keeps live market
    `mKey` in `STATUS_RESOLVED` at its post-state `c3` (covering `ResolveMarket` followed by
    arbitrary `ClaimResolved` / unrelated / external steps). -/
inductive MktResolvedTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop)
    (mKey : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey c c
  | step {c1 c2 c3 : Chain} {signers : List Pubkey} :
      MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey c1 c2 →
      PercolatorAgaveStep df tcb allowedSigners allowedInboundPdas c2 c3 signers →
      (∀ a3, c3.accts mKey = some a3 → isLiveMktAcct df.percProgId a3 →
        acctMktStatus a3 = STATUS_RESOLVED) →
      MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey c1 c3

theorem MktResolvedTrace.toAgaveTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mKey : Pubkey} {c1 c2 : Chain}
    (h : MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey c1 c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c1 c2 := by
  induction h with
  | refl => exact ProgramAgaveTrace.refl _
  | step _ hS _ ih => exact ProgramAgaveTrace.step ih hS

/-- **Core Insurance Custody & Cash-Floor Fold (`fold_mkt_ins_floor_or_closed`)**:
    Over ANY `PercolatorAgaveTrace` where `acctMktInsuranceAuth m0` never signs, a live market `m0`
    either closes (`isClosedAcct`) OR remains live `mN` with:
    1. Birth-frozen `maxFrontBps` & `insuranceAuth`,
    2. **Zero-loss cash specialization (`maxFrontBps = 0`, `insuranceAuth ≠ 0`)**:
       `I₀ ≤ Iₙ` unconditionally across ALL traces (even across `STATUS_RESOLVED` / `STATUS_TOMBSTONED`!),
    3. **Non-resolved phase (`MktNeverResolvedOnTrace`)**:
       combined `I₀ + F₀ ≤ Iₙ + Fₙ` AND Core cash floor
       `(I₀ + F₀) * (BPS_DEN - maxFrontBps) ≤ Iₙ * BPS_DEN` (whenever initial cash obeys the floor,
       trivially satisfied when `F₀ = 0`). -/
theorem fold_mkt_ins_floor_or_closed
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {m0 : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hNoInsSig : UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth m0))
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct df.percProgId m0) :
    (∃ mN,
      cN.accts mKey = some mN ∧ isLiveMktAcct df.percProgId mN ∧
      acctMktMaxFrontBps mN = acctMktMaxFrontBps m0 ∧
      acctMktInsuranceAuth mN = acctMktInsuranceAuth m0 ∧
      (acctMktMaxFrontBps m0 = 0 → acctMktInsuranceAuth m0 ≠ Pubkey.zero →
        (acctMktInsurance m0).toNat ≤ (acctMktInsurance mN).toNat) ∧
      (((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat ≤
          (acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat ∧
        (((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
            (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
          (acctMktInsurance m0).toNat * BPS_DEN.toNat →
          ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
            (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
          (acctMktInsurance mN).toNat * BPS_DEN.toNat)) ∨
        ∃ cMid aMid,
          PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cMid ∧
          PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas cMid cN ∧
          cMid.accts mKey = some aMid ∧ isLiveMktAcct df.percProgId aMid ∧
          acctMktStatus aMid = STATUS_RESOLVED)) ∨
    (∃ mN, cN.accts mKey = some mN ∧ isClosedAcct df.percProgId mN) := by
  induction hTr with
  | refl =>
    exact Or.inl ⟨m0, hM0, hLiveM0, rfl, rfl, fun _ _ => Nat.le_refl _, Or.inl ⟨Nat.le_refl _, id⟩⟩
  | @step c1 c2 signers hTr1 hS ih =>
    have hInv1 := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr1 hInv0
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨m1, hM1, hLiveM1, hMax1, hAuth1, hZero1, hNonRes1⟩ | ⟨m1, hM1, hCl1⟩
    · obtain ⟨m2, hM2, hLiveM2 | hCl2⟩ := w.liveMktStayOrClose mKey m1 hM1 hLiveM1
      · rcases mktBirthFrozen_preserves_fields (w.core.mktBirthFrozen mKey m1 m2 hM1 hM2 hLiveM1 hLiveM2) with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMax12, hAuth12⟩
        have hMax2 : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m0 := hMax12.trans hMax1
        have hAuth2 : acctMktInsuranceAuth m2 = acctMktInsuranceAuth m0 := hAuth12.trans hAuth1
        have hMaxFr1 := (hInv1.2 mKey m1 hM1).2.2.1
        have hLaw12 := w.core.mktInsStep mKey m1 m2 hM1 hM2 hMaxFr1
        have hNotSig1 : acctMktInsuranceAuth m1 ∉ signers := by rw [hAuth1]; exact hS.signer_not_mem hNoInsSig
        have hZero2 : acctMktMaxFrontBps m0 = 0 → acctMktInsuranceAuth m0 ≠ Pubkey.zero →
            (acctMktInsurance m0).toNat ≤ (acctMktInsurance m2).toNat := fun hM0z hAuthNZ =>
          Nat.le_trans (hZero1 hM0z hAuthNZ)
            (mktInsStepLaw_maxFrontZero_cash_mono hLaw12 hLiveM1 hLiveM2 (hMax1.trans hM0z)
              hNotSig1 (Or.inr (by rw [hAuth1]; exact hAuthNZ)))
        have hNonRes2 :
            ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat ≤
                (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat ∧
              (((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
                  (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
                (acctMktInsurance m0).toNat * BPS_DEN.toNat →
                ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
                  (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
                (acctMktInsurance m2).toNat * BPS_DEN.toNat)) ∨
              ∃ cMid aMid,
                PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cMid ∧
                PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas cMid c2 ∧
                cMid.accts mKey = some aMid ∧ isLiveMktAcct df.percProgId aMid ∧
                acctMktStatus aMid = STATUS_RESOLVED := by
          rcases hNonRes1 with ⟨hComb1, hFlr1⟩ | ⟨cMid, aMid, h0M, hM1', hGetM, hLiveM, hResM⟩
          · by_cases hRes2 : acctMktStatus m2 = STATUS_RESOLVED
            · exact Or.inr ⟨c2, m2, ProgramAgaveTrace.step hTr1 hS, ProgramAgaveTrace.refl c2, hM2, hLiveM2, hRes2⟩
            · rcases hLaw12 hLiveM1 hLiveM2 with ⟨_, hSig1, _, _⟩ | ⟨hNonResLaw, _⟩
              · exact absurd hSig1 hNotSig1
              · obtain ⟨hSum12, hCashOrCap⟩ := hNonResLaw hRes2
                refine Or.inl ⟨Nat.le_trans hComb1 hSum12, fun hInit => ?_⟩
                rcases hCashOrCap with hI12 | ⟨hSumEq, hCap⟩
                · exact Nat.le_trans (hFlr1 hInit) (Nat.mul_le_mul_right BPS_DEN.toNat hI12)
                · have hBpsLe : (acctMktMaxFrontBps m0).toNat ≤ BPS_DEN.toNat := by
                    rw [← hMax1]; exact (hMaxFr1 hLiveM1).1
                  rw [hMax1] at hCap
                  have hSplit1 :
                      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
                        (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) +
                      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
                        (acctMktMaxFrontBps m0).toNat =
                      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) * BPS_DEN.toNat := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel hBpsLe]
                  have hSplit2 :
                      (acctMktInsurance m2).toNat * BPS_DEN.toNat +
                      (acctMktInsFronted m2).toNat * BPS_DEN.toNat =
                      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) * BPS_DEN.toNat := by
                    rw [← Nat.add_mul]
                  have hFlr2 :
                      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
                        (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
                      (acctMktInsurance m2).toNat * BPS_DEN.toNat := by omega
                  exact Nat.le_trans
                    (Nat.mul_le_mul_right _ (hSumEq ▸ hComb1)) hFlr2
          · exact Or.inr ⟨cMid, aMid, h0M, ProgramAgaveTrace.step hM1' hS, hGetM, hLiveM, hResM⟩
        exact Or.inl ⟨m2, hM2, hLiveM2, hMax2, hAuth2, hZero2, hNonRes2⟩
      · exact Or.inr ⟨m2, hM2, hCl2⟩
    · exact Or.inr (w.core.closedAbsorbing mKey m1 hM1 hCl1)

/-- Along any `MktResolvedTrace` (every step ends in `STATUS_RESOLVED`) where `insuranceAuth ≠ 0`
    never signs, liquid cash `I` NEVER decreases (`I_pre ≤ I_N`)! -/
theorem mkt_ins_cash_mono_on_resolvedTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {cPre cN : Chain} {mKey : Pubkey} {mPre : ChainAcct}
    (hResTr : MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey cPre cN)
    (hInvPre : ChainGlobalInv df cPre)
    (hAuthNZ : acctMktInsuranceAuth mPre ≠ Pubkey.zero)
    (hNoInsSig : UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth mPre))
    (hMPre : cPre.accts mKey = some mPre) (hLivePre : isLiveMktAcct df.percProgId mPre) :
    (∃ mN, cN.accts mKey = some mN ∧ isLiveMktAcct df.percProgId mN ∧
      acctMktMaxFrontBps mN = acctMktMaxFrontBps mPre ∧
      acctMktInsuranceAuth mN = acctMktInsuranceAuth mPre ∧
      (acctMktInsurance mPre).toNat ≤ (acctMktInsurance mN).toNat) ∨
    (∃ mN, cN.accts mKey = some mN ∧ isClosedAcct df.percProgId mN) := by
  induction hResTr with
  | refl => exact Or.inl ⟨mPre, hMPre, hLivePre, rfl, rfl, Nat.le_refl _⟩
  | @step c2 c3 signers hRes12 hS hSt3 ih =>
    have hInv2 := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hRes12.toAgaveTrace hInvPre
    rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
    rcases ih with ⟨m2, hM2, hLiveM2, hMax2, hAuth2, hILe2⟩ | ⟨m2, hM2, hCl2⟩
    · obtain ⟨m3, hM3, hLiveM3 | hCl3⟩ := w.liveMktStayOrClose mKey m2 hM2 hLiveM2
      · rcases mktBirthFrozen_preserves_fields (w.core.mktBirthFrozen mKey m2 m3 hM2 hM3 hLiveM2 hLiveM3) with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMax23, hAuth23⟩
        have hLaw23 := w.core.mktInsStep mKey m2 m3 hM2 hM3 (hInv2.2 mKey m2 hM2).2.2.1
        have hNotSig2 : acctMktInsuranceAuth m2 ∉ signers := by rw [hAuth2]; exact hS.signer_not_mem hNoInsSig
        rcases hLaw23 hLiveM2 hLiveM3 with ⟨_, hSig2, _, _⟩ | ⟨_, hResLaw⟩
        · exact absurd hSig2 hNotSig2
        · have hI23 := hResLaw (hSt3 m3 hM3 hLiveM3) (by rw [hAuth2]; exact hAuthNZ)
          exact Or.inl ⟨m3, hM3, hLiveM3, hMax23.trans hMax2, hAuth23.trans hAuth2, Nat.le_trans hILe2 hI23⟩
      · exact Or.inr ⟨m3, hM3, hCl3⟩
    · exact Or.inr (w.core.closedAbsorbing mKey m2 hM2 hCl2)

/-- **Core Insurance Cash Floor Through `ResolveMarket` & `ClaimResolved`
    (`mkt_ins_cash_floor_through_resolved`)**:
    Composes ANY non-resolved prefix `c0 →* cPre` (`MktNeverResolvedOnTrace`) with ANY resolved
    suffix `cPre →* cN` (`MktResolvedTrace`) to prove `(I₀ + F₀) * (BPS_DEN - maxFrontBps) ≤ Iₙ * BPS_DEN`
    holds **through bankruptcy, `ResolveMarket`, and `ClaimResolved`** whenever `insuranceAuth ≠ 0`
    does not sign! -/
theorem mkt_ins_cash_floor_through_resolved
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cPre cN : Chain} {mKey : Pubkey} {m0 mN : ChainAcct}
    (hTr1 : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cPre)
    (hNoRes1 : MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 cPre)
    (hResTr : MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey cPre cN)
    (hInv0 : ChainGlobalInv df c0)
    (hAuthNZ : acctMktInsuranceAuth m0 ≠ Pubkey.zero)
    (hNoInsSig : UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth m0))
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct df.percProgId m0)
    (hMN : cN.accts mKey = some mN) (hLiveMN : isLiveMktAcct df.percProgId mN)
    (hInitFloor : ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
        (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
      (acctMktInsurance m0).toNat * BPS_DEN.toNat) :
    acctMktMaxFrontBps mN = acctMktMaxFrontBps m0 ∧
    acctMktInsuranceAuth mN = acctMktInsuranceAuth m0 ∧
    ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
      (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
    (acctMktInsurance mN).toNat * BPS_DEN.toNat := by
  rcases fold_mkt_ins_floor_or_closed hDisp hAvoid hTr1 hInv0 hNoInsSig hM0 hLiveM0 with
    ⟨mPre, hMPre, hLivePre, hMaxPre, hAuthPre, _, hNR⟩ | ⟨mPre, hMPre, hClPre⟩
  · rcases hNR with ⟨_, hFlrPre⟩ | ⟨cMid, aMid, h0M, hMPre', hGetM, hLiveM, hResM⟩
    · have hInvPre := PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hTr1 hInv0
      rcases mkt_ins_cash_mono_on_resolvedTrace hDisp hAvoid hResTr hInvPre
          (by rw [hAuthPre]; exact hAuthNZ) (by rw [hAuthPre]; exact hNoInsSig) hMPre hLivePre with
        ⟨mN', hMN', _, hMaxN, hAuthN, hILe⟩ | ⟨mN', hMN', hClN⟩
      · rw [hMN] at hMN'; cases hMN'
        exact ⟨hMaxN.trans hMaxPre, hAuthN.trans hAuthPre,
          Nat.le_trans (hFlrPre hInitFloor) (Nat.mul_le_mul_right BPS_DEN.toNat hILe)⟩
      · rw [hMN] at hMN'; cases hMN'
        exact absurd hClN (isLiveMktAcct_not_closed hLiveMN)
    · exact absurd hResM (hNoRes1 cMid aMid h0M hMPre' hGetM hLiveM)
  · obtain ⟨mN', hMN', hClN⟩ := closed_absorbing_over_trace hDisp hAvoid hResTr.toAgaveTrace hMPre hClPre
    rw [hMN] at hMN'; cases hMN'
    exact absurd hClN (isLiveMktAcct_not_closed hLiveMN)

/-! ===========================================================================
    SECTION 4: ALL 13 PLAIN-ENGLISH USER PRODUCT-ACTION HEADLINE THEOREMS (P1–P12)
    =========================================================================== -/

/-! #### 1. Deposit / Custody (P7 Solvency + Prize 3 Idle Protection) -/

/-- **PROMISE 1 — Deposit & Vault Custody (`deposit_credited_and_vault_solvent`)**:
    1. Global 4-bucket vault solvency (`C + I + R + F = V ≤ vaultTok.splAmount`) holds at every
       reachable state of ANY `PercolatorAgaveTrace`.
    2. Any idle non-signing user (`matcherCtx = 0`, all 8 legs inactive) retains a live portfolio
       with identical `owner`/`dex`/`matcherCtx = 0`, all 8 legs inactive, and non-decreasing
       deposited capital (`cap₀ ≤ capₙ`). -/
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
  exact trace_preserves_inv
    (Inv := fun c => ∃ a, c.accts pKey = some a ∧ isLivePflAcct df.percProgId a ∧
      acctPflOwner a = u ∧ acctPflDex a = df.dexKey ∧ acctPflMatcherCtx a = Pubkey.zero ∧
      (acctPflCapital a0).toNat ≤ (acctPflCapital a).toNat ∧
      (∀ i < MAX_LEGS.toNat, acctLegActive a i = 0))
    (fun c1 c2 signers ⟨a1, h1, hLive1, hOwn1, hDex1, hMc1, hCapLe1, hNoLegs1⟩ hS => by
      rcases PercolatorAgaveStep.stepSummary hDisp hAvoid hS with ⟨w⟩
      have hNoSig : u ∉ signers := hS.signer_not_mem hU
      obtain ⟨ev, hValid⟩ := w.core.pflBoundedEvent u pKey ⟨a1, h1, hLive1, hDex1, hOwn1⟩
      have hMcChain1 : chainPflMatcherCtx c1 pKey = Pubkey.zero := by
        unfold chainPflMatcherCtx Chain.acctOrEmpty; rw [h1]; exact hMc1
      have hLegsChain1 : ∀ i < MAX_LEGS.toNat, chainLegActive c1 pKey i = 0 := fun i hi => by
        unfold chainLegActive Chain.acctOrEmpty; rw [h1]; exact hNoLegs1 i hi
      have ⟨hCap12, hLegs2⟩ :=
        boundedEvent_idle_nonSigner_capital_mono hNoSig hMcChain1 hLegsChain1 hValid
      obtain ⟨a2, h2, hLive2, hOwn2, hDex2, hMc2⟩ :=
        w.core.pflOwnerGated pKey a1 h1 hLive1 (by rw [hOwn1]; exact hNoSig)
      have hCap12' : (acctPflCapital a1).toNat ≤ (acctPflCapital a2).toNat := by
        unfold chainPflCapital Chain.acctOrEmpty at hCap12; rw [h1, h2] at hCap12; exact hCap12
      have hLegs2' : ∀ i < MAX_LEGS.toNat, acctLegActive a2 i = 0 := fun i hi => by
        have h := hLegs2 i hi; unfold chainLegActive Chain.acctOrEmpty at h; rw [h2] at h; exact h
      exact ⟨a2, h2, hLive2, hOwn2.trans hOwn1, hDex2.trans hDex1, hMc2.trans hMc1,
        Nat.le_trans hCapLe1 hCap12', hLegs2'⟩)
    ⟨a0, h0, hLive0, hOwn0, hDex0, hMc0, Nat.le_refl _, hNoLegs0⟩ hTr

/-! #### 2. Withdraw (P7 Single-Tx Liveness + T2 Outflow Authorization) -/

/-- **PROMISE 2 — Withdraw Above Initial Margin in One Transaction (`withdraw_above_im_in_one_tx`)**. -/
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

/-! #### 3. Trade Authorization & Item 2 Bounded Trades (P10) -/

/-- Classification of every legitimate non-signer event on a portfolio `pKey` (upgraded for Item 2
    multi-leg `.matcherTrade legs isTaker` capital lower bounds and Item 1 byte-linked `SettleRecord`s). -/
def NonSignerStepAllowed (df : DeploymentFacts) (pKey : Pubkey) (e : PortfolioLedgerEntry) : Prop :=
  match e.event with
  | .noop => True
  | .deposit _ => True
  | .matcherTrade legs isTaker =>
      isTaker = false ∧ legs ≠ [] ∧ legs.length ≤ MAX_LEGS.toNat ∧
      chainPflMatcherCtx e.cBefore pKey ≠ Pubkey.zero ∧
      ∃ a1 a2, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
        (∀ l ∈ legs, l.valid df e.cBefore a1) ∧
        acctPflTotalCap a1 ≤ acctPflTotalCap a2 +
          listSum (legs.map (·.settleLoss)) +
          listSum (legs.map (·.fee)) +
          listSum (legs.map (·.spreadPaid))
  | .liquidation mktKey _ rec liq =>
      rec.mktKey = mktKey ∧ rec.valid ∧ rec.linkedToChain df.percProgId e.cBefore ∧ liq.valid
  | .refreshLeg mktKey _ rec _ =>
      rec.mktKey = mktKey ∧ rec.valid ∧ rec.linkedToChain df.percProgId e.cBefore
  | .clearDeadLeg mktKey _ rec _ =>
      rec.mktKey = mktKey ∧ rec.valid ∧ rec.linkedToChain df.percProgId e.cBefore
  | .forceClosePair mktKey _ rec _ windDownSlot exitWindow =>
      rec.mktKey = mktKey ∧ rec.valid ∧ rec.linkedToChain df.percProgId e.cBefore ∧
      windDownSlot + exitWindow ≤ e.cBefore.slot.toNat
  | .claimResolved _ _ posPnl resNum resDen payout =>
      payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen)
  | .withdraw _ => False
  | .signedTrade _ _ _ _ _ _ _ _ => False
  | .closedFlat => False

/-- **PROMISE 3 — Trade & Portfolio Authority (`only_you_or_your_opted_in_matcher_can_trade`)**:
    Without user `u`'s signature across ANY `PercolatorAgaveTrace c0 cN`:
    1. `u`'s portfolio stays live with permanently unchanged `owner`, `dex`, and `matcherCtx`.
    2. Every single step in `u`'s exact `BoundedLedgerChain` satisfies `NonSignerStepAllowed df pKey e`:
       NO withdrawal, NO `.signedTrade`, NO taker `.matcherTrade`, and NO closure can execute;
       every LP `.matcherTrade` requires `matcherCtx ≠ 0`, byte-linked `MatcherTradeLeg.valid`,
       and exact capital lower bound `totalCap₁ ≤ totalCap₂ + ΣsettleLoss + Σfee + ΣspreadPaid`! -/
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
      ∀ e ∈ entries, NonSignerStepAllowed df pKey e) := by
  obtain ⟨aN, hN, hLiveN, hOwnN, hDexN, hMcN⟩ :=
    pfl_ownerGated_over_trace hDisp hAvoid hTr hU h0 hLive0 hDex0 hOwn0
  obtain ⟨entries, hChain, hNoSigs⟩ :=
    fold_boundedLedgerChain_of_active hDisp hAvoid hTr
      ⟨a0, h0, hLive0, hDex0, hOwn0⟩ ⟨aN, hN, hLiveN, hDexN, hOwnN⟩
  refine ⟨⟨aN, hN, hLiveN, hOwnN, hDexN, hMcN⟩, entries, hChain, fun e he => ?_⟩
  have ⟨hVal, hNC⟩ := hChain.all_valid e he
  have hNoSig := hNoSigs hU e he
  unfold NonSignerStepAllowed
  cases hEv : e.event with
  | noop => trivial
  | deposit _ => trivial
  | withdraw _ => rw [hEv] at hVal; exact absurd hVal.1 hNoSig
  | refreshLeg _ _ _ _ =>
    rw [hEv] at hVal
    rcases hVal with ⟨_, _, hMktEq, _, hRecV, hLink, _⟩
    exact ⟨hMktEq, hRecV, hLink⟩
  | signedTrade _ _ _ _ _ _ _ _ => rw [hEv] at hVal; exact absurd hVal.1 hNoSig
  | matcherTrade legs isTaker =>
    rw [hEv] at hVal
    rcases hVal with ⟨hNe, hLen, a1, a2, h1, h2, _, _, _, _, hTak, hLp, hLegsV, hCapLo⟩
    cases isTaker
    · refine ⟨rfl, hNe, hLen, ?_, a1, a2, h1, h2, hLegsV, hCapLo⟩
      unfold chainPflMatcherCtx Chain.acctOrEmpty; rw [h1]; exact hLp rfl
    · exact absurd (hTak rfl) hNoSig
  | liquidation _ _ _ _ =>
    rw [hEv] at hVal
    rcases hVal with ⟨_, _, hMktEq, _, hRecV, hLink, hLiqV, _⟩
    exact ⟨hMktEq, hRecV, hLink, hLiqV⟩
  | clearDeadLeg _ _ _ _ =>
    rw [hEv] at hVal
    rcases hVal with ⟨_, _, hMktEq, _, hRecV, hLink, _⟩
    exact ⟨hMktEq, hRecV, hLink⟩
  | forceClosePair _ _ _ _ _ _ =>
    rw [hEv] at hVal
    rcases hVal with ⟨_, _, hMktEq, _, hRecV, hLink, hSlot, _⟩
    exact ⟨hMktEq, hRecV, hLink, hSlot⟩
  | claimResolved _ _ _ _ _ _ =>
    rw [hEv] at hVal; exact hVal.2.1
  | closedFlat => exact absurd hEv hNC

/-! #### 4. Trade Fees & Built-In Funding Bounds (P5 / S2) -/

/-- **PROMISE 4 — Trade Fee & Funding Rate Bounds (`trade_fee_and_funding_bounded`)**. -/
theorem trade_fee_and_funding_bounded
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct df.percProgId a0)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct df.percProgId aN) :
    (acctMktTradeFeeBps aN = acctMktTradeFeeBps a0 ∧
     acctMktFundingCfg aN = acctMktFundingCfg a0 ∧
     acctMktRewardRecipient aN = acctMktRewardRecipient a0) ∧
    (∀ (dData mData totalFee : UInt64) (s s' : SvmState),
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 →
      mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      Program.creditTradeFee dData mData totalFee s = .ok () s' →
      s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat =
        (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat +
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat +
        (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat +
        (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (∀ (fundingCfg tradeFeeBps maxMoveBps : UInt64) (s s' : SvmState),
      Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps s = .ok () s' →
      s' = s ∧
      (fundingCfg ≠ 0 →
        let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
        let decaySlots := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
        let feeBudget  := tradeFeeBps.toNat * SLOTS_PER_8H.toNat
        0 < tradeFeeBps.toNat ∧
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
  refine ⟨⟨hFrz.2.2.2.2.2.2.2.2.2.1,
           hFrz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hFrz.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro dData mData totalFee s s' hDexOk hMktOk hDisj hOk
    have hSpec := T10.compiled_creditTradeFee_all_to_rewards_and_conservation
      dData mData totalFee s s' hDexOk hMktOk hDisj hOk
    exact ⟨hSpec.1, hSpec.2.2.1, hSpec.2.2.2.2.2.2.2⟩
  · intro fundingCfg tradeFeeBps maxMoveBps s s' hOk
    have hSpec := T5.checkFundingCfg_ok_spec fundingCfg tradeFeeBps maxMoveBps s s' hOk
    refine ⟨hSpec.1, fun hnz => ?_⟩
    have h := hSpec.2 hnz
    exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  · intro fundingCfg premBiased oldPrice remBudget dt fSign fundE6 nextPrem s s' hSp hOk
    have hSpec := KernelSpecs.kernel_computeBuiltInFunding_spec
      fundingCfg premBiased oldPrice remBudget dt fSign fundE6 nextPrem s s' hSp hOk
    exact ⟨hSpec.2.2.1, hSpec.2.2.2⟩

/-! #### 5. Price Speed Limit & Position Survival (P3 + T7 K=4 + Item 1 Trace `OracleMarkClamped`) -/

/-- **PROMISE 5 — Mark-Price Speed Limit & Position Survival (`price_speed_limit_and_survival`)**:
    Upgraded with Audit Item 1 trace-wide `OracleMarkClamped` (`TraceLedger (OracleClampedStep df)`),
    proving EVERY atomic step's `|ΔmarkPrice|`, `|ΔkLong|`, and `|ΔkShort|` across the entire
    trace is tied directly to `effOracleMaxMoveBps` (and 1-update-per-slot rate limit)! -/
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
    (∃ steps : List ChainStepPair,
      TraceLedger (OracleClampedStep df) c0 cN steps ∧
      ∀ p ∈ steps, OracleMarkClamped df.percProgId p.cBefore p.cAfter) ∧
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
           hFrz.2.2.2.2.2.2.1, hFrz.2.2.2.2.2.2.2.1⟩,
    trace_oracleMarkClamped hDisp hAvoid hTr, ?_, ?_, ?_⟩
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

/-! #### 6. Cross-Market Rug Isolation (TRUE P1 + Item 1 Byte Linkage — NO `hNoMktB`!) -/

/-- **PROMISE 6 — Cross-Market Rug Isolation (`cross_market_rug_isolation`, TRUE P1)**:
    Over **ANY** `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0` (NO `hNoMktB`!),
    with every `SettleRecord` in `L` byte-linked to its pre-state `Chain` (`L.linkedOk`):
    1. `sumShortfallB ≤ Σ (r.loss - r.posPnl - r.lockedMm)` (shared `freeCap` and other markets `R`
       never appear!).
    2. Zero-contagion corollary: if `deficitMode_0 = 0` and every `B` settlement has
       `r.loss ≤ r.posPnl + r.lockedMm`, then `sumShortfallB = 0`, `adlTriggered = false` on every
       step, `deficitMode_N = 0`, `oiL = rL`, `oiS = rS`, and `adlL = adlS = ADL_ONE`!
    3. Per-step cross-market byte isolation. -/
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
        (fun r hr => (L.recordsOk r hr).2.1.2.2)
    refine ⟨L, Nat.le_trans L.shortfallLe hFwBound, ?_, ?_⟩
    · intro hDef0 hAllSafe
      have hFwZero : listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) = 0 := by
        apply listSum_eq_zero_of_all_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        have hS := hAllSafe r hr; omega
      have hRecShZero : listSum (L.settleRecords.map (·.shortfall)) = 0 := by omega
      have hEvShZero : listSum (L.events.map (·.shortfall)) = 0 := by
        have := L.shortfallLe; unfold MktTraceLedger.settleRecords at hRecShZero; omega
      have hEachRecZero : ∀ r ∈ L.settleRecords, r.shortfall = 0 := fun r hr =>
        all_zero_of_listSum_eq_zero _ hRecShZero r.shortfall (List.mem_map_of_mem hr)
      have hDefN : acctMktDeficitMode aN = 0 :=
        L.noDeficitIfNoShortfall a0 aN h0 hN hDef0 hEachRecZero
      have hNoBkN := (hInvN.2 B aN hN).1 hLiveN
      have ⟨hOiL, hOiS, hAdlL, hAdlS⟩ := hNoBkN.1 hDefN
      refine ⟨hEvShZero, fun e he => ?_, hDefN, hOiL, hOiS, hAdlL, hAdlS⟩
      have heSh0 : e.shortfall = 0 :=
        all_zero_of_listSum_eq_zero _ hEvShZero e.shortfall (List.mem_map_of_mem he)
      have heNoAdl : e.adlTriggered = false := by
        cases hTrig : e.adlTriggered with
        | false => rfl
        | true => have hPos := (L.eventsOk e he).2 hTrig; omega
      exact ⟨heSh0, heNoAdl⟩
    · intro c1 c2 signers w r hr hNeB hNotDirty
      exact w.core.settleCrossMktIso r hr B hNeB hNotDirty
  · rw [hN] at hN'; cases hN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveN)

/-! #### 7. Liquidation Trigger, Capped Fee & S1(a) Separation (P2) -/

/-- **PROMISE 7 — Liquidation Only Below MM with Capped Fee (`liquidation_only_below_mm_with_capped_fee`)**. -/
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
        rec.mktKey = mktKey ∧ rec.valid ∧ rec.linkedToChain df.percProgId e.cBefore ∧ liq.valid ∧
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
    rcases hVal with ⟨hSlot, _, hMktEq, _, hRecV, hLink, hLiqV, a1, a2, h1, h2, _, _, _, _, _, _, hOther, hCap⟩
    have hMode0 : liq.mode = 0 → 0 < liq.shortfall := fun hm0 => by
      rcases hLiqV.2.2.1 with hm1 | hPos
      · rw [hm0] at hm1; cases hm1
      · exact hPos
    exact ⟨hSlot, hMktEq, hRecV, hLink, hLiqV, hMode0, hLiqV.2.2.2.1, a1, a2, h1, h2, hOther, hCap⟩
  · intro input s s' hSpLo hSpHi hOk
    obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, slotIdx, mode, curSlot,
      shortfall, sClk, sSettle, hP, _, _, _, _, _, _, hMode, hClk, hSet, hLe1, hM0, hM1,
      hMD, hPD, hTok, hM, hV, hNe, hAct, _⟩ :=
      T2.op12_liquidate_outflow_authorized hSpLo hSpHi hOk
    exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, slotIdx, mode, curSlot,
      shortfall, sClk, sSettle, hP, hMode, hClk, hSet, hLe1, hM0, hM1, hAct, hMD, hPD, hTok, hM, hV, hNe⟩

/-! #### 8. Whole-Trace ADL, Fronting Write-Off Conservation & Item 5 1-ULP Per-User Bound (TRUE P4) -/

/-- **PROMISE 8 — Whole-Trace ADL Only on Own-Market Bankruptcy, Fronting Conservation &
    Per-User 1-ULP Scaling Bounds (`adl_only_on_own_market_bankruptcy_and_value_bounded`, TRUE P4)**:
    1. `ChainMktNoBankruptcyNoAdl`, `ChainMktAdlProRataInv`, `ChainMktMaxFrontValid`, AND
       **Item 5** `AdlScaleBound aN` hold at `cN` — giving every individual user leg with `rawB`
       the exact 1-ULP lower + upper bracket (`perUser_adl_chain_bounds`) relative to ideal pro-rata!
    2. **S1(a)**: every `MktValueEvent` on `B` with `e.adlTriggered = true` has `0 < e.shortfall`.
    3. **Exact pure-`Nat` value + fronting conservation identity**:
       `sumHaircutB + sumFrontWriteOffB + P⁺_N + R_0 + F_N + sumLossB = P⁺_0 + R_N + F_0 + sumDustB + sumGainB + sumShortfallB`.
    4. **Joint winner-haircut + fronting-write-off bound**: whenever `P⁺_0 = R_0 = F_0 = 0` and
       `sumGainB ≤ sumLossB`:
       `sumHaircutB + sumFrontWriteOffB + F_N ≤ R_N + sumDustB + sumShortfallB ≤ R_N + sumDustB + sumFirewallB`! -/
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
    ChainMktMaxFrontValid df.percProgId aN ∧
    AdlScaleBound aN ∧
    (∀ rawB : Nat,
      (0 < (acctMktRawBasisLong aN).toNat →
        let effL := mulDivNat rawB (acctMktAdlLong aN).toNat ADL_ONE.toNat
        let idealL := mulDivNat rawB (acctMktOiLong aN).toNat (acctMktRawBasisLong aN).toNat
        effL ≤ idealL ∧ idealL ≤ effL + rawB / ADL_ONE.toNat + 1) ∧
      (0 < (acctMktRawBasisShort aN).toNat →
        let effS := mulDivNat rawB (acctMktAdlShort aN).toNat ADL_ONE.toNat
        let idealS := mulDivNat rawB (acctMktOiShort aN).toNat (acctMktRawBasisShort aN).toNat
        effS ≤ idealS ∧ idealS ≤ effS + rawB / ADL_ONE.toNat + 1)) ∧
    ∃ L : MktTraceLedger df B c0 cN,
      let sumGainB := listSum (L.events.map (·.gain))
      let sumLossB := listSum (L.events.map (·.loss))
      let sumShortfallB := listSum (L.events.map (·.shortfall))
      let sumHaircutB := listSum (L.events.map (·.haircut))
      let sumFrontWriteOffB := listSum (L.events.map (·.frontWriteOff))
      let sumDustB := listSum (L.events.map (·.dust))
      let sumFirewallB := listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm))
      (∀ e ∈ L.events, e.adlTriggered = true → 0 < e.shortfall) ∧
      sumHaircutB + sumFrontWriteOffB + (acctMktTotalPosPnl aN).toNat +
        (acctMktRealizedPool a0).toNat + (acctMktInsFronted aN).toNat + sumLossB =
        (acctMktTotalPosPnl a0).toNat + (acctMktRealizedPool aN).toNat +
          (acctMktInsFronted a0).toNat + sumDustB + sumGainB + sumShortfallB ∧
      ((acctMktTotalPosPnl a0).toNat = 0 →
       (acctMktRealizedPool a0).toNat = 0 →
       (acctMktInsFronted a0).toNat = 0 →
       sumGainB ≤ sumLossB →
       sumHaircutB + sumFrontWriteOffB + (acctMktInsFronted aN).toNat ≤
         (acctMktRealizedPool aN).toNat + sumDustB + sumShortfallB ∧
       sumHaircutB + sumFrontWriteOffB + (acctMktInsFronted aN).toNat ≤
         (acctMktRealizedPool aN).toNat + sumDustB + sumFirewallB) := by
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have ⟨hNoBkN, hAdlN, hMaxFrN, _⟩ := hInvN.2 B aN hN
  have hScaleN : AdlScaleBound aN := adlScaleBound_of_invs hLiveN hNoBkN hAdlN
  rcases fold_mktTraceLedger_or_closed hDisp hAvoid hTr hInv0 h0 hLive0 hDex0 with
    ⟨aN', hN', _, _, ⟨L⟩⟩ | ⟨aN', hN', hCl⟩
  · rw [hN] at hN'; cases hN'
    have hId := L.valueIdentity a0 aN h0 hN
    have hFw : listSum (L.events.map (·.shortfall)) ≤
        listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) :=
      Nat.le_trans L.shortfallLe
        (listSum_map_le L.settleRecords (·.shortfall) (fun r => r.loss - r.posPnl - r.lockedMm)
          (fun r hr => (L.recordsOk r hr).2.1.2.2))
    refine ⟨hNoBkN, hAdlN, hMaxFrN, hScaleN, fun rawB => perUser_adl_chain_bounds hScaleN rawB,
      L, fun e he => (L.eventsOk e he).2, hId, fun hP0 hR0 hF0 hGL => ⟨by omega, by omega⟩⟩
  · rw [hN] at hN'; cases hN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveN)

/-- **P4 Whole-Trace `NoNonBankruptcyAdlDilution` (`no_non_bankruptcy_adl_dilution_trace`)**:
    Across **ANY** `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0` where market `B`
    remains live (`a0 → aN`), via `MktValueEvent.compose_valid` and the 5th conjunct of
    `MktValueEvent.valid`:
    1. Whenever total bankruptcy shortfall on `B` across the trace is `0`
       (`listSum (L.events.map (·.shortfall)) = 0`) — EVEN if `B` was ALREADY in `deficitMode ≠ 0`
       from an earlier bankruptcy! — neither `adlLong` nor `adlShort` can EVER decrease:
       `(acctMktAdlLong a0).toNat ≤ (acctMktAdlLong aN).toNat ∧ (acctMktAdlShort a0).toNat ≤ (acctMktAdlShort aN).toNat`.
    2. In particular, whenever every byte-linked `SettleRecord` on `B` has `r.loss ≤ r.posPnl + r.lockedMm`
       (or `r.shortfall = 0`), total shortfall is `0` and ADL scales are non-decreasing! -/
theorem no_non_bankruptcy_adl_dilution_trace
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
      (L.events.foldl MktValueEvent.compose (MktValueEvent.zero B)).valid a0 aN ∧
      (listSum (L.events.map (·.shortfall)) = 0 →
        (acctMktAdlLong a0).toNat ≤ (acctMktAdlLong aN).toNat ∧
        (acctMktAdlShort a0).toNat ≤ (acctMktAdlShort aN).toNat) ∧
      ((∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
        listSum (L.events.map (·.shortfall)) = 0 ∧
        (acctMktAdlLong a0).toNat ≤ (acctMktAdlLong aN).toNat ∧
        (acctMktAdlShort a0).toNat ≤ (acctMktAdlShort aN).toNat) := by
  have hScale0 : AdlScaleBound a0 := hInv0.mktAdlScaleBound h0 hLive0
  rcases fold_mktTraceLedger_or_closed hDisp hAvoid hTr hInv0 h0 hLive0 hDex0 with
    ⟨aN', hN', _, _, ⟨L⟩⟩ | ⟨aN', hN', hCl⟩
  · rw [hN] at hN'; cases hN'
    have hFw : listSum (L.events.map (·.shortfall)) ≤
        listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) :=
      Nat.le_trans L.shortfallLe
        (listSum_map_le L.settleRecords (·.shortfall) (fun r => r.loss - r.posPnl - r.lockedMm)
          (fun r hr => (L.recordsOk r hr).2.1.2.2))
    refine ⟨L, L.composedValid a0 aN h0 hN,
      fun hSf0 => L.adlNoDilute h0 hN hScale0 hSf0, fun hAllSafe => ?_⟩
    have hFwZero : listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm)) = 0 := by
      apply listSum_eq_zero_of_all_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hS := hAllSafe r hr; omega
    have hSf0 : listSum (L.events.map (·.shortfall)) = 0 := by omega
    exact ⟨hSf0, L.adlNoDilute h0 hN hScale0 hSf0⟩
  · rw [hN] at hN'; cases hN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveN)

/-! #### 9. Pro-Rata Winnings & No Queue-Jumping (P9) -/

/-- **PROMISE 9 — Winnings Paid Pro-Rata with No Queue-Jumping (`winnings_paid_prorata_no_queue_jumping`)**. -/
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
    (∀ (dData mData fData posPnl curSlot ret : UInt64) (forceHaircut : Bool) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData → KernelSpecs.PflPtrValid fData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size →
      KernelSpecs.StackRoom s 8 →
      Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut s = .ok ret s' →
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
  · intro dData mData fData posPnl curSlot ret forceHaircut s s' hd hm hf hDM hDF hMF hSp hOk hDef hOpen
    have hSpec := KernelSpecs.kernel_realizeWinnerPnl_spec
      dData mData fData posPnl curSlot ret forceHaircut s s' hd hm hf hDM hDF hMF hSp hOk
    have hEsc := hSpec.2.2.2.2.2.2.2.2.1 hDef hOpen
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
      exact mulDivNat_le_of_mul_le (by omega) (Nat.mul_le_mul_left posPnl hLe)

/-! #### 10. Bounded Outage Exit (P8) -/

/-- **PROMISE 10 — Bounded Outage Exit (`outage_exit_bounded_slots_and_txs`)**. -/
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

/-! #### 11. Core Insurance Custody, Standalone `InsuranceModule` LP Cash Floor (`T11`), AMM Edge & Rewards (P11) -/

/-- **PROMISE 11 — Core Insurance Custody, Unconditional Worst-Case Insurance LP Cash Floor (`T11`),
    AMM Edge & Reward Auction Bounds (`lp_no_dilution_or_self_trade_drain`)**:
    1. **Core DEX custody & cash floor on ANY market (`maxFrontBps = 0` OR `maxFrontBps > 0`)** when
       `acctMktInsuranceAuth m0` never signs (`UserNeverSigns`):
       - `maxFrontBps` & `insuranceAuth` are birth-frozen; `ChainMktMaxFrontValid` holds at `cN`,
       - **Zero-loss cash specialization (`maxFrontBps = 0`, `insuranceAuth ≠ 0`)**:
         `I₀ ≤ Iₙ` holds UNCONDITIONALLY across ALL traces (even across `STATUS_RESOLVED` / `STATUS_TOMBSTONED`!),
       - **Non-resolved trace (`MktNeverResolvedOnTrace`)**:
         combined `I₀ + F₀ ≤ Iₙ + Fₙ` AND Core cash floor
         `(I₀ + F₀) * (BPS_DEN - maxFrontBps) ≤ Iₙ * BPS_DEN` (whenever initial cash obeys the floor),
       - **Through `ResolveMarket` & `ClaimResolved` (`MktNeverResolvedOnTrace` + `MktResolvedTrace`)**:
         `(I₀ + F₀) * (BPS_DEN - maxFrontBps) ≤ Iₙ * BPS_DEN` holds through bankruptcy + resolution!
    2. **Standalone `InsuranceModule` (`T11`) LP protection & unconditional worst-case cash floor**:
       - `T11.deposit_at_combined_nav_preserves_both`, `T11.withdraw_cash_only_preserves_both`,
         `T11.deposit_withdraw_no_roundtrip_profit`, and `T11.insurance_lp_unconditional_cash_floor`
         proving LPs are NEVER locked while `insFronted > 0`, can withdraw cash-only pro-rata up to
         unencumbered `I`, and every staying LP's cash value is unconditionally `≥ (1 - maxFrontBps/10_000)`
         of starting NAV across arbitrary deposits, panic withdrawals, fronting, repayments, and `resolveSweep`!
    3. Share-pool anti-inflation (`T6`), AMM full-edge (`T7T8`), and reward batch solvency (`T9`). -/
theorem lp_no_dilution_or_self_trade_drain
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mKey : Pubkey} {m0 mN : ChainAcct}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hNoInsSig : UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth m0))
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct df.percProgId m0)
    (hMN : cN.accts mKey = some mN) (hLiveMN : isLiveMktAcct df.percProgId mN) :
    -- 1. Core DEX insurance custody & cash floor
    (acctMktMaxFrontBps mN = acctMktMaxFrontBps m0 ∧
     acctMktInsuranceAuth mN = acctMktInsuranceAuth m0 ∧
     ChainMktMaxFrontValid df.percProgId mN ∧
     (acctMktMaxFrontBps m0 = 0 → acctMktInsuranceAuth m0 ≠ Pubkey.zero →
       (acctMktInsurance m0).toNat ≤ (acctMktInsurance mN).toNat) ∧
     (MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 cN →
       (acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat ≤
         (acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat ∧
       (((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
           (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
         (acctMktInsurance m0).toNat * BPS_DEN.toNat →
         ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
           (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
         (acctMktInsurance mN).toNat * BPS_DEN.toNat)) ∧
     (∀ cPre,
       PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cPre →
       MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 cPre →
       MktResolvedTrace df tcb allowedSigners allowedInboundPdas mKey cPre cN →
       acctMktInsuranceAuth m0 ≠ Pubkey.zero →
       ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
           (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
         (acctMktInsurance m0).toNat * BPS_DEN.toNat →
       ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
           (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
         (acctMktInsurance mN).toNat * BPS_DEN.toNat)) ∧
    -- 2. Standalone `InsuranceModule` (`T11`) LP protection & unconditional worst-case cash floor
    (∀ I F S amt : Nat, 0 < I + F → 0 < S →
      let minted := (amt * S) / (I + F)
      (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S) ∧
    (∀ I F S b : Nat, 0 < S → b ≤ S →
      let payout := (b * I) / S
      payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧
      (I + F) * (S - b) ≤ (I - payout + F) * S ∧
      (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S)) ∧
    (∀ I F S amt : Nat, 0 < I + F → 0 < S →
      let minted := (amt * S) / (I + F)
      (minted * (I + amt)) / (S + minted) ≤ amt) ∧
    (∀ {maxFrontBps I₀ F₀ S₀ Iₙ Fₙ Sₙ : Nat} {resₙ : Bool},
      maxFrontBps ≤ 10_000 → 0 < S₀ →
      (I₀ + F₀) * (10_000 - maxFrontBps) ≤ I₀ * 10_000 →
      T11.InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) (Iₙ, Fₙ, Sₙ, resₙ) →
      0 < Sₙ ∧
      (resₙ = false → (I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀) ∧
      (I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀ ∧
      (∀ sh : Nat, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ) ∧
      (maxFrontBps = 0 → I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh : Nat, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ)) ∧
    -- 3. `T6` Vault share math, `T7T8` AMM full-edge, and `T9` Reward auction bounds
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
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have hMaxFrN := (hInvN.2 mKey mN hMN).2.2.1
  rcases fold_mkt_ins_floor_or_closed hDisp hAvoid hTr hInv0 hNoInsSig hM0 hLiveM0 with
    ⟨mN', hMN', _, hMaxEq, hAuthEq, hZero0N, hNonRes0N⟩ | ⟨mN', hMN', hCl⟩
  · rw [hMN] at hMN'; cases hMN'
    have hNRFull : MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mKey c0 cN →
        (acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat ≤
          (acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat ∧
        (((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
            (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
          (acctMktInsurance m0).toNat * BPS_DEN.toNat →
          ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) *
            (BPS_DEN.toNat - (acctMktMaxFrontBps m0).toNat) ≤
          (acctMktInsurance mN).toNat * BPS_DEN.toNat) := fun hNoRes => by
      rcases hNonRes0N with hOk | ⟨cMid, aMid, h0M, hMN'', hGetM, hLiveM, hResM⟩
      · exact hOk
      · exact absurd hResM (hNoRes cMid aMid h0M hMN'' hGetM hLiveM)
    refine ⟨⟨hMaxEq, hAuthEq, hMaxFrN, hZero0N, hNRFull,
        fun cPre hTr1 hNoRes1 hResTr hAuthNZ hInit =>
          (mkt_ins_cash_floor_through_resolved hDisp hAvoid hTr1 hNoRes1 hResTr
            hInv0 hAuthNZ hNoInsSig hM0 hLiveM0 hMN hLiveMN hInit).2.2⟩,
      fun I F S amt hNav hS => T11.deposit_at_combined_nav_preserves_both I F S amt hNav hS,
      fun I F S b hS hLe => T11.withdraw_cash_only_preserves_both I F S b hS hLe,
      fun I F S amt hNav hS => T11.deposit_withdraw_no_roundtrip_profit I F S amt hNav hS,
      fun hBps hS0 hInit hT => T11.insurance_lp_unconditional_cash_floor hBps hS0 hInit hT,
      fun amt totSh nav hT hN => T6.lp_roundtrip_no_profit amt totSh nav hT hN,
      fun don amt dead hD => let h := T6.first_deposit_locks_donation don amt dead hD; ⟨h.1, h.2.1⟩,
      fun markP feedP confPad edgeBps markHi ask hQ =>
        let h := T7T8.amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hQ; ⟨h.2.1, h.1.symm⟩,
      fun markP feedP confPad edgeBps markLo bid hQ =>
        let h := T7T8.amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hQ; ⟨h.2.2.2.2.1, h.2.2.2.1⟩,
      fun Q Bvirt bids b hv =>
        let h := T9.reward_module_batch_solvency_and_auction_bound Q Bvirt bids b hv; ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · rw [hMN] at hMN'; cases hMN'
    exact absurd hCl (isLiveMktAcct_not_closed hLiveMN)

/-! #### 12. Frozen Market Rules & Zero Admin Backdoors (P6) -/

/-- **PROMISE 12 — Frozen Market Rules & No Admin (`market_rules_frozen_no_admin`)**. -/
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

/-! #### 13. Exact & Bounded Account Balance Ledger (P12 + Item 2 Trade Bounds + Item 1 Byte Links) -/

/-- **PROMISE 13 — Exact & Bounded Account Balance Ledger (`account_balance_ledger_exact_and_bounded`)**:
    Upgraded with Audit Item 2 explicit trade capital lower bounds on EVERY `.signedTrade` and
    `.matcherTrade` entry (`totalCap p1 ≤ totalCap p2 + settleLoss + fee + spreadPaid`, linked to
    `markPrice`, `tradeFeeBps`, `maxMoveBps`, and `acctPflMktLossSum`)! -/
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
        traceNetDelta pKey entries ∧
      (∀ e ∈ entries, ∀ mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv,
        e.event = .signedTrade mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv →
        u ∈ e.signers ∧
        ∃ a1 a2 m1, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
          e.cBefore.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
          fee ≤ maxTradeFeeNat mode qty (acctMktMarkPrice m1).toNat (acctMktTradeFeeBps m1).toNat ∧
          spreadPaid ≤ maxTradeSpreadNat mode qty execPrice (acctMktMarkPrice m1).toNat ∧
          acctPflTotalCap a1 ≤ acctPflTotalCap a2 + settleLoss + fee + spreadPaid ∧
          ((mode ≠ 4 ∨ PflLegsClean a1) → settleLoss ≤ acctPflMktLossSum m1 a1)) ∧
      (∀ e ∈ entries, ∀ legs isTaker,
        e.event = .matcherTrade legs isTaker →
        ∃ a1 a2, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
          (∀ l ∈ legs, l.valid df e.cBefore a1) ∧
          acctPflTotalCap a1 ≤ acctPflTotalCap a2 +
            listSum (legs.map (·.settleLoss)) +
            listSum (legs.map (·.fee)) +
            listSum (legs.map (·.spreadPaid))) := by
  obtain ⟨entries, hChain, _⟩ := fold_boundedLedgerChain_of_active hDisp hAvoid hTr hAct0 hActN
  refine ⟨entries, hChain, hChain.telescopes, ?_, ?_⟩
  · intro e he mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv hEv
    have ⟨hVal, _⟩ := hChain.all_valid e he
    rw [hEv] at hVal
    rcases hVal with ⟨hSig, _, _, a1, a2, h1, h2, _, _, _, _, m1, hm1, hLiveM1, _, hFee, hSpP, _, _, hCap, hLoss⟩
    exact ⟨hSig, a1, a2, m1, h1, h2, hm1, hLiveM1, hFee, hSpP, hCap, hLoss⟩
  · intro e he legs isTaker hEv
    have ⟨hVal, _⟩ := hChain.all_valid e he
    rw [hEv] at hVal
    rcases hVal with ⟨_, _, a1, a2, h1, h2, _, _, _, _, _, _, hLegsV, hCap⟩
    exact ⟨a1, a2, h1, h2, hLegsV, hCap⟩

/-! ===========================================================================
    SECTION 5: TWO NEW HEADLINE CROSS-MARGIN + BOUNDED-FRONTING SCENARIO PROMISES
    =========================================================================== -/

/-- **HEADLINE SCENARIO 1 — Good Market Users & Insurance Immune to Bad/Rug Market Blowup
    (`good_market_users_and_insurance_immune_to_bad_market_blowup`)**:
    Over **ANY** `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0`, with a live
    Good Market `mG` (EVEN WITH `maxFrontBps_G > 0`!) and ANY Bad/Rug Market `mR ≠ mG` (which may
    share cross-margin portfolios with `mG`, wipe every user's shared `freeCap` to `$0`, go
    bankrupt, trigger ADL, or resolve — ZERO assumptions on `mR`, ZERO `hNoMktB`!):
    Assuming ONLY on Good Market `mG` itself that `mG` starts healthy (`deficitMode = 0`), stays
    live & non-resolved along the trace, and every byte-linked `SettleRecord` on `mG` is covered
    by its own `mG`-locked margin + `mG` positive PnL (`r.loss ≤ r.posPnl + r.lockedMm`):
    ALL FOUR guarantees hold simultaneously on `mG` at `cN`:
    1. **Global 4-Bucket Vault Solvency & Max-Front Config Validity**:
       `ChainDexConserved df cN` and `ChainMktMaxFrontValid df.percProgId aGN`.
    2. **Zero Deficit, Zero Shortfall, Zero ADL & Zero Bankruptcy Haircut on `mG`**:
       `acctMktDeficitMode aGN = 0`, `sumShortfall(mG) = 0`, `acctMktAdlLong aGN = ADL_ONE = acctMktAdlLong aG0`,
       `acctMktAdlShort aGN = ADL_ONE = acctMktAdlShort aG0`, `oi = rawBasis`,
       `∀ e ∈ L.events, e.shortfall = 0 ∧ e.adlTriggered = false`, AND whenever `P⁺₀ = R₀ = F₀ = 0`
       and `sumGain ≤ sumLoss`: `sumHaircut + sumFrontWriteOff + F_GN ≤ R_GN + sumDust`.
    3. **Core Insurance Custody & Cash Floor on `mG`**: whenever `acctMktInsuranceAuth aG0 ≠ Pubkey.zero`
       and `UserNeverSigns ... (acctMktInsuranceAuth aG0)`, `maxFrontBps` & `insuranceAuth` stay frozen,
       combined `I_G + F_G` is non-decreasing (`I_G0 + F_G0 ≤ I_GN + F_GN`), the Core cash floor
       `(I_G0 + F_G0) * (BPS_DEN - maxFrontBps_G) ≤ I_GN * BPS_DEN` holds (from clean `F_G0 = 0` or
       capped start), and `I_G0 ≤ I_GN` when `maxFrontBps_G = 0`.
    4. **Standalone `InsuranceModule` (`T11`) Unconditional Worst-Case LP Cash Floor**:
       exports `T11.insurance_lp_unconditional_cash_floor` (`(I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀`)! -/
theorem good_market_users_and_insurance_immune_to_bad_market_blowup
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain} {mG _mR : Pubkey} {aG0 aGN : ChainAcct}
    (_hMktNe : _mR ≠ mG)
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0)
    (hG0 : c0.accts mG = some aG0) (hLiveG0 : isLiveMktAcct df.percProgId aG0)
    (hDexG0 : acctMktDex aG0 = df.dexKey)
    (hHealthyG0 : acctMktDeficitMode aG0 = 0)
    (hGN : cN.accts mG = some aGN) (hLiveGN : isLiveMktAcct df.percProgId aGN)
    (hNoResG : MktNeverResolvedOnTrace df tcb allowedSigners allowedInboundPdas mG c0 cN) :
    ChainDexConserved df cN ∧
    ChainMktMaxFrontValid df.percProgId aGN ∧
    (∃ L : MktTraceLedger df mG c0 cN,
      (∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
        -- 1. Zero deficit & zero shortfall on `mG`
        acctMktDeficitMode aGN = 0 ∧
        listSum (L.events.map (·.shortfall)) = 0 ∧
        -- 2. Zero ADL & zero bankruptcy-induced haircut on `mG`
        (∀ e ∈ L.events, e.shortfall = 0 ∧ e.adlTriggered = false) ∧
        acctMktOiLong aGN = acctMktRawBasisLong aGN ∧
        acctMktOiShort aGN = acctMktRawBasisShort aGN ∧
        acctMktAdlLong aGN = ADL_ONE ∧
        acctMktAdlShort aGN = ADL_ONE ∧
        acctMktAdlLong aGN = acctMktAdlLong aG0 ∧
        acctMktAdlShort aGN = acctMktAdlShort aG0 ∧
        ((acctMktTotalPosPnl aG0).toNat = 0 →
         (acctMktRealizedPool aG0).toNat = 0 →
         (acctMktInsFronted aG0).toNat = 0 →
         listSum (L.events.map (·.gain)) ≤ listSum (L.events.map (·.loss)) →
         listSum (L.events.map (·.haircut)) + listSum (L.events.map (·.frontWriteOff)) +
           (acctMktInsFronted aGN).toNat ≤
           (acctMktRealizedPool aGN).toNat + listSum (L.events.map (·.dust)))) ∧
    -- 3. Core insurance custody & cash floor on `mG`
    (acctMktInsuranceAuth aG0 ≠ Pubkey.zero →
      UserNeverSigns tcb allowedSigners allowedInboundPdas (acctMktInsuranceAuth aG0) →
      acctMktMaxFrontBps aGN = acctMktMaxFrontBps aG0 ∧
      acctMktInsuranceAuth aGN = acctMktInsuranceAuth aG0 ∧
      (acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat ≤
        (acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat ∧
      (((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) *
          (BPS_DEN.toNat - (acctMktMaxFrontBps aG0).toNat) ≤
        (acctMktInsurance aG0).toNat * BPS_DEN.toNat →
        ((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) *
          (BPS_DEN.toNat - (acctMktMaxFrontBps aG0).toNat) ≤
        (acctMktInsurance aGN).toNat * BPS_DEN.toNat) ∧
      (acctMktInsFronted aG0 = 0 →
        ((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) *
          (BPS_DEN.toNat - (acctMktMaxFrontBps aG0).toNat) ≤
        (acctMktInsurance aGN).toNat * BPS_DEN.toNat) ∧
      (acctMktMaxFrontBps aG0 = 0 →
        (acctMktInsurance aG0).toNat ≤ (acctMktInsurance aGN).toNat)) ∧
    -- 4. Standalone `InsuranceModule` (`T11`) unconditional worst-case LP cash floor
    (∀ {maxFrontBps I₀ F₀ S₀ Iₙ Fₙ Sₙ : Nat} {resₙ : Bool},
      maxFrontBps ≤ 10_000 → 0 < S₀ →
      (I₀ + F₀) * (10_000 - maxFrontBps) ≤ I₀ * 10_000 →
      T11.InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) (Iₙ, Fₙ, Sₙ, resₙ) →
      0 < Sₙ ∧
      (resₙ = false → (I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀) ∧
      (I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀ ∧
      (∀ sh : Nat, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ) ∧
      (maxFrontBps = 0 → I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh : Nat, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ)) := by
  have hInvN := hTr.preserves_globalInv hDisp hAvoid hInv0
  have hNoBkG0 := ((hInv0.2 mG aG0 hG0).1 hLiveG0).1 hHealthyG0
  have hMaxFrGN := (hInvN.2 mG aGN hGN).2.2.1
  obtain ⟨L, _, hIso, _⟩ := cross_market_rug_isolation hDisp hAvoid hTr hInv0 hG0 hLiveG0 hDexG0 hGN hLiveGN
  refine ⟨hInvN.1, hMaxFrGN, ⟨L, fun hSafeG => ?_⟩, ?_,
    fun hBps hS0 hInit hT => T11.insurance_lp_unconditional_cash_floor hBps hS0 hInit hT⟩
  · have ⟨hSf0, hEv0, hDefN, hOiL, hOiS, hAdlL, hAdlS⟩ := hIso hHealthyG0 hSafeG
    have hValId := L.valueIdentity aG0 aGN hG0 hGN
    refine ⟨hDefN, hSf0, hEv0, hOiL, hOiS, hAdlL, hAdlS,
      hAdlL.trans hNoBkG0.2.2.1.symm, hAdlS.trans hNoBkG0.2.2.2.symm,
      fun hP0 hR0 hF0 hGL => by omega⟩
  · intro hAuthNZ hNoInsSig
    have hLp := (lp_no_dilution_or_self_trade_drain hDisp hAvoid hTr hInv0 hNoInsSig hG0 hLiveG0 hGN hLiveGN).1
    obtain ⟨hMaxEq, hAuthEq, _, hZero0N, hNR, _⟩ := hLp
    have ⟨hComb, hFlr⟩ := hNR hNoResG
    refine ⟨hMaxEq, hAuthEq, hComb, hFlr, fun hF0 => ?_, fun hMax0 => hZero0N hMax0 hAuthNZ⟩
    apply hFlr
    rw [hF0]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Helper: when `rPool + availIns ≥ totPnl` and `posPnl ≤ totPnl`, compiled `Program.realizeFrontedPnl`
    unconditionally returns `ret = 0` and credits exact `posPnl` into `fData.capital`! -/
private theorem realizeFrontedPnl_pays_full_of_avail
    (dData mData fData posPnl rPool totPnl availIns ret : UInt64) (s s' : SvmState)
    (hd : KernelSpecs.DexPtrValid dData) (hm : KernelSpecs.MktPtrValid mData) (hf : KernelSpecs.PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hAvail : totPnl.toNat ≤ rPool.toNat + availIns.toNat)
    (hLeTot : posPnl.toNat ≤ totPnl.toNat)
    (hok : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok ret s') :
    ret = 0 ∧
    (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
  have hSpec := KernelSpecs.kernel_realizeFrontedPnl_spec dData mData fData posPnl rPool totPnl availIns ret
    s s' hd hm hf hDM hDF hMF hok
  have hRet0 : ret = 0 := by
    unfold Program.realizeFrontedPnl at hok
    rcases KernelSpecs.bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totAvail, hAdd, hok⟩
    rw [checkedAdd64_ok_iff] at hAdd
    rcases hAdd with ⟨_, _, hTotAvNat, _⟩
    have hC1 : decide (totAvail ≥ totPnl) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
    have hC2 : decide (posPnl ≤ totPnl) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr hLeTot)
    simp only [hC1, hC2, Bool.and_self, ↓reduceIte] at hok
    rcases KernelSpecs.do_if2_jp_ok hok with ⟨_, _, hok⟩
    rcases KernelSpecs.do_if3_jp_ok hok with ⟨_, _, hok⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, _, _, hok⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, _, _, hok⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, _, _, hRet⟩
    exact ((pure_ok_iff _ _ _ _).mp hRet).1
  have hFCGe := hSpec.2.2.2.1
  have hPay := hSpec.2.2.2.2.1
  rw [hRet0] at hPay
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0, Nat.sub_zero] at hPay
  exact ⟨hRet0, by omega⟩

/-- **HEADLINE SCENARIO 2 — Fronted Profit Immediately Reusable Across Markets + Senior Repayment
    (`fronted_profit_reusable_across_markets`)**:
    Proves BOTH halves of bounded insurance fronting directly on compiled `Percolator.Program`:
    1. **Immediate 1-Step Fronting into Shared Cross-Margin `freeCap` (`Program.realizeWinnerPnl`)**:
       When an active, non-deficit, non-ramping, non-ADL'd market has `0 < maxFrontBps ≤ BPS_DEN`,
       `0 < posPnl ≤ totPnl`, `R < totPnl`, and `I` has fronting headroom
       (`(F + (totPnl - R)) * BPS_DEN ≤ (I + F) * maxFrontBps` and `totPnl - R ≤ I`),
       ANY successful `Program.realizeWinnerPnl dData mData fData posPnl curSlot false s = .ok ret s'`:
       - Immediately credits 100% of `posPnl` into `fData.capital` (`ret = 0 ∧ fC2 = fC1 + posPnl`,
         instantly reusable as shared cross-margin `freeCap` on any other market without refreshing losers!),
       - Preserves `I + F`, `dI + F`, `dC + dI + dR`, `SvmMktMaxFrontValid mData`, and the
         origination-cap disjunction (`I₁ ≤ I₂ ∨ F₂ * BPS_DEN ≤ (I₂ + F₂) * maxFrontBps`)!
    2. **Senior Repayment on Every Subsequent Loser Credit (`Program.creditMarketFromLoser`)**:
       Every `Program.creditMarketFromLoser dData mData capDeb s = .ok () s'` repays `insFronted`
       senior (`repay = min capDeb insFronted`) back into `Mkt.insurance` & `Dex.totalInsurance`
       before `Mkt.realizedPool` & `Dex.totalResidual`, preserving `I + F`, `dI + F`,
       `dI + dR = dI₀ + dR₀ + capDeb`, `I₁ ≤ I₂`, and `SvmMktMaxFrontValid mData`! -/
theorem fronted_profit_reusable_across_markets :
    (∀ (dData mData fData posPnl curSlot ret : UInt64) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData → KernelSpecs.PflPtrValid fData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size →
      KernelSpecs.StackRoom s 8 →
      let mR := (s.readU64 (mData + MktOff.realizedPool)).toNat
      let mP := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
      let mI := (s.readU64 (mData + MktOff.insurance)).toNat
      let mF := (s.readU64 (mData + MktOff.insFronted)).toNat
      let maxBps := (s.readU16 (mData + MktOff.maxFrontBps)).toNat
      let rampSlot := s.readU64 (mData + MktOff.lastRampSlot)
      0 < posPnl.toNat → posPnl.toNat ≤ mP → mR < mP →
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      s.readU8 (mData + MktOff.deficitMode) = 0 →
      s.readU64 (mData + MktOff.adlLong) = ADL_ONE →
      s.readU64 (mData + MktOff.adlShort) = ADL_ONE →
      (rampSlot = 0 ∨ curSlot < rampSlot ∨ RAMP_FRONT_COOLDOWN < curSlot - rampSlot) →
      0 < maxBps → maxBps ≤ BPS_DEN.toNat →
      mP - mR ≤ mI →
      (mF + (mP - mR)) * BPS_DEN.toNat ≤ (mI + mF) * maxBps →
      Program.realizeWinnerPnl dData mData fData posPnl curSlot false s = .ok ret s' →
      ret = 0 ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat = mI + mF ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat +
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat +
        (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (KernelSpecs.SvmMktMaxFrontValid mData s → KernelSpecs.SvmMktMaxFrontValid mData s') ∧
      (mI ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∨
        (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
          ((s'.readU64 (mData + MktOff.insurance)).toNat +
            (s'.readU64 (mData + MktOff.insFronted)).toNat) * maxBps)) ∧
    (∀ (dData mData capDeb : UInt64) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      Program.creditMarketFromLoser dData mData capDeb s = .ok () s' →
      let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
      let repay := min capDeb.toNat mF1
      (s'.readU64 (mData + MktOff.insFronted)).toNat + repay = mF1 ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + repay ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat =
        (s.readU64 (mData + MktOff.realizedPool)).toNat + (capDeb.toNat - repay) ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + mF1 ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat ∧
      (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∧
      (KernelSpecs.SvmMktMaxFrontValid mData s → KernelSpecs.SvmMktMaxFrontValid mData s')) := by
  constructor
  · intro dData mData fData posPnl curSlot ret s s' hd hm hf hDM hDF hMF hSp
    dsimp only
    intro hPosPnl hLeTot hRLtP hAct hDef0 hAdlL hAdlS hNotRamp hMaxPos hMaxLe hInsCov hHeadroom hOk
    have hSpec := KernelSpecs.kernel_realizeWinnerPnl_spec
      dData mData fData posPnl curSlot ret false s s' hd hm hf hDM hDF hMF hSp hOk
    -- Prove `ret = 0 ∧ fC2 = fC1 + posPnl` by stepping through the fronting branch of `realizeWinnerPnl`
    have hPaid : ret = 0 ∧
        (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
      unfold Program.realizeWinnerPnl at hOk
      have hPosNe0 : (posPnl == 0) = false := beq_false_of_ne (fun h => by rw [h] at hPosPnl; exact Nat.lt_irrefl 0 hPosPnl)
      simp only [hPosNe0, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hOk := KernelSpecs.bind_loadU8_ok hOk
      have hDefF : (s.readU8 (mData + MktOff.deficitMode) != 0) = false := by rw [hDef0]; rfl
      simp only [hDefF, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hOk
      have hNotGe : decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) = false :=
        decide_eq_false (fun h => by have := UInt64.le_iff_toNat_le.mp h; omega)
      simp only [hNotGe, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := KernelSpecs.bind_loadU16_ok hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hOk := KernelSpecs.bind_loadU8_ok hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hMaxGt0 : decide ((0 : UInt16) < s.readU16 (mData + MktOff.maxFrontBps)) = true :=
        decide_eq_true (UInt16.lt_iff_toNat_lt.mpr hMaxPos)
      have hTotGt0 : decide ((0 : UInt64) < s.readU64 (mData + MktOff.totalPosPnl)) = true :=
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by have : (0 : UInt64).toNat = 0 := rfl; omega))
      have hNRBool : (s.readU64 (mData + MktOff.lastRampSlot) == 0 ||
          decide (curSlot < s.readU64 (mData + MktOff.lastRampSlot)) ||
          decide (RAMP_FRONT_COOLDOWN < curSlot - s.readU64 (mData + MktOff.lastRampSlot))) = true := by
        rcases hNotRamp with h | h | h
        · simp [h]
        · simp [decide_eq_true h]
        · simp [decide_eq_true h]
      have hStT : (s.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = true := beq_iff_eq.mpr hAct
      have hAL : (s.readU64 (mData + MktOff.adlLong) == ADL_ONE) = true := beq_iff_eq.mpr hAdlL
      have hAS : (s.readU64 (mData + MktOff.adlShort) == ADL_ONE) = true := beq_iff_eq.mpr hAdlS
      simp only [hMaxGt0, hTotGt0, hNRBool, hStT, hAL, hAS, Bool.and_self, ↓reduceIte] at hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      have hOk := KernelSpecs.bind_loadU64_ok hOk
      rcases KernelSpecs.bind_pureM_ok (PureM.checkedAdd64 _ _) hOk with ⟨nav, hNavAdd, hOk⟩
      rw [checkedAdd64_ok_iff] at hNavAdd; rcases hNavAdd with ⟨_, _, hNavNat, _⟩
      have hMaxU64 : (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64.toNat =
          (s.readU16 (mData + MktOff.maxFrontBps)).toNat := UInt16.toNat_toUInt64 _
      have hBpsPos : 0 < BPS_DEN.toNat := by decide
      have hBranch : ∃ (capIns : UInt64) (s1 : SvmState),
          KernelSpecs.AccMemUnchanged s s1 ∧
          (s.readU64 (mData + MktOff.insFronted)).toNat +
            ((s.readU64 (mData + MktOff.totalPosPnl)).toNat - (s.readU64 (mData + MktOff.realizedPool)).toNat) ≤
          capIns.toNat ∧
          Program.realizeFrontedPnl dData mData fData posPnl
            (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
            (if capIns > s.readU64 (mData + MktOff.insFronted) then
              if capIns - s.readU64 (mData + MktOff.insFronted) < s.readU64 (mData + MktOff.insurance) then
                capIns - s.readU64 (mData + MktOff.insFronted)
              else s.readU64 (mData + MktOff.insurance)
            else 0) s1 = .ok ret s' := by
        by_cases hEqDen : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
        · simp only [hEqDen, ↓reduceIte] at hOk
          rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨capIns, s1, hCap, hRF⟩
          rcases (pure_ok_iff _ _ _ _).mp hCap with ⟨hCapEq, hS1Eq⟩
          rw [hCapEq, hS1Eq] at hRF
          exact ⟨nav, s, KernelSpecs.AccMemUnchanged.refl s, by omega, hRF⟩
        · simp only [hEqDen, Bool.false_eq_true, ↓reduceIte] at hOk
          rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨capIns, s1, hCap, hRF⟩
          have ⟨_, hCapNat, _, _, _, hAcc1, _, _⟩ :=
            MathSpecs.mulDiv64_full_spec nav _ BPS_DEN capIns s s1 hSp hCap
          refine ⟨capIns, s1, hAcc1, ?_, hRF⟩
          rw [hCapNat, MathSpecs.floorMulDiv_eq_mulDivNat, hNavNat, hMaxU64]
          unfold mulDivNat
          exact (Nat.le_div_iff_mul_le hBpsPos).mpr hHeadroom
      rcases hBranch with ⟨capIns, s1, hAcc1, hCapGe, hRF⟩
      let availIns :=
        if capIns > s.readU64 (mData + MktOff.insFronted) then
          let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
          if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
        else 0
      have hAvGe : (s.readU64 (mData + MktOff.totalPosPnl)).toNat - (s.readU64 (mData + MktOff.realizedPool)).toNat ≤
          availIns.toNat := by
        have hGtF : s.readU64 (mData + MktOff.insFronted) < capIns := UInt64.lt_iff_toNat_lt.mpr (by omega)
        dsimp only [availIns]; simp only [hGtF, ↓reduceIte]
        have hSub : (capIns - s.readU64 (mData + MktOff.insFronted)).toNat =
            capIns.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat :=
          u64_sub_toNat_noWrap (by omega)
        by_cases hLtI : capIns - s.readU64 (mData + MktOff.insFronted) < s.readU64 (mData + MktOff.insurance)
        · simp only [hLtI, ↓reduceIte, hSub]; omega
        · simp only [hLtI, ↓reduceIte]; exact hInsCov
      have hPaid1 := realizeFrontedPnl_pays_full_of_avail dData mData fData posPnl
        (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl)) availIns ret
        s1 s' hd hm hf hDM hDF hMF (by omega) hLeTot hRF
      have hFC1Eq : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
        hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide)
          (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
      rw [hFC1Eq] at hPaid1
      exact hPaid1
    exact ⟨hPaid.1, hPaid.2, hSpec.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.1,
      hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro dData mData capDeb s s' hd hm hDM hOk
    have hSpec := KernelSpecs.kernel_creditMarketFromLoser_spec dData mData capDeb s s' hd hm hDM hOk
    exact ⟨hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.1,
      hSpec.2.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Refactor #3 / Gap 7 — Whole-Trace Pot Mutex (`pot_mutex_insurance_waits_for_losers_trace`)**:
    Over **ANY** `PercolatorAgaveTrace c0 cN` starting from `ChainGlobalInv df c0`, every live
    market at `cN` satisfies `acctMktRealizedPool aN = 0 ∨ acctMktInsFronted aN = 0`:
    fronting drains `realizedPool` to `0` before incrementing `insFronted`, and loser
    repayments drain `insFronted` to `0` before a single atom enters `realizedPool`. -/
theorem pot_mutex_insurance_waits_for_losers_trace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    (hDisp : PercolatorDispatchStepSummary df tcb)
    (hAvoid : InboundPdasAvoidVault df allowedInboundPdas)
    {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv df c0) :
    ∀ (mKey : Pubkey) (aN : ChainAcct),
      cN.accts mKey = some aN →
      isLiveMktAcct df.percProgId aN →
      acctMktRealizedPool aN = 0 ∨ acctMktInsFronted aN = 0 := by
  intro mKey aN hGet hLive
  exact (hTr.preserves_globalInv hDisp hAvoid hInv0).2 mKey aN hGet |>.2.2.2 hLive

/-- Arithmetic/overflow bounds required by `syncLegMargins` for one leg (matching `Liveness.s10_winddown_step_progress`). -/
abbrev S10LegSyncBounds (mData fData slotIdx rawMax : UInt64) (s : SvmState) : Prop :=
  let lp := Program.legPtrAt fData slotIdx
  let markP := s.readU64 (mData + MktOff.markPrice)
  let mmBps := s.readU64 (mData + MktOff.mmBps)
  let imBps := s.readU64 (mData + MktOff.imBps)
  let minMm := s.readU64 (mData + MktOff.minMm)
  let baseMm := if s.readU64 (fData + PflOff.totalMm) ≥ s.readU64 (lp + LegOff.cachedMm)
                then (s.readU64 (fData + PflOff.totalMm) - s.readU64 (lp + LegOff.cachedMm)).toNat else 0
  let baseIm := if s.readU64 (fData + PflOff.totalIm) ≥ s.readU64 (lp + LegOff.cachedIm)
                then (s.readU64 (fData + PflOff.totalIm) - s.readU64 (lp + LegOff.cachedIm)).toNat else 0
  (rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 ∧
  (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * mmBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  (((rawMax.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * imBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 ∧
  baseMm + Liveness.specMarginUpper rawMax markP mmBps minMm < 2 ^ 64 ∧
  baseIm + Liveness.specMarginUpper rawMax markP imBps minMm < 2 ^ 64 ∧
  (s.readU64 (lp + LegOff.lockedMm)).toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
  (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64

/-- **S10 — Bounded Non-Exact-ADL Wind-Down Termination (`s10_winddown_bounded_termination_promise`)**:
    Combines:
    1. **Bounded-Steps Termination (`Liveness.p8_winddown_progress_liveness_bounded_steps`)**:
       Directly via `LeanSVM.Verify.liveness_bounded_steps`, any transition relation that strictly
       decreases `rawSum = rawBasisLong + rawBasisShort` while `0 < rawSum s` reaches
       `rawSum sN = 0` in `≤ rawSum s0` steps (`ReachWithin`).
    2. **Concrete Compiled Dispatch Step Progress (`Liveness.s10_winddown_step_progress`)**:
       For EVERY settled opposing wind-down pair `(pflL, pflS)` on compiled `Program.dispatch`:
       - if `capL = 0 ∨ capS = 0` (non-exact ADL dust leg), `Op 13 ClearDeadLeg` succeeds,
       - if `1 ≤ capL ∧ 1 ≤ capS` (positive close caps), `Op 15 ForceClosePair` succeeds,
       and in **BOTH** cases `rawBasisLong' + rawBasisShort' < rawBasisLong + rawBasisShort`
       while preserving `oiLong' ≤ rawBasisLong'` and `oiShort' ≤ rawBasisShort'`. -/
theorem s10_winddown_bounded_termination_promise :
    (∀ {S : Type} (rawSum : S → Nat) (Step : S → S → Prop),
      (∀ s, 0 < rawSum s → ∃ s', Step s s' ∧ rawSum s' < rawSum s) →
      ∀ s0, ∃ sN, ReachWithin Step (rawSum s0) s0 sN ∧ rawSum sN = 0) ∧
    (∀ {in13L in13S in15 : Ptr} {s : SvmState}
      {dex mkt pflL pflS : AccountView} {n13L n13S n15 : UInt64} {acc0L acc0S acc015 : AccountView}
      {ix13L ix13S ix15 : LeanSVM.ByteSlice} {progId : Ptr} {slotL slotS : UInt64},
      parseStrict3 in13L PErr.aliasedAccounts s = .ok (dex, mkt, pflL, ix13L, progId) s →
      parseIxOnly in13L s = .ok (n13L, acc0L, ix13L, progId) s →
      ix13L.len ≥ 1 → s.readU8 ix13L.ptr = IxOp.clearDeadLeg →
      parseStrict3 in13S PErr.aliasedAccounts s = .ok (dex, mkt, pflS, ix13S, progId) s →
      parseIxOnly in13S s = .ok (n13S, acc0S, ix13S, progId) s →
      ix13S.len ≥ 1 → s.readU8 ix13S.ptr = IxOp.clearDeadLeg →
      parseStrict4 in15 PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix15, progId) s →
      parseIxOnly in15 s = .ok (n15, acc015, ix15, progId) s →
      ix15.len ≥ 1 → s.readU8 ix15.ptr = IxOp.forceClosePair →
      320 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr dex).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat →
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 →
      (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflL) PflOff.size →
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pflS) PflOff.size →
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflL) PflOff.size →
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pflS) PflOff.size →
      spansDisjoint (AccountView.dataPtr pflL) PflOff.size (AccountView.dataPtr pflS) PflOff.size →
      s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (pflL + ABI.accIsWritableOffset) ≠ 0 →
      s.readU8 (pflS + ABI.accIsWritableOffset) ≠ 0 →
      accKey s pflL ≠ accKey s pflS →
      accOwner s dex = readPubkey s progId → s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size →
      s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX →
      accOwner s mkt = readPubkey s progId → s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
      accOwner s pflL = readPubkey s progId → s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size →
      s.readU32 (AccountView.dataPtr pflL + 0) = MAGIC_PORTFOLIO →
      accOwner s pflS = readPubkey s progId → s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size →
      s.readU32 (AccountView.dataPtr pflS + 0) = MAGIC_PORTFOLIO →
      accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) →
      accKey s dex = readPubkey s (AccountView.dataPtr pflL + PflOff.dex) →
      accKey s dex = readPubkey s (AccountView.dataPtr pflS + PflOff.dex) →
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat < 2 ^ 64 →
      s.slot ≥ s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) +
        s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow) →
      slotL.toNat < 8 → slotS.toNat < 8 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) →
      (∀ j : Nat, j < slotL.toNat →
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) (UInt64.ofNat j) + LegOff.marketId) ≠
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) →
      accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.side) = SIDE_LONG →
      0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.entryK) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.kLong) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0 →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.marketId) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) →
      (∀ j : Nat, j < slotS.toNat →
        s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.active) = 0 ∨
        s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) (UInt64.ofNat j) + LegOff.marketId) ≠
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) →
      accKey s mkt = readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market) →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.side) = SIDE_SHORT →
      0 < (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat →
      s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.entryK) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.kShort) →
      0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat →
      0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
      2 ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.activeLegs)).toNat →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat ≤
        (s.readU64 (AccountView.dataPtr mkt + MktOff.totalPosPnl)).toNat →
      (s.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool)).toNat ≤
        (s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)).toNat →
      (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64 →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.lockedMm)).toNat ≤
        (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat →
      (s.readU64 (AccountView.dataPtr pflL + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr pflL + PflOff.totalLockedMm)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.posPnl)).toNat < 2 ^ 64 →
      (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.lockedMm)).toNat ≤
        (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat →
      (s.readU64 (AccountView.dataPtr pflS + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr pflS + PflOff.totalLockedMm)).toNat +
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.posPnl)).toNat < 2 ^ 64 →
      S10LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) slotL
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.rawBasis)) s →
      S10LegSyncBounds (AccountView.dataPtr mkt) (AccountView.dataPtr pflS) slotS
        (s.readU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.rawBasis)) s →
      (STACK_MEM_HI.toNat ≤ (AccountView.keyPtr mkt).toNat ∧ (AccountView.keyPtr mkt).toNat + 32 ≤ 2 ^ 64) →
      let mData := AccountView.dataPtr mkt
      let rSum0 := (s.readU64 (mData + MktOff.rawBasisLong)).toNat + (s.readU64 (mData + MktOff.rawBasisShort)).toNat
      ∃ ixPtr s', Program.dispatch ixPtr s = .ok () s' ∧
        (ixPtr = in13L ∨ ixPtr = in13S ∨ ixPtr = in15) ∧
        (s'.readU64 (mData + MktOff.rawBasisLong)).toNat + (s'.readU64 (mData + MktOff.rawBasisShort)).toNat < rSum0 ∧
        (s'.readU64 (mData + MktOff.oiLong)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        (s'.readU64 (mData + MktOff.oiShort)).toNat ≤ (s'.readU64 (mData + MktOff.rawBasisShort)).toNat) :=
  ⟨fun rawSum Step hProg s0 => Liveness.p8_winddown_progress_liveness_bounded_steps rawSum Step hProg s0,
   fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
       h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42
       h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62
       h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82
       h83 h84 h85 h86 =>
     Liveness.s10_winddown_step_progress
       h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
       h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42
       h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62
       h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82
       h83 h84 h85 h86⟩

/-! ===========================================================================
    SECTION 6: W1 (`SanitizedTx` / `execMultiIxTx`) & W4 (FROZEN `LoaderLinkedTrace`)
               LIFTS VIA `LeanSVM.Verify.ProgramTrace`
    =========================================================================== -/

/-- **W1+W2+W3 Refinement (`sanitized_multiIx_refines_percolatorAgaveTrace`)**:
    Direct 1-line instantiation of `LeanSVM.Verify.multiIxTx_to_programTrace`! -/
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
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = df.percProgId → percOp23Guard ix.data)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx df.percProgId Program.dispatch hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      c (execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c) :=
  multiIxTx_to_programTrace hSan hCrypto hPol hCpiMode hExtSound hDataBoundStep

/-- **W1 Zero-Extra-DataBound Single-Ix Refinement (`sanitized_singleIx_refines_percolatorAgaveTrace`)**:
    Direct 1-line instantiation of `LeanSVM.Verify.singleIxTx_to_programTrace`! -/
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
    (hCpiMode : hCpi = defaultCpiHandler ∨ (ixProgramId msg cix = df.percProgId → percOp23Guard cix.data))
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ df.percProgId → (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners c1 c2) :
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas
      c (execMultiIxTx df.percProgId Program.dispatch hCpi extExec msg c) :=
  singleIxTx_to_programTrace hSingle hSan hCrypto hPol hCpiMode hExtSound

/-- **W1 HEADLINE LIFT (`sanitized_multiIx_preserves_promises`)**:
    ANY Agave `SanitizedTx` executed atomically via `execMultiIxTx` preserves `ChainGlobalInv df`
    AND refines both `PercolatorAgaveTrace` and `ExtendedChainTrace`! -/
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
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = df.percProgId → percOp23Guard ix.data)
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

/-- Direct `MessageLayer.multiIxTx_preserves_of_trace_inv` bridge for `ExtendedChainTrace`. -/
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

/-! #### W4: `ProgramData`-Linked Execution (`PercolatorLoaderLinkedTrace`) via `ProgramTrace` -/

/-- **W4 `ProgramData`-Linked Percolator Step (`PercolatorLoaderLinkedStep`)**:
    Direct instantiation of `LeanSVM.Verify.ProgramLoaderLinkedStep`. -/
abbrev PercolatorLoaderLinkedStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (progDataKey : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop :=
  ProgramLoaderLinkedStep df.percProgId progDataKey execOfBytes tcb.isOffCurve
    (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas percOp23Guard

/-- Multi-step W4 `ProgramData`-linked Percolator trace (`LeanSVM.Verify.ProgramLoaderLinkedTrace`). -/
abbrev PercolatorLoaderLinkedTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (progDataKey : Pubkey) (execOfBytes : ByteArray → Ptr → SolanaM Unit)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) :
    Chain → Chain → Prop :=
  ProgramLoaderLinkedTrace df.percProgId progDataKey execOfBytes tcb.isOffCurve
    (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas percOp23Guard

/-- **W4 HEADLINE REFINEMENT (`frozen_loaderLinked_refines_percolatorAgaveTrace`)**:
    Direct 1-line instantiation of `LeanSVM.Verify.loaderLinkedTrace_to_programTrace`! -/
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
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN :=
  loaderLinkedTrace_to_programTrace hTr hPd0 hFrozen0 hHolds0 hExactSize hBindEp hExecElf

/-- **W4 HEADLINE LIFT (`frozen_loaderLinked_preserves_promises`)**:
    Direct 1-line instantiation of `LeanSVM.Verify.loaderLinkedTrace_preserves_of_programTrace_inv`! -/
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
    PercolatorAgaveTrace df tcb allowedSigners allowedInboundPdas c0 cN :=
  loaderLinkedTrace_preserves_of_programTrace_inv
    (fun _ _ hInv hAg => PercolatorAgaveTrace.preserves_globalInv hDisp hAvoid hAg hInv)
    hTr hPd0 hFrozen0 hHolds0 hExactSize hBindEp hExecElf hInv0

/-- **W4 Concrete Mainnet Freeze Specialization (`mainnet_frozen_loaderLinked_preserves_promises`)**. -/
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

/-! ===========================================================================
    SECTION 7: PDD HEADLINE THEOREM EXPORTS (WAVE A & WAVE B SECURITY AUDIT)
    =========================================================================== -/

-- S4 / Gap 4: Genesis `vaultPda` off-curve & non-signer authentication
export _root_.Percolator.Verify.HandlerFramesA (op0_initDex_vaultPda_derived_and_offCurve)

-- Gap 1 + S9: Exact oracle `k` direction, funding math, and `fundingCfg = 0` zero-funding
export _root_.Percolator.Verify.T5 (op4_updateOracle_exact_k_direction_and_funding op4_updateOracle_fundingCfg0_zero_funding)

-- `ActiveLegMarginPositive`: compiled active-leg margin floor (`≥ minMm`) & `effQtyPos`
export _root_.Percolator.Verify.KernelSpecs (kernel_syncLegMargins_active_margin_spec kernel_tradeCore_effQtyPos_spec)
export _root_.Percolator.Verify.Liveness (verifyLegFreshAgainstMkt_active_margin_ge_minMm)

-- S8 / Gap 8 + Gap 5 + S10: Constructive deficit-mode wind-down, P8 outage-exit bundle, & S10 bounded termination
export _root_.Percolator.Verify.Liveness (op14_startWindDown_deficitMode_succeeds p8_all_outage_exit_ops_constructive
  p8_winddown_progress_liveness_bounded_steps s10_winddown_step_progress)

-- Gaps 6, 7 & 10: Compiled saturating gain, senior repayment, and fronting payout guards
export _root_.Percolator.Verify.T10 (compiled_creditSatGain_exact compiled_creditMarketFromLoser_senior_repayment
  compiled_realizeWinnerPnl_exact_payout_and_fronting_guards)

-- S5 + Gap 10: Compiled `InsuranceModule.initPool` checks & combined Core + Module cash floor
export _root_.Percolator.Verify.T11 (compiled_initPool_checks combined_core_and_module_unconditional_cash_floor)

-- T6: `PercolatorVault` DEX pinning & active-leg `≥ minMm` check
export _root_.Percolator.Verify.T6 (pv_setVaultMatcher_dex_pinned pv_takeoverLiquidate_dex_pinned
  pv_verifyLegMarketEntry_margin_ge_minMm)

-- T7/T8: `OracleAmmMatcher` DEX pinning, unauthenticated Op 2 vol immutability, & post-ADL mode 4
export _root_.Percolator.Verify.T7T8 (amm_quote_dex_pinned amm_unauthenticated_op2_no_vol_mutation
  amm_post_adl_mode4_not_reducing)

-- T9: `RewardModule` 2x reserve ratchet cap & dust-bid decay
export _root_.Percolator.Verify.T9 (nextReserveRateU64_ratchet_bounded_2x nextReserveRateU64_dust_bid_decays)

-- T12: `LimitMatcher` LP portfolio & `Sysvar1nstructions` caller auth + cross-owner grief impossibility
export _root_.Percolator.Verify.T12 (limitMatcher_fillOrders_authenticates_lpPfl_and_caller
  limitMatcher_cross_owner_grief_impossible)

end Percolator.Verify.Promises
