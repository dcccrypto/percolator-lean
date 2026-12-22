/-
  Percolator.Verify.PromiseCoreMultiDex
  User promises: Multi-DEX Isolation and Frozen Upgrade Authority Preservation.

  1. `multi_dex_disjoint_isolation`: a DEX owns a key domain (its dex account, vault PDA,
     markets, portfolios). Any trace of committed transactions whose WRITABLE account metas
     lie inside `dex₁`'s domain leaves every account of a disjoint `dex₂` identical (owner,
     lamports, data), hence its typed `AbstractWorld` view (dex record, market rules,
     portfolios with all 8 legs, vault SPL balance) is unchanged.
  2. `multi_dex_parallel_compose`: two disjoint DEXes running arbitrarily interleaved traces
     each keep their own local invariant (`AbstractRelyGuarantee.rg_parallel_compose`).
  3. `frozen_upgrade_authority_preserved`: a ProgramData account whose upgrade authority is
     `none` stays frozen (and byte-identical) across arbitrary traces.

  Grounded: frames are DERIVED from the real commit semantics (`commitTx_readOnly_eq`),
  an account that is not a writable meta of the transaction is never modified.
  Modelled: `loaderAuthorized` restates the Solana BPF Upgradeable Loader authority rule, it
  is not verified loader code. Assumed per step: writable metas stay inside the DEX domain.
  Operational: checking that the deployed ProgramData really has authority `none`.
-/
import LeanSVM.Verify.WitnessAuto
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.PromiseCoreWaveHandlersLiq

namespace Percolator.Verify.PromiseCoreMultiDex

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers)

/-! ## 1. DEX key domains and domain-scoped steps -/

/-- A DEX domain: the set of account keys belonging to one DEX deployment. -/
abbrev Domain := Pubkey → Prop

/-- Two DEX domains share no account key. -/
def Disjoint (d₁ d₂ : Domain) : Prop := ∀ k, d₁ k → ¬ d₂ k

/-- Every writable account meta of the transaction lies inside the domain. -/
def TxWithin (dom : Domain) (metas : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable metas k = true → dom k

def FrameOutside (dom : Domain) (c c' : AccountDb) : Prop := ∀ k, ¬ dom k → c'.accts k = c.accts k

def SameOn (dom : Domain) (c c' : AccountDb) : Prop := ∀ k, dom k → c'.accts k = c.accts k

/-- One step of activity on a DEX: a committed handler run whose writable metas stay in
    `dom`, or a step leaving all accounts unchanged (clock tick, failed transaction). -/
inductive DexStep (dom : Domain) : AccountDb → AccountDb → Prop where
  | commit (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
      (hW : TxWithin dom metas) : DexStep dom c (commitTx c metas signers sPost)
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) : DexStep dom c c'

/-- Derived frame: a DEX step never modifies an account outside its domain. -/
theorem dexStep_frame {dom : Domain} {c c' : AccountDb} (h : DexStep dom c c') : FrameOutside dom c c' := by
  intro k hk
  cases h with
  | commit metas signers sPost hW =>
    exact commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr fun h => hk (hW k h))
  | tick hAccts => rw [hAccts]

theorem dexTrace_frame {dom : Domain} {c c' : AccountDb} (hTr : AbstractTrace (DexStep dom) c c') :
    FrameOutside dom c c' := by
  induction hTr with
  | refl => exact fun _ _ => rfl
  | step _ hStep ih => exact fun k hk => (dexStep_frame hStep k hk).trans (ih k hk)

/-! ## 2. Isolation: `dex₁` activity never changes `dex₂` -/

/-- An identical account yields identical typed `AbstractWorld` projections at that key. -/
theorem abstractOf_agree (progId : Pubkey) {c c' : AccountDb} {k : Pubkey} (h : c'.accts k = c.accts k) :
    (abstractOf progId c').dex k = (abstractOf progId c).dex k ∧
    (abstractOf progId c').markets k = (abstractOf progId c).markets k ∧
    (abstractOf progId c').portfolios k = (abstractOf progId c).portfolios k ∧
    (abstractOf progId c').splBalances k = (abstractOf progId c).splBalances k := by
  have r' := absRel_abstractOf progId c'
  have r := absRel_abstractOf progId c
  refine ⟨Option.ext fun d => ?_, Option.ext fun m => ?_, Option.ext fun p => ?_, Option.ext fun b => ?_⟩
  · exact (r'.dexRel k d).trans (h ▸ (r.dexRel k d).symm)
  · exact (r'.mktRel k m).trans (h ▸ (r.mktRel k m).symm)
  · exact (r'.pflRel k p).trans (h ▸ (r.pflRel k p).symm)
  · exact (r'.splRel k b).trans (h ▸ (r.splRel k b).symm)

/-- **Multi-DEX isolation.** For disjoint domains, any trace of `dex₁` steps leaves every
    `dex₂` account bit-for-bit identical, and with it the typed dex record, market record,
    portfolio (header and legs) and SPL balance views of `dex₂`. -/
theorem multi_dex_disjoint_isolation {dom₁ dom₂ : Domain} (hDisj : Disjoint dom₁ dom₂)
    {c c' : AccountDb} (hTr : AbstractTrace (DexStep dom₁) c c') (progId k : Pubkey) (hk : dom₂ k) :
    c'.accts k = c.accts k ∧
    (abstractOf progId c').dex k = (abstractOf progId c).dex k ∧
    (abstractOf progId c').markets k = (abstractOf progId c).markets k ∧
    (abstractOf progId c').portfolios k = (abstractOf progId c).portfolios k ∧
    (abstractOf progId c').splBalances k = (abstractOf progId c).splBalances k :=
  have h := dexTrace_frame hTr k fun h₁ => hDisj k h₁ hk
  ⟨h, abstractOf_agree progId h⟩

/-- Market rules and authority keys of every `dex₂` market are frozen under `dex₁` activity. -/
theorem multi_dex_market_rules_isolated {dom₁ dom₂ : Domain} (hDisj : Disjoint dom₁ dom₂)
    {c c' : AccountDb} (hTr : AbstractTrace (DexStep dom₁) c c') (progId k : Pubkey) (hk : dom₂ k)
    (m : Market) (hm : (abstractOf progId c).markets k = some m) :
    ∃ m', (abstractOf progId c').markets k = some m' ∧ mktFrozenFields m' = mktFrozenFields m :=
  ⟨m, (multi_dex_disjoint_isolation hDisj hTr progId k hk).2.2.1.trans hm, rfl⟩

/-- Ledger view of `dex₂` (accounted vault balance, SPL vault balance, liabilities) is unchanged. -/
theorem multi_dex_ledger_isolated {dom₁ dom₂ : Domain} (hDisj : Disjoint dom₁ dom₂)
    {c c' : AccountDb} (hTr : AbstractTrace (DexStep dom₁) c c') (w₂ : TypedWorld)
    (hD : dom₂ w₂.dexKey) (hV : dom₂ w₂.vaultKey) :
    w₂.vaultBal c' = w₂.vaultBal c ∧ w₂.splBal c' = w₂.splBal c ∧ w₂.liabilities c' = w₂.liabilities c := by
  have hd := dexTrace_frame hTr w₂.dexKey fun h₁ => hDisj _ h₁ hD
  have hv := dexTrace_frame hTr w₂.vaultKey fun h₁ => hDisj _ h₁ hV
  simp only [TypedWorld.vaultBal, TypedWorld.splBal, TypedWorld.liabilities, Chain.acctOrEmpty, hd, hv, and_self]

/-! ## 3. Rely-guarantee parallel composition of two DEXes -/

/-- A DEX with a local invariant: `step` is its verified step relation, `footprint` bounds
    its writes by the domain, `frame` says the invariant only reads accounts of the domain. -/
structure LocalDex where
  dom : Domain
  step : AccountDb → AccountDb → Prop
  inv : AccountDb → Prop
  footprint : ∀ c c', step c c' → DexStep dom c c'
  frame : ∀ c c', SameOn dom c c' → inv c → inv c'
  pres : ∀ c c', inv c → step c c' → inv c'

/-- The rely-guarantee module of a DEX: it guarantees the frame outside its domain and
    relies only on the environment leaving its own domain untouched. -/
def LocalDex.module (L : LocalDex) : RGModule AccountDb where
  step := L.step
  rely := SameOn L.dom
  guar := FrameOutside L.dom
  inv := L.inv
  guar_sound := fun c c' _ h => dexStep_frame (L.footprint c c' h)
  inv_step := L.pres
  inv_rely := fun c c' hI hR => L.frame c c' hR hI

theorem guar_le_rely {L₁ L₂ : LocalDex} (hDisj : Disjoint L₁.dom L₂.dom) :
    RelLe L₁.module.guar L₂.module.rely :=
  fun _ _ h k hk => h k fun h₁ => hDisj k h₁ hk

/-- **Multi-DEX parallel composition.** Two disjoint DEXes running arbitrarily interleaved
    step traces both keep their local invariants. -/
theorem multi_dex_parallel_compose (L₁ L₂ : LocalDex) (hDisj : Disjoint L₁.dom L₂.dom)
    {c₀ cₙ : AccountDb} (h₀ : L₁.inv c₀ ∧ L₂.inv c₀)
    (hTr : AbstractRelyGuarantee.Star (InterleavedStep L₁.module L₂.module) c₀ cₙ) : L₁.inv cₙ ∧ L₂.inv cₙ :=
  rg_parallel_compose L₁.module L₂.module (guar_le_rely hDisj)
    (guar_le_rely fun k h₂ h₁ => hDisj k h₁ h₂) h₀ hTr

/-- Vault solvency of one DEX, read only from its dex account and its vault token account. -/
def SolventAt (w : TypedWorld) (c : AccountDb) : Prop :=
  ∃ dA vA, c.accts w.dexKey = some dA ∧ IsDexAcct w.progId dA ∧ DexBucketsConserved (dexOf dA) ∧
    c.accts w.vaultKey = some vA ∧ vA.isInitSplTokenV1 ∧ (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat

theorem solventAt_of_inv {w : TypedWorld} {c : AccountDb} (h : w.Inv c) : SolventAt w c :=
  let ⟨dA, vA, hD, hIs, _, hBk, hV, hInit, _, _, _, _, hBack, _⟩ := h
  ⟨dA, vA, hD, hIs, hBk, hV, hInit, hBack⟩

/-- Instance: the verified Core chain steps of a `TypedWorld` (run from a globally invariant
    state, writes inside `dom`) with vault solvency as the local invariant (preserved by `core_wave_handlers`). -/
def solvencyDex (w : TypedWorld) (dom : Domain) (hD : dom w.dexKey) (hV : dom w.vaultKey) : LocalDex where
  dom := dom
  step := fun c c' => w.Inv c ∧ DexStep dom c c' ∧ ∃ k, TypedChainStep w k c c'
  inv := SolventAt w
  footprint := fun _ _ h => h.2.1
  frame := fun _ _ hS ⟨dA, vA, hd, hRest⟩ =>
    ⟨dA, vA, (hS _ hD).trans hd, hRest.1, hRest.2.1, (hS _ hV).trans hRest.2.2.1, hRest.2.2.2⟩
  pres := fun _ _ _ ⟨hInv, _, _, hStep⟩ => solventAt_of_inv (hStep.facts (core_wave_handlers w) hInv).1

/-- Two verified DEX deployments on disjoint domains stay solvent under any interleaving. -/
theorem two_dex_solvency_compose (w₁ w₂ : TypedWorld) (dom₁ dom₂ : Domain) (hDisj : Disjoint dom₁ dom₂)
    (hD₁ : dom₁ w₁.dexKey) (hV₁ : dom₁ w₁.vaultKey) (hD₂ : dom₂ w₂.dexKey) (hV₂ : dom₂ w₂.vaultKey)
    {c₀ cₙ : AccountDb} (h₁ : SolventAt w₁ c₀) (h₂ : SolventAt w₂ c₀)
    (hTr : AbstractRelyGuarantee.Star (InterleavedStep (solvencyDex w₁ dom₁ hD₁ hV₁).module
      (solvencyDex w₂ dom₂ hD₂ hV₂).module) c₀ cₙ) : SolventAt w₁ cₙ ∧ SolventAt w₂ cₙ :=
  multi_dex_parallel_compose (solvencyDex w₁ dom₁ hD₁ hV₁) (solvencyDex w₂ dom₂ hD₂ hV₂) hDisj ⟨h₁, h₂⟩ hTr

/-- Non-vacuity: singleton domains of two distinct keys are disjoint. -/
theorem singleton_domains_disjoint {k₁ k₂ : Pubkey} (hne : k₁ ≠ k₂) : Disjoint (· = k₁) (· = k₂) :=
  fun _ h₁ h₂ => hne (h₁.symm.trans h₂)

/-! ## 4. Frozen upgrade authority (BPF Upgradeable Loader ProgramData) -/

/-- ProgramData layout: 4-byte LE enum tag `3`, 8-byte deploy slot, then `Option<Pubkey>`
    (byte 12 is the option tag, bytes 13..45 the authority key). -/
def upgradeAuthority (a : ChainAcct) : Option Pubkey :=
  if byteArrayRead a.data 12 = 0 then none else some (byteArrayReadPubkey a.data 13)

def IsProgramData (loader : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = loader ∧ 45 ≤ a.data.size ∧ byteArrayReadU32 a.data 0 = 3

/-- The deployment at ProgramData key `pd` is frozen: its upgrade authority is `none`. -/
def FrozenAt (loader pd : Pubkey) (c : AccountDb) : Prop :=
  ∃ a, c.accts pd = some a ∧ IsProgramData loader a ∧ upgradeAuthority a = none

/-- MODEL of the loader rule: `Upgrade`, `SetAuthority` and `Close` on ProgramData succeed
    only when the CURRENT authority exists and signs. With authority `none` nothing passes. -/
def loaderAuthorized (cur : Option Pubkey) (signers : List Pubkey) : Bool :=
  match cur with
  | none => false
  | some k => signers.contains k

/-- Steps seen by a deployment: Core or companion transactions that do not list ProgramData
    as writable (derived frame), clock ticks, and loader instructions passing the modelled
    authority rule (these may rewrite ProgramData arbitrarily). -/
inductive DeployStep (pd : Pubkey) : AccountDb → AccountDb → Prop where
  | commit (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
      (hRO : metaIsWritable metas pd = false) : DeployStep pd c (commitTx c metas signers sPost)
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) : DeployStep pd c c'
  | loader {c c' : AccountDb} (a : ChainAcct) (signers : List Pubkey) (hA : c.accts pd = some a)
      (hAuth : loaderAuthorized (upgradeAuthority a) signers = true) : DeployStep pd c c'

theorem frozenAt_of_same {loader pd : Pubkey} {c c' : AccountDb} (h : c'.accts pd = c.accts pd)
    (hF : FrozenAt loader pd c) : FrozenAt loader pd c' :=
  let ⟨a, ha, hRest⟩ := hF
  ⟨a, h.trans ha, hRest⟩

theorem deployStep_keeps_frozen {loader pd : Pubkey} {c c' : AccountDb} (hF : FrozenAt loader pd c)
    (h : DeployStep pd c c') : c'.accts pd = c.accts pd := by
  cases h with
  | commit metas signers sPost hRO => exact commitTx_readOnly_eq c metas signers sPost hRO
  | tick hAccts => rw [hAccts]
  | loader a signers hA hAuth =>
    obtain ⟨a₀, hA₀, _, hNone⟩ := hF
    obtain rfl := Option.some.inj (hA.symm.trans hA₀)
    rw [hNone] at hAuth
    exact absurd hAuth Bool.false_ne_true

/-- **Frozen stays frozen.** Across arbitrary traces of Core and companion transactions,
    ticks, and loader instructions obeying the modelled authority rule, an already-frozen
    ProgramData account is never modified and its upgrade authority stays `none`. That the
    deployed ProgramData is frozen to begin with is an operational deployment check. -/
theorem frozen_upgrade_authority_preserved {loader pd : Pubkey} {c₀ cₙ : AccountDb}
    (hF : FrozenAt loader pd c₀) (hTr : AbstractTrace (DeployStep pd) c₀ cₙ) :
    cₙ.accts pd = c₀.accts pd ∧ FrozenAt loader pd cₙ := by
  have hEq : cₙ.accts pd = c₀.accts pd :=
    AbstractTrace.preserves_inv (I := fun x => x.accts pd = c₀.accts pd)
      (fun w w' hI hS => (deployStep_keeps_frozen (frozenAt_of_same hI hF) hS).trans hI) rfl hTr
  exact ⟨hEq, frozenAt_of_same hEq hF⟩

/-- Concrete frozen ProgramData bytes: tag `3`, slot `0`, authority option tag `0`. -/
def frozenData : ByteArray := ByteArray.mk (#[3, 0, 0, 0] ++ Array.replicate 41 0)

theorem frozenData_layout :
    45 ≤ frozenData.size ∧ byteArrayReadU32 frozenData 0 = 3 ∧ byteArrayRead frozenData 12 = 0 := by decide

def frozenProgramData (loader pd : Pubkey) : ChainAcct := ⟨pd, loader, 1, frozenData, false⟩

def frozenChain (loader pd : Pubkey) : AccountDb := WitnessAuto.mkChain 0 [frozenProgramData loader pd]

theorem frozenChain_frozen (loader pd : Pubkey) : FrozenAt loader pd (frozenChain loader pd) :=
  ⟨frozenProgramData loader pd, WitnessAuto.find?_key_hit rfl, ⟨rfl, frozenData_layout.1, frozenData_layout.2.1⟩,
    by simp [upgradeAuthority, frozenProgramData, frozenData_layout.2.2]⟩

/-- The loader model is not degenerate: a live authority that signs IS authorized, while a
    frozen deployment rejects every signer set. -/
theorem loader_model_nondegenerate (k : Pubkey) (signers : List Pubkey) :
    loaderAuthorized (some k) [k] = true ∧ loaderAuthorized none signers = false :=
  ⟨by simp [loaderAuthorized], rfl⟩

end Percolator.Verify.PromiseCoreMultiDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMultiDex."
