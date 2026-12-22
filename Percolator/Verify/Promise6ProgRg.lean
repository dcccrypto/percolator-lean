import LeanSVM.Verify.ExitViewAuto
/-
Compiled interleavings over Core, LimitMatcher, OracleAmmMatcher and five CPI companions.
The two oracle publishers are outside this trace. Failed transactions revert.
* Core supplies all 21 handler proofs. Both matchers supply an external step from HandlerFoot
  under transaction bounds, funded existing writable accounts and distinct program ids.
* The companionNonCpi constructor takes AgaveNoCoreCpi and derives CoreRely once; the legacy
  companion constructor retains CoreRely as a general compatibility path. Both allow lamport
  changes and vault credits but exclude changes to Core data, including real linked payouts.
  See Promise6ProgCompiledRefinement.local_agaveNoCoreCpi for dirty slots owned by a separate program.
* witness_trace inhabits every schedule using empty inputs via core, matchers, and companionNonCpi
  without demonstrating a transfer. The separate compiled_6prog_refinement_witness moves collateral.
-/
import Percolator.Verify.PromiseCompanionFootprints
import Percolator.InsuranceModule
import Percolator.IncentivesModule
import Percolator.RewardModule
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseToken2022Trace
namespace Percolator.Verify.Promise6ProgRg

open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open LeanSVM LeanSVM.Verify Percolator.Verify.PromiseCompanionFootprints

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}

/-- The header of every real non-duplicate slot (duplicate marker, flags, key, owner, lamports, data length: the
    first 88 bytes) is unchanged by a successful run. -/
theorem foot_header (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {j : Nat}
    (hj : j < metas.length)
    (nd : ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
      (txAccSpecs_length c metas signers).symm)).isDup = false) {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x) :
    sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  obtain ⟨lo, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
  unfold inSpanNat at hx
  refine foot_mem foot hroom hB run (by omega) fun i hi' ndi _ hin => ?_
  by_cases e : i = j
  · subst e
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    omega
  · obtain ⟨-, hii, -⟩ := serializeTx_slot_info c metas signers ix progId hB hi' ndi
    refine inSlotFull_disjoint_of_ne c metas signers ix progId hB hi' hj e ndi nd (x := x) (by
      unfold inSlotFull inSpanNat
      omega) ?_
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    unfold inSlotFull inSpanNat
    omega

/-- **Backtrack**: an account that a successful transaction leaves owned by ANOTHER program was the same account
    before, or did not exist before and is empty. -/
theorem foot_backtrack (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hSys : progId ≠ Pubkey.zero) (hB : AgaveTxBounds c metas signers ix)
    (live : ExistingFunded c metas)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {k : Pubkey}
    {a' : ChainAcct} (post : (commitTx c metas signers sPost).accts k = some a') (own : a'.owner ≠ progId) :
    c.accts k = some a' ∨ (c.accts k = none ∧ a'.data.size = 0) := by
  cases pre : c.accts k with
  | none =>
    refine Or.inr ⟨rfl, (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost
      (fun k => (c.acctOrEmpty k).owner = progId) hB (fun x hx hnd => ?_) ?_ pre post).1⟩
    · refine foot_mem foot hroom hB run hx fun j hj nd ow hin => hnd j hj nd ow ?_
      obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
      simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
      unfold inSlotFull inSpanNat
      omega
    · simp only [Chain.acctOrEmpty, pre]
      exact fun h => hSys h.symm
  | some a =>
    by_cases ow : a.owner = progId
    · exfalso
      cases hw : metaIsWritable metas k with
      | false =>
        rw [commitTx_readOnly_eq c metas signers sPost hw, pre] at post
        cases post
        exact own ow
      | true =>
        obtain ⟨j, hj, hkj, nd, -⟩ := commitTx_writable_slot c metas signers sPost hw
        obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
        refine own (Eq.trans (commitTx_writable_slot_read_of_some c metas signers ix progId sPost k a a'
          hB pre j hj hkj nd hw post ?_ ?_).1 ow)
        all_goals
          intro x hx
          refine foot_header foot hroom hB run hj nd ?_
          simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hx ⊢
          omega
    · exact Or.inl ((foot.kept hroom hB run k a pre ow (fun w => live k w a pre)).symm.trans post ▸ rfl)

/-- **External-step bridge**: every transaction of a footprinted program that is neither the System program nor
    SPL Token v1 is an `AgaveExternalIxStep` of its own program id (reverted transactions leave the chain as is).
    `hroom : room ≤ STACK_MEM_HI.toNat` is the minimum stack-space requirement of `HandlerFoot`: a run needs
    `room ≤ s.stackSp.toNat ≤ STACK_MEM_HI.toNat`, so the footprint's stack writes stay below `s.stackSp` and
    therefore out of account memory. Both matcher instances discharge it. -/
theorem foot_external (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId) (hB : AgaveTxBounds c metas signers ix)
    (live : ExistingFunded c metas) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId m metas signers ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (Inv := AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c)
    ⟨Nat.le_refl _, fun _ a h _ => ⟨a.lamports, Nat.le_refl _, h⟩, ?_, fun h => absurd h hSpl⟩
    fun sPost run => ⟨Nat.le_refl _, fun k a h ow =>
      ⟨a.lamports, Nat.le_refl _, foot.kept hroom hB run k a h ow (fun w => live k w a h)⟩,
      ?_, fun h => absurd h hSpl⟩
  · rintro _ _ a' - (h | ⟨_, h, ow⟩) post rfl
    · exact absurd (h.symm.trans post).symm (Option.some_ne_none a')
    · exact absurd (congrArg ChainAcct.owner (Option.some.inj (h.symm.trans post))) ow
  · rintro _ _ a' ne pre post rfl _ hi
    rcases foot_backtrack foot hroom hSys hB live run post ne with same | ⟨-, sz⟩
    · rcases pre with h | ⟨_, h, ow⟩
      · exact absurd (h.symm.trans same).symm (Option.some_ne_none a')
      · exact absurd (congrArg ChainAcct.owner (Option.some.inj (h.symm.trans same))) ow
    · exact absurd hi (by omega)

/-- **`LimitMatcher` is an external step**: any transaction of the compiled `LimitMatcher.dispatch`. -/
theorem limitMatcher_external (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (live : ExistingFunded c metas)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId LimitMatcher.dispatch metas signers ix hCpi) :=
  foot_external PromiseCompanionFootprints.limitMatcher_dispatch_foot (by decide) hSys hSpl hB live _ _ _
/-- **`OracleAmmMatcher` is an external step**: any transaction of the compiled `OracleAmmMatcher.dispatch`. -/
theorem oracleAmm_external (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (live : ExistingFunded c metas)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId OracleAmmMatcher.dispatch metas signers ix hCpi) :=
  foot_external PromiseCompanionFootprints.oracleAmm_dispatch_foot (by decide) hSys hSpl hB live _ _ _

/-! ## Compiled traces -/

open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers)

/-- The eight compiled programs covered here (`OracleAdapter` and `EwmaOracle` are not). -/
inductive Prog where
  | core | limitMatcher | oracleAmm | insurance | vault | incentives | governance | reward
  deriving DecidableEq
/-- The compiled entrypoint a step of program `p` executes. -/
def Prog.dispatch : Prog → SvmProgram
  | .core => Percolator.Core.dispatch
  | .limitMatcher => LimitMatcher.dispatch
  | .oracleAmm => OracleAmmMatcher.dispatch
  | .insurance => InsuranceModule.dispatch
  | .vault => PercolatorVault.dispatch
  | .incentives => IncentivesModule.dispatch
  | .governance => GovernanceModule.dispatch
  | .reward => RewardModule.dispatch
/-- The five `Prog` modules with CPI ops (covered non-CPI ops discharge `CoreRely` via `Promise6ProgCompanionCpi`). -/
def Prog.cpiBearing : Prog → Bool
  | .insurance | .vault | .incentives | .governance | .reward => true
  | _ => false

/-! ### The rely: what a transaction of another program must leave of Core's footprint -/
/-- **Core's rely** on a step `c → c'` of another program:
    1. every Core-owned account is kept up to its lamports: its key, owner, executable flag, and data (hence length
       and magic) are unchanged, while its lamports MAY change freely (credits and debits are both permitted),
    2. an account that ends Core-owned with a nonzero 4-byte magic was that Core account before (up to lamports),
    3. the vault token account, while owned by the vault PDA with no delegate and no close authority, keeps its
       mint, owner, delegate and close-authority options and is not debited. -/
abbrev CoreRely := CustodyFrame ChainAcct.isInitSplTokenV1

/-- A step that keeps the account map satisfies the rely. -/
theorem coreRely_of_accts_eq {w : TypedWorld} {c c' : AccountDb} (hAccts : c'.accts = c.accts) :
    CoreRely w c c' := by
  unfold CoreRely CustodyFrame VaultFrame
  rw [hAccts]
  exact ⟨fun _ a h _ => ⟨a.lamports, h⟩, fun _ a' h _ _ => ⟨a', a'.lamports, h, rfl⟩,
    fun vA h hi _ _ _ => ⟨vA, h, hi, rfl, rfl, rfl, rfl, Nat.le_refl _⟩⟩
/-- Every Agave external step of another program satisfies the rely. -/
theorem coreRely_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
    CoreRely w c c' := by
  exact CustodyFrame.external_v1 hNe hExt

/-- **Agave runtime owner-check rule (modeled once)**: any transaction of program `pid ≠ w.progId`
    that does not CPI into `w.progId` (obeying `AgaveExternalIxStep pid ...`) cannot mutate
    `w.progId`-owned account data/owner/executable, cannot forge initialized `w.progId`-owned accounts,
    and cannot debit `w.vaultKey`. -/
def AgaveNoCoreCpi (w : TypedWorld) (pid : Pubkey) (c c' : AccountDb) : Prop :=
  pid ≠ w.progId ∧ AgaveExternalIxStep pid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c'

/-- Single generic Agave owner-check lemma: `AgaveNoCoreCpi` discharges `CoreRely` once for all non-Core-CPI
    companion steps without per-op `CoreRely` premises. -/
theorem agaveOwnerCheck_implies_coreRely {w : TypedWorld} {pid : Pubkey} {c c' : AccountDb}
    (h : AgaveNoCoreCpi w pid c c') : CoreRely w c c' :=
  coreRely_of_external h.1 h.2

/-- Any transaction of `pid ∉ {w.progId, splTokenProgId}` that leaves the account map and slot unchanged
    satisfies `AgaveNoCoreCpi`. -/
theorem agaveNoCoreCpi_of_accts_eq {w : TypedWorld} {pid : Pubkey} {c c' : AccountDb}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId)
    (hAccts : c'.accts = c.accts) (hSlot : c'.slot = c.slot) : AgaveNoCoreCpi w pid c c' := by
  refine ⟨hNe, hSlot ▸ Nat.le_refl _, fun _ a h _ => ⟨a.lamports, Nat.le_refl _, hAccts ▸ h⟩, ?_,
    fun h => absurd h hSpl⟩
  rintro _ _ a' - (h | ⟨_, h, ow⟩) post rfl
  · exact absurd (h.symm.trans (hAccts ▸ post)).symm (Option.some_ne_none a')
  · exact absurd (congrArg ChainAcct.owner (Option.some.inj (h.symm.trans (hAccts ▸ post)))) ow

/-- **Rely implies the idle step facts**: a step that satisfies `CoreRely` preserves Core's global invariant and
    frozen authorities, keeps the ledger's vault balance and does not debit the vault token account. -/
theorem stepFacts_of_rely {w : TypedWorld} {c c' : AccountDb} (rely : CoreRely w c c') (hInv : w.Inv c) :
    StepFacts w .idle c c' := by
  obtain ⟨inv, frozen, ledger, balance⟩ := CustodyFrame.preserve rely hInv
  exact ⟨inv, frozen, ledger, fun _ => balance⟩

/-! ### Compiled steps and interleaved traces -/
/-- One transaction of a compiled program. The post-state of every constructor is `executeChainTxnWithCpi` of the
    program's real `dispatch`. `companion` carries the rely as a PREMISE (assumed per step). -/
inductive CompiledPercolator6Step (w : TypedWorld) : Prog → AccountDb → AccountDb → Prop where
  | core (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (h22 : Token2022NoOwnerEscalation w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hScope : w.TxVaultScope c metas signers ix hCpi) :
      CompiledPercolator6Step w .core c
        (executeChainTxnWithCpi c w.progId Prog.core.dispatch metas signers ix hCpi)
  | limitMatcher (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix) (live : ExistingFunded c metas) :
      CompiledPercolator6Step w .limitMatcher c
        (executeChainTxnWithCpi c pid Prog.limitMatcher.dispatch metas signers ix hCpi)
  | oracleAmm (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix) (live : ExistingFunded c metas) :
      CompiledPercolator6Step w .oracleAmm c
        (executeChainTxnWithCpi c pid Prog.oracleAmm.dispatch metas signers ix hCpi)
  | companionNonCpi (p : Prog) (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (hp : p.cpiBearing = true)
      (hOwn : AgaveNoCoreCpi w pid c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)) :
      CompiledPercolator6Step w p c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)
  | companion (p : Prog) (pid : Pubkey) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (hp : p.cpiBearing = true)
      (rely : CoreRely w c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)) :
      CompiledPercolator6Step w p c (executeChainTxnWithCpi c pid p.dispatch metas signers ix hCpi)

/-- **Per-step facts** (Core steps by `core_wave_handlers`): every compiled step from an invariant state preserves
    Core's invariant and frozen authorities, moves the vault token balance by at least the ledger movement, and
    debits the vault token account only if it is a `Core.dispatch` step. -/
theorem CompiledPercolator6Step.facts {w : TypedWorld} {p : Prog} {c c' : AccountDb}
    (h : CompiledPercolator6Step w p c c') (hInv : w.Inv c) :
    w.Inv c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
      (p ≠ .core → w.splBal c ≤ w.splBal c') := by
  have idle : ∀ {p : Prog}, StepFacts w .idle c c' → w.Inv c' ∧ w.Frozen c c' ∧
      w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧ (p ≠ .core → w.splBal c ≤ w.splBal c') :=
    fun f => ⟨f.1, f.2.1, f.2.2.1, fun _ => f.2.2.2 rfl⟩
  cases h with
  | core _ _ _ _ _ hB hPol h22 hSign hScope =>
    obtain ⟨_, hk⟩ := typed_of_exec w hB hPol h22 hSign hScope
    obtain ⟨hI, hF, hS, -⟩ := hk.facts (core_wave_handlers w) hInv
    exact ⟨hI, hF, hS, fun ne => absurd rfl ne⟩
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB live =>
    exact idle (stepFacts_of_rely (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB live _ _ _)) hInv)
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB live =>
    exact idle (stepFacts_of_rely (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB live _ _ _)) hInv)
  | companionNonCpi _ _ _ _ _ _ _ _ hOwn =>
    exact idle (stepFacts_of_rely (agaveOwnerCheck_implies_coreRely hOwn) hInv)
  | companion _ _ _ _ _ _ _ _ rely => exact idle (stepFacts_of_rely rely hInv)

/-- Log entry of a compiled trace: which program ran, and the chain before and after. -/
structure StepLog where
  prog : Prog
  pre : AccountDb
  post : AccountDb
/-- Arbitrary interleaving of compiled steps of all eight programs, with its log. -/
inductive CompiledPercolator6Trace (w : TypedWorld) : List StepLog → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : CompiledPercolator6Trace w [] c c
  | step {log : List StepLog} {c0 c1 c2 : AccountDb} {p : Prog} (tr : CompiledPercolator6Trace w log c0 c1)
      (h : CompiledPercolator6Step w p c1 c2) : CompiledPercolator6Trace w (log ++ [⟨p, c1, c2⟩]) c0 c2

/-- Trace induction behind both headline theorems. -/
theorem compiled_6prog_trace_facts {w : TypedWorld} {log : List StepLog} {c0 cN : AccountDb}
    (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ w.FrozenAlong StepLog.post log c0 cN ∧ w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 ∧
      ∀ r ∈ log, w.Inv r.pre ∧ (w.splBal r.post < w.splBal r.pre → r.prog = .core) := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _, Nat.le_refl _, fun _ hr => absurd hr List.not_mem_nil⟩
  | step _ h ih =>
    obtain ⟨hI, hF, hS, hL⟩ := ih h0
    obtain ⟨hI', hF', hS', hOut⟩ := h.facts hI
    refine ⟨hI', w.frozen_snoc hF hF', by omega, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with old | new
    · exact hL r old
    · cases List.mem_singleton.mp new
      exact ⟨hI, fun debit => Decidable.byContradiction fun ne => Nat.not_le.mpr debit (hOut ne)⟩

/-- **Compiled rely-guarantee, invariant**: along ANY interleaving of compiled transactions of the eight
    programs, Core's global invariant holds at the end and Core's authorities and rules stay frozen.
    No `WaveHandlers` hypothesis (`core_wave_handlers` supplies it). Non-CPI companion steps use
    `AgaveNoCoreCpi` (`companionNonCpi`), while `companion` retains a general `CoreRely` compatibility path. -/
theorem compiled_6prog_trace_preserves_core_inv {w : TypedWorld} {log : List StepLog} {c0 cN : AccountDb}
    (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.FrozenAlong StepLog.post log c0 cN :=
  (compiled_6prog_trace_facts tr h0).elim fun hI h => ⟨hI, hI.toInv, h.1⟩
/-- **Compiled rely-guarantee, vault custody**: at the end the five buckets equal the ledger vault balance, the
    vault token account backs it, the token balance moved by at least the ledger movement, and every logged step
    that debited the vault token account is a `Core.dispatch` transaction. -/
theorem compiled_6prog_trace_vault_custody {w : TypedWorld} {log : List StepLog} {c0 cN : AccountDb}
    (tr : CompiledPercolator6Trace w log c0 cN) (h0 : w.Inv c0) :
    w.liabilities cN = w.vaultBal cN ∧ w.vaultBal cN ≤ w.splBal cN ∧
      w.splBal c0 + w.vaultBal cN ≤ w.splBal cN + w.vaultBal c0 ∧
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre → r.prog = .core :=
  (compiled_6prog_trace_facts tr h0).elim fun hI h =>
    ⟨(TypedWorld.inv_ledger hI).1, (TypedWorld.inv_ledger hI).2, h.2.1, fun r hr => (h.2.2 r hr).2⟩

/-! ## Non-vacuity witness -/

open Percolator.Verify.PromiseToken2022Trace (witnessDex)

/-! ### A concrete invariant state -/
/-- An initialized 165-byte SPL Token v1 account owned by the vault PDA: zero mint, zero amount, no delegate, no
    close authority (state byte 108 = 1). -/
def witnessVault : ChainAcct :=
  { Percolator.Verify.PromiseToken2022Trace.witnessVault with owner := splTokenProgId }
/-- The two-account database: the typed DEX record of `PromiseToken2022Trace` and the v1 vault. -/
def witnessDb : AccountDb := WitnessAuto.mkChain 0 [witnessDex, witnessVault]
/-- **Core's invariant holds on the concrete database.** -/
theorem witness_inv : concreteTypedWorld.Inv witnessDb := by
  have other {k a} (h : [witnessDex, witnessVault].find? (·.key == k) = some a) (size : a.data.size ≠ 136) :
      a.owner ≠ concreteTypedWorld.progId := by
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some h) with rfl | m
    · exact absurd (by decide +kernel) size
    · exact List.mem_singleton.mp m ▸ by decide +kernel
  exact ⟨witnessDex, witnessVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    show _ + _ + _ + _ + _ = _ by decide +kernel, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun k a h m _ => absurd m.1 (other h (m.2.1 ▸ by decide)),
    fun k a h p _ => absurd p.1 (other h (p.2.1 ▸ by decide))⟩

/-! ### One real transaction per program -/
/-- Program ids of the witness deployment: Core's own id, and seven distinct ids for the companions. -/
def witnessPid : Prog → Pubkey
  | .core => concreteTypedWorld.progId
  | .limitMatcher => ⟨1, 0, 0, 0⟩
  | .oracleAmm => ⟨2, 0, 0, 0⟩
  | .insurance => ⟨3, 0, 0, 0⟩
  | .vault => ⟨4, 0, 0, 0⟩
  | .incentives => ⟨5, 0, 0, 0⟩
  | .governance => ⟨6, 0, 0, 0⟩
  | .reward => ⟨7, 0, 0, 0⟩
/-- The transaction of program `p` with no accounts, no signers and empty instruction data, run through the real
    compiled `p.dispatch` under `defaultCpiHandler`. -/
def nilTx (p : Prog) (c : AccountDb) : AccountDb :=
  executeChainTxnWithCpi c (witnessPid p) p.dispatch [] [] ByteArray.empty defaultCpiHandler
/-- A transaction with no accounts keeps the account map, whether it succeeds or reverts. -/
theorem nilTx_accts (p : Prog) (c : AccountDb) : (nilTx p c).accts = c.accts := by
  unfold nilTx executeChainTxnWithCpi
  dsimp only
  cases p.dispatch ACC_MEM_LO (serializeTxWithCpi c [] [] ByteArray.empty (witnessPid p) defaultCpiHandler) with
  | err _ _ => rfl
  | ok _ _ => rfl
theorem nil_bounds (c : AccountDb) : AgaveTxBounds c [] [] ByteArray.empty :=
  ⟨by decide, fun _ hm => absurd hm List.not_mem_nil,
    show ACC_MEM_LO.toNat + 8 + 0 + 8 + 0 + 32 < 2 ^ 64 by decide⟩
/-- **Every program has a step**: the account-free transaction of `p` is a compiled step, through the `core`,
    `limitMatcher`, `oracleAmm` or `companionNonCpi` constructor according to `p`. -/
theorem witness_step (p : Prog) (c : AccountDb) : CompiledPercolator6Step concreteTypedWorld p c (nilTx p c) := by
  cases p
  case core =>
    exact .core c [] [] ByteArray.empty defaultCpiHandler (nil_bounds c) (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) (fun _ hk => absurd hk List.not_mem_nil)
      fun _ _ _ _ => ⟨⟨.nil c, fun _ h => Bool.noConfusion h⟩, fun _ hi _ => absurd hi (Nat.lt_irrefl 0)⟩
  case limitMatcher =>
    exact .limitMatcher _ c [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide)
      (nil_bounds c) (.nil c)
  case oracleAmm =>
    exact .oracleAmm _ c [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide)
      (nil_bounds c) (.nil c)
  all_goals
    exact .companionNonCpi _ _ c [] [] ByteArray.empty defaultCpiHandler rfl
      (agaveNoCoreCpi_of_accts_eq (by decide) (by decide) (nilTx_accts _ c) (executeChainTxnWithCpi_slot ..))

/-! ### Interleaved traces -/
/-- The chain after running the schedule `ps` (most recent program first) from `witnessDb`. -/
def witnessChain : List Prog → AccountDb
  | [] => witnessDb
  | p :: ps => nilTx p (witnessChain ps)
/-- The log of that run, oldest step first. -/
def witnessLog : List Prog → List StepLog
  | [] => []
  | p :: ps => witnessLog ps ++ [⟨p, witnessChain ps, witnessChain (p :: ps)⟩]
/-- **Every schedule is a compiled trace** from the concrete invariant state. -/
theorem witness_trace (ps : List Prog) :
    CompiledPercolator6Trace concreteTypedWorld (witnessLog ps) witnessDb (witnessChain ps) := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih => exact ih.step (witness_step p _)
/-- **The headline theorems apply**: the end state of every schedule (any interleaving of the eight programs)
    satisfies Core's invariant, keeps the frozen authorities and backs the ledger. -/
theorem witness_end (ps : List Prog) :
    concreteTypedWorld.Inv (witnessChain ps) ∧
    concreteTypedWorld.FrozenAlong StepLog.post (witnessLog ps) witnessDb (witnessChain ps) ∧
    concreteTypedWorld.liabilities (witnessChain ps) = concreteTypedWorld.vaultBal (witnessChain ps) ∧
    concreteTypedWorld.vaultBal (witnessChain ps) ≤ concreteTypedWorld.splBal (witnessChain ps) :=
  have h := compiled_6prog_trace_preserves_core_inv (witness_trace ps) witness_inv
  have v := compiled_6prog_trace_vault_custody (witness_trace ps) witness_inv
  ⟨h.1, h.2.2, v.1, v.2.1⟩

end Percolator.Verify.Promise6ProgRg
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgRg."
