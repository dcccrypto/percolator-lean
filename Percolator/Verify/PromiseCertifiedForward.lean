/-
Handler success lifts to a checked machine run and identical account memory and commit.
The 11 production programs use cursor scratch, EvilMatcher the direct ABI.
The theorems assume a checked artifact or replay with source correspondence, per-input runtime
obligations, commit slot bounds and, for canonical execution, stack agreement. Helper calls
need serializeTxWithCpiSp (see helperCall_serializeTxWithCpi_unsatisfiable).
Section 3 lifts Core runs into typed and interleaved traces. Existence of a successful handler
run and construction of the runtime certificates remain separate obligations.
-/
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.Promise6ProgRg

set_option autoImplicit false
namespace Percolator.Verify.PromiseCertifiedForward
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedIndex
open Percolator.Verify.TypedChainComposition (LiveOp dispatch_eq_route)

/-! ## 1. Entrypoint bodies and opcode routing of the 12 certified targets -/

/-- The source program each certified ELF was compiled from (the body run by `t.entry`). -/
def dispatchOf : CertifiedTarget → Ptr → SolanaM Unit
  | .core => Percolator.Core.dispatch
  | .percolatorVault => PercolatorVault.dispatch
  | .insuranceModule => InsuranceModule.dispatch
  | .rewardModule => RewardModule.dispatch
  | .governanceModule => GovernanceModule.dispatch
  | .incentivesModule => IncentivesModule.dispatch
  | .oracleAdapter => OracleAdapter.dispatch
  | .oracleAmmMatcher => OracleAmmMatcher.dispatch
  | .ewmaOracle => EwmaOracle.dispatch
  | .matcher => Matcher.dispatch
  | .limitMatcher => LimitMatcher.dispatch
  | .evilMatcher => EvilMatcher.handleEvil

/-- Opcode rows `(opcode, handler)` of the ten companion programs that dispatch on the first data byte.
    Core's 21 rows are `LiveOp.code` / `LiveOp.handler`, and `EvilMatcher` has a single body. -/
def table : CertifiedTarget → OpcodeRows
  | .percolatorVault => TypedCertifiedPercolatorVault.rows
  | .insuranceModule => TypedCertifiedInsuranceModule.rows
  | .rewardModule => TypedCertifiedRewardModule.rows
  | .governanceModule => TypedCertifiedGovernanceModule.rows
  | .incentivesModule => TypedCertifiedIncentivesModule.rows
  | .oracleAdapter => TypedCertifiedOracleAdapter.rows
  | .oracleAmmMatcher => TypedCertifiedOracleAmmMatcher.rows
  | .ewmaOracle => TypedCertifiedEwmaOracle.rows
  | .matcher => TypedCertifiedMatcher.rows
  | .limitMatcher => TypedCertifiedLimitMatcher.rows
  | _ => []

/-- `h` is the handler that target `t` routes the parsed input `(input, s)` to. -/
def Routes (t : CertifiedTarget) (input : Ptr) (s : SvmState) (h : Ptr → SolanaM Unit) : Prop :=
  match t with
  | .core => ∃ o : LiveOp, OpcodeInput o.code input s ∧ h = o.handler
  | .evilMatcher => h = EvilMatcher.handleEvil
  | t => ∃ op : UInt8, OpcodeInput op input s ∧ (op, h) ∈ table t

/-- The ten companion dispatchers are definitionally the table interpreter, including their
    individual error codes. Each opcode occurs at most once in its own program. -/
theorem companion_table (t : CertifiedTarget) (hc : t ≠ .core) (he : t ≠ .evilMatcher) :
    (table t |>.map Prod.fst).Nodup ∧ ∃ bad, dispatchOf t = dispatchRows (table t) bad := by
  cases t
  case core => contradiction
  case evilMatcher => contradiction
  case incentivesModule => exact ⟨by decide, IncentivesModule.IErr.badOp, rfl⟩
  case governanceModule => exact ⟨by decide, GovernanceModule.GErr.badOp, rfl⟩
  all_goals exact ⟨by decide, PErr.invalidInstruction, rfl⟩

/-- Every successful dispatch selects a listed handler and conversely, with the same post-state. -/
theorem dispatch_iff_routes {t : CertifiedTarget} {input : Ptr} {s post : SvmState} :
    dispatchOf t input s = .ok () post ↔ ∃ h, Routes t input s h ∧ h input s = .ok () post := by
  by_cases hc : t = .core
  · subst t
    constructor
    · intro run
      obtain ⟨o, n, a, ix, pid, u, parse, len, byte, ok⟩ := TypedChainComposition.dispatch_ok_exists_op run
      cases PureM.parseIxOnly input s _ u parse
      exact ⟨o.handler, ⟨o, ⟨n, a, ix, pid, parse, len, byte⟩, rfl⟩, ok⟩
    · rintro ⟨_, ⟨o, ⟨_, _, _, _, parse, len, byte⟩, rfl⟩, ok⟩
      refine (dispatch_eq_route parse len).trans ?_
      rw [byte]
      cases o
      all_goals exact ok
  by_cases he : t = .evilMatcher
  · subst t
    simp [Routes, dispatchOf]
  obtain ⟨unique, bad, eq⟩ := companion_table t hc he
  rw [eq, dispatchRows_iff unique]
  cases t
  all_goals first | contradiction | rfl

theorem routes_dispatch_ok {t : CertifiedTarget} {input : Ptr} {s post : SvmState} {h : Ptr → SolanaM Unit}
    (hR : Routes t input s h) (hRun : h input s = .ok () post) : dispatchOf t input s = .ok () post :=
  dispatch_iff_routes.mpr ⟨h, hR, hRun⟩

/-- The 59 companion opcode rows plus Core's 21 cover all successful byte-routed dispatches. -/
theorem table_row_count :
    (CertifiedTarget.all.map fun t => (table t).length) = [0, 10, 6, 5, 11, 9, 2, 4, 3, 3, 6, 0] := rfl

/-! ## 2. Handler success implies the certified ELF halts with the same post-state -/

/-- One commit lift for every target with a checked cursor artifact. -/
theorem certified_chain_txn_commit (t : CertifiedTarget) (art : CheckedArtifact t.expectedSize t.expectedDigest) :
    CursorChainCommit art (dispatchOf t) := lift_chain_txn_cursor_to_checked_elf art

section Forward
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
  {h : Ptr → SolanaM Unit}

/-- **Cursor-scratch forward headline** (obligations of the 11 production targets). A handler success lifts to
    the checked ELF: it halts with return code `0`, never traps, is deterministic, and its final account
    memory and observable host state are those of the handler post-state `post`. -/
theorem certified_handler_forward (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x s)
    (hR : Routes t x.ptr s h) (hRun : h x.ptr s = .ok () post) :
    SolanaM.runEntry (dispatchOf t x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  have hOk := routes_dispatch_ok hR hRun
  ⟨runEntry_ok_iff.mpr hOk, checked_cursor_refines_dispatch_ok art obs hOk⟩

/-- **Direct-ABI forward headline** (obligations of `EvilMatcher`): as above, with the final host state
    equal to `post.toMeta` exactly. -/
theorem certified_handler_forward_direct (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (obs : DirectRuntimeObligations art (dispatchOf t) lowerPriv x s)
    (hR : Routes t x.ptr s h) (hRun : h x.ptr s = .ok () post) :
    SolanaM.runEntry (dispatchOf t x.ptr) s = (0, post) ∧ CheckedExactMachineOutcome art x 0 post :=
  have hOk := routes_dispatch_ok hR hRun
  ⟨runEntry_ok_iff.mpr hOk, checked_refines_dispatch_ok art obs hOk⟩

end Forward

section Commit
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input}
  {post : SvmState} {h : Ptr → SolanaM Unit}

/-- **Committed-state forward headline** (cursor-scratch, 11 production targets). For a transaction
    serialized at stack pointer `initSp`, a handler success makes the checked ELF halt and commit exactly the
    handler post-state: the chain written back from
    the machine's final memory is `commitTx c metas signers post`. -/
theorem certified_handler_forward_commit {initSp : UInt64} (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
        commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit
  have hExec : executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpiSp, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Canonical-chain forward headline** (cursor-scratch, 11 production targets). A handler success on
    the canonical `serializeTxWithCpi` state, the state every `executeChainTxnWithCpi` trace theorem of this
    repository is about, makes the checked ELF
    commit exactly that transaction's result. The ELF itself runs on the `initSp` serialization, the two
    runs are tied by the hypothesis `StackSpAccAgreement`. -/
theorem certified_handler_forward_canonical_commit {initSp : UInt64}
    (art : CheckedArtifact t.expectedSize t.expectedDigest) (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hAgree : StackSpAccAgreement (dispatchOf t) ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi)
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_canon_cursor_to_checked_elf art hPtr obs hOk hAgree hFit
  have hExec : executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpi, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Replay-certificate forward headline** (cursor-scratch, 11 production targets). The same committed-state
    statement directly from a `FullCursorReplayCertificate` whose size and digest are the pinned ones of target
    `t`, with the
    source-simulation hypothesis `SourceCorrespondenceOn` instead of a pre-built `CheckedArtifact`. -/
theorem certified_handler_forward_replay_commit (cert : FullCursorReplayCertificate)
    (hRegFacts :
      cert.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts cert.lowerReplay.target)
    (hNarrowFacts :
      cert.lowerReplay.narrowFacts.cert =
        LowerNarrowMask.computeNarrowFacts cert.lowerReplay.target)
    (hSz : cert.expectedSize = t.expectedSize) (hHex : cert.expectedSha256Hex = t.expectedDigest)
    (hSource : SourceCorrespondenceOn RuntimeInputContract (dispatchOf t) cert.lowerReplay.monoProg
      cert.lowerReplay.rodata)
    (hIn : CursorRuntimeInput cert x)
    (contract : RuntimeInputContract x (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec (cert.toCheckedArtifact hRegFacts hNarrowFacts) x a z ∧
      a.elfBytes.size = t.expectedSize ∧ a.sha256Hex = t.expectedDigest ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId (dispatchOf t) hSource hIn contract hSrc hOk hFit
  refine ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hSzE.trans hSz, hSha.trans hHex, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- **Direct-ABI committed-state forward headline** (obligations of `EvilMatcher`): a handler success makes
    the checked ELF halt and commit exactly the handler post-state. -/
theorem certified_handler_forward_direct_commit {initSp : UInt64}
    (art : CheckedArtifact t.expectedSize t.expectedDigest) (hPtr : x.ptr = ACC_MEM_LO)
    (obs : DirectRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_to_checked_elf art hPtr obs hOk hFit
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- **Direct-ABI replay-certificate forward headline** (obligations of `EvilMatcher`), directly from a
    `FullReplayCertificate` of the pinned size and digest and `SourceCorrespondenceOn`. -/
theorem certified_handler_forward_direct_replay_commit (cert : FullReplayCertificate)
    (hSz : cert.expectedSize = t.expectedSize) (hHex : cert.expectedSha256Hex = t.expectedDigest)
    (hSource : SourceCorrespondenceOn RuntimeInputContract (dispatchOf t) cert.lowerReplay.monoProg
      cert.lowerReplay.rodata)
    (hContract : RuntimeInputContract x (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSp : x.initStackSp = sbpfInitStackSp) (hPriv : x.privateRegion = spillRegion cert x)
    (hRodata : RodataMirror x.initMem x.rodataBase cert.optReplay.optProg.rodata)
    (hBelow : x.rodataBase.toNat + cert.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : RuntimeHostSafety.HostRespectsPrivate (spillRegion cert x) x.hostState.cpiHandler
      x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions cert.toLowerEvidence cert.lowerReplay.target
      (abiObservationInput x))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec cert.toCheckedArtifact x a z ∧
      a.elfBytes.size = t.expectedSize ∧ a.sha256Hex = t.expectedDigest ∧ z.finalHost = post.toMeta ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hExec, hHost, hCommit⟩ := fullReplay_chain_step cert c progId (dispatchOf t) hSource hContract
    hSp hPriv hRodata hBelow hCpiPriv hLower hOk hFit
  refine ⟨a, z, hExec, hExec.2.1.trans hSz, hExec.2.2.1.trans hHex, hHost, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, hOk]

end Commit

/-! ## 3. Certified Core traces: protocol safety of the checked Core ELF with no `WaveHandlers` premise -/

section CoreTrace
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_compiled_trace_preserves_globalInv
  core_compiled_trace_no_unauthorized_outflow)
variable (art : CheckedArtifact CertifiedTarget.core.expectedSize CertifiedTarget.core.expectedDigest)
  (w : TypedWorld)

/-- `c'` is the chain committed from `c` by a halting, fault-free run `(a, z)` of the checked Core ELF `art` on
    a Core transaction that succeeds on the canonical `serializeTxWithCpi` state. The conjuncts after
    `CheckedElfExec` are the ASSUMED per-transaction obligations: the cursor-scratch runtime obligations on the
    `initSp` serialization, `StackSpAccAgreement`, `CommitSlotsInAccMem`, and the transaction-level premises of
    `typed_of_exec` (bounds, CPI policy, Token-2022 guard, signers, vault scope). -/
def CertifiedCoreExec (c c' : AccountDb) : Prop :=
  ∃ (lowerPriv : Input → Ptr → Prop) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (initSp : UInt64) (x : Input) (sPost : SvmState) (a : LoadedArtifact) (z : Output),
    CheckedElfExec art x a z ∧ x.ptr = ACC_MEM_LO ∧
    CheckedCursorRuntimeObligations art Percolator.Core.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp) ∧
    StackSpAccAgreement Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi)
      (serializeTxWithCpiSp c metas signers ix w.progId hCpi initSp) ∧
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost ∧
    CommitSlotsInAccMem c metas signers sPost ∧ AgaveTxBounds c metas signers ix ∧
    CpiPolicyAgave w.progId hCpi ∧ Token2022NoOwnerEscalation w.progId hCpi ∧
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers ∧
    w.TxVaultScope c metas signers ix hCpi ∧ c' = commitTx c metas signers (machineSvmState z)

/-- **Any halting run of the checked Core ELF commits the canonical Core transaction.** The witness `(a, z)`
    inside `CertifiedCoreExec` is arbitrary: machine determinism identifies its output with the one the
    refinement produces, so the committed chain is `executeChainTxnWithCpi` of the transaction. -/
theorem certified_core_exec_commit {c c' : AccountDb} (h : CertifiedCoreExec art w c c') :
    ∃ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler),
      c' = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      AgaveTxBounds c metas signers ix ∧ CpiPolicyAgave w.progId hCpi ∧
      Token2022NoOwnerEscalation w.progId hCpi ∧
      ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers ∧
      w.TxVaultScope c metas signers ix hCpi := by
  obtain ⟨_, metas, signers, ix, hCpi, _, _, _, _, z, hExec, hPtr, obs, hSp, hOk, hFit, hB, hPol, h22, hSign,
    hScope, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hCommit, _, hDet⟩ :=
    lift_chain_txn_canon_cursor_to_checked_elf art hPtr obs hOk hSp hFit
  obtain rfl := hDet z hExec.2.2.2.2.1
  exact ⟨metas, signers, ix, hCpi, hCommit, hB, hPol, h22, hSign, hScope⟩

/-- A certified Core ELF transaction is a typed Core step (`TypedChainComposition`). -/
theorem certified_core_exec_typed_step {c c' : AccountDb} (h : CertifiedCoreExec art w c c') :
    ∃ k, TypedChainStep w k c c' := by
  obtain ⟨_, _, _, _, rfl, hB, hPol, h22, hSign, hScope⟩ := certified_core_exec_commit art w h
  exact typed_of_exec w hB hPol h22 hSign hScope

/-- A certified Core ELF transaction is a `.core` step of the compiled rely-guarantee (`Promise6ProgRg`), so
    `compiled_6prog_trace_preserves_core_inv` and `compiled_6prog_trace_vault_custody` cover interleavings with
    the companion programs whose Core transactions ran on the checked ELF. -/
theorem certified_core_exec_6prog_step {c c' : AccountDb} (h : CertifiedCoreExec art w c c') :
    Promise6ProgRg.CompiledPercolator6Step w .core c c' := by
  obtain ⟨_, _, _, _, rfl, hB, hPol, h22, hSign, hScope⟩ := certified_core_exec_commit art w h
  exact .core c _ _ _ _ hB hPol h22 hSign hScope

/-- A chain history `c0 → cN` in which every successful Core transaction is a run of the checked Core ELF
    (`exec`) and every other step is an idle typed step: a clock tick, another program, or a failed Core
    transaction (`idle`). `steps` records the `(pre, post)` chain of each step in order. -/
inductive CertifiedCoreTrace : List (AccountDb × AccountDb) → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : CertifiedCoreTrace [] c c
  | idle {steps : List (AccountDb × AccountDb)} {c0 c1 c2 : AccountDb} (tr : CertifiedCoreTrace steps c0 c1)
      (h : TypedChainStep w .idle c1 c2) : CertifiedCoreTrace (steps ++ [(c1, c2)]) c0 c2
  | exec {steps : List (AccountDb × AccountDb)} {c0 c1 c2 : AccountDb} (tr : CertifiedCoreTrace steps c0 c1)
      (h : CertifiedCoreExec art w c1 c2) : CertifiedCoreTrace (steps ++ [(c1, c2)]) c0 c2

variable {art w} {steps : List (AccountDb × AccountDb)} {c0 cN : AccountDb}

/-- Every certified Core trace is a `TypedChainTrace` with the same `(pre, post)` steps. -/
theorem certified_core_trace_typed (tr : CertifiedCoreTrace art w steps c0 cN) :
    ∃ log, TypedChainTrace w log c0 cN ∧ log.map (fun r => (r.pre, r.post)) = steps := by
  induction tr with
  | refl c => exact ⟨[], .refl c, rfl⟩
  | idle _ h ih =>
    obtain ⟨log, htr, hmap⟩ := ih
    exact ⟨_, htr.step h, by simp [hmap]⟩
  | exec _ h ih =>
    obtain ⟨log, htr, hmap⟩ := ih
    obtain ⟨k, hk⟩ := certified_core_exec_typed_step art w h
    exact ⟨_, htr.step hk, by simp [hmap]⟩

/-- **Certified Core traces preserve the global invariant, with no `WaveHandlers` premise**
    (`core_compiled_trace_preserves_globalInv` on the checked Core ELF). -/
theorem certified_core_trace_preserves_globalInv (tr : CertifiedCoreTrace art w steps c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.FrozenAlong Prod.snd steps c0 cN := by
  obtain ⟨log, trace, rfl⟩ := certified_core_trace_typed tr
  simpa only [TypedWorld.FrozenAlong, List.forall_mem_map] using core_compiled_trace_preserves_globalInv trace h0

/-- **No unauthorized outflow on certified Core traces, with no `WaveHandlers` premise**
    (`core_compiled_trace_no_unauthorized_outflow` on the checked Core ELF): a step that lowers the vault's SPL
    balance is a live Core step of one of the five outflow opcodes. -/
theorem certified_core_trace_no_unauthorized_outflow (tr : CertifiedCoreTrace art w steps c0 cN)
    (h0 : w.Inv c0) : ∀ p ∈ steps, w.splBal p.2 < w.splBal p.1 →
      ∃ o : LiveOp, TypedChainStep w (.live o) p.1 p.2 ∧
        (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) := by
  obtain ⟨log, htr, rfl⟩ := certified_core_trace_typed tr
  intro p hp hlt
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨o, hk, hCode⟩ := core_compiled_trace_no_unauthorized_outflow htr h0 r hr hlt
  exact ⟨o, hk ▸ typedChainTrace_steps htr r hr, hCode⟩

end CoreTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCertifiedForward."

end Percolator.Verify.PromiseCertifiedForward
