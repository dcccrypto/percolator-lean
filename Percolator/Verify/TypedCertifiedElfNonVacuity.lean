import LeanSVM.Verify.CheckedDispatch

/-!
Non-vacuity witness for `CheckedDispatch` on helper-calling programs (`depth ≥ 1`).
Proves `serializeTxWithCpiSp` at `initSp = STACK_MEM_LO + 4096` is jointly satisfiable with
`validateMachineProgram = true`, `InputRep`, and `RuntimeAdmissibility` on a concrete
helper-calling IR program (`depth = 1`), while `serializeTxWithCpi` (`STACK_MEM_HI`) is
provably unsatisfiable.
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedElfNonVacuity
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Verify.CheckedDispatch
def helperFunc : Func :=
  { name := "helper", labelPrefix := "helper", isEntry := false, params := #[],
    blocks := #[{ id := 0, params := #[], stmts := #[.constImm 1 0], term := .ret 1 }],
    stackAllocBytes := 0, nextVReg := 2 }
def entryFunc : Func :=
  { name := "entrypoint", labelPrefix := "entrypoint", isEntry := true, params := #[0],
    blocks := #[{ id := 0, params := #[], stmts := #[.call (some 1) "helper" #[]], term := .ret 1 }],
    stackAllocBytes := 0, nextVReg := 2 }
def helperCallProg : Program :=
  { entry := entryFunc, helpers := #[helperFunc], rodata := ByteArray.empty }
def entryCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := entryFunc
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := entryFunc.blocks
      locs := CertifiedEndToEnd.constantResult.entryCert.alloc.locs.insert 1 (.reg .r1) } }
def helperCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := helperFunc
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := helperFunc.blocks } }

/-- Whole-program static machine validation holds for `helperCallProg` (`depth = 1`). -/
theorem helperCall_machine_checked :
    validateMachineProgram helperCallProg entryCert [helperCert] = true := by
  cbv
def sampleChain : Chain := { accts := fun _ => none }
def sampleInitSp : UInt64 := STACK_MEM_LO + 4096
def sampleStateSp : SvmState :=
  serializeTxWithCpiSp sampleChain [] [] ByteArray.empty Pubkey.zero defaultCpiHandler sampleInitSp
def sampleStateHi : SvmState :=
  serializeTxWithCpi sampleChain [] [] ByteArray.empty Pubkey.zero defaultCpiHandler
def sampleInput : Input :=
  Input.ofSvmState ACC_MEM_LO sampleStateSp sampleInitSp 0 (fun _ => False)
def HelperReachInv (x : Input) (f : Func) (fc : FuncCert) (d : Nat)
    (saved : List (UInt64 × Nat × Nat)) (loc : Location) (ir : IRState) : Prop :=
  (f = entryFunc ∧ fc = entryCert ∧ d = 0 ∧ saved = [] ∧ ir.stackPtr = x.initStackSp ∧
    (loc = .block 0 ∨ loc = .stmts [.call (some 1) "helper" #[]] ∨ loc = .stmts [])) ∨
  (f = helperFunc ∧ fc = helperCert ∧ d = 1 ∧
    saved = [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] ∧
    ir.stackPtr = x.initStackSp + 4096 ∧
    (loc = .block 0 ∨ loc = .stmts [.constImm 1 0] ∨ loc = .stmts []))
private theorem helperCall_reach_inv {x f fc d saved loc ir env}
    (h : Reach helperCallProg entryCert [helperCert] x f fc d saved loc ir env) :
    HelperReachInv x f fc d saved loc ir := by
  induction h with
  | entry => exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩ | ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩
    all_goals try first | cases h1 | cases h2
    · cases h0
      change some entryFunc.blocks[0] = _ at hb
      cases hb
      exact Or.inl ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inl rfl)⟩
    · cases h0
      change some helperFunc.blocks[0] = _ at hb
      cases hb
      exact Or.inr ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inl rfl)⟩
  | plain _ he ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩ | ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩
    all_goals try first | cases h0 | cases h2
    · cases h1
      cases he
    · cases h1
      cases he
      exact Or.inr ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inr rfl)⟩
  | syscall _ _ ih =>
    rcases ih with ⟨_, _, _, _, _, h0 | h1 | h2⟩ | ⟨_, _, _, _, _, h0 | h1 | h2⟩
    all_goals first | cases h0 | cases h1 | cases h2
  | callee _ hf _ hcm _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩ | ⟨rfl, rfl, rfl, rfl, _, h0 | h1 | h2⟩
    all_goals try first | cases h0 | cases h2
    · cases h1
      simp only [helperCallProg, findHelper?, helperFunc, List.find?_cons, beq_self_eq_true,
        Option.some.injEq] at hf
      subst hf
      have hce := List.mem_singleton.mp hcm
      subst hce
      exact Or.inr ⟨rfl, rfl, rfl, by rw [hsp], by
        rw [hsp]
        rfl, Or.inl rfl⟩
    · cases h1
  | resume _ _ _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, h0 | h1 | h2⟩ | ⟨rfl, rfl, rfl, rfl, _, h0 | h1 | h2⟩
    all_goals try first | cases h0 | cases h2
    · cases h1
      exact Or.inl ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inr rfl)⟩
    · cases h1
  | jump _ hb _ hj _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, _, h0 | h1 | h2⟩ | ⟨rfl, rfl, rfl, rfl, _, h0 | h1 | h2⟩
    all_goals try first | cases h1 | cases h2
    · cases h0
      change some entryFunc.blocks[0] = _ at hb
      cases hb
      cases hj
    · cases h0
      change some helperFunc.blocks[0] = _ at hb
      cases hb
      cases hj

/-- Concrete witness that `helperCallProg` genuinely reaches helper call depth `d = 1`. -/
theorem helperCall_reaches_depth_one (x : Input) :
    ∃ loc ir env,
      Reach helperCallProg entryCert [helperCert] x helperFunc helperCert 1
        [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] loc ir env :=
  ⟨.block 0, _, x.hostState,
    Reach.callee (Reach.body (b := entryFunc.blocks[0]) Reach.entry rfl)
      (by simp [helperCallProg, findHelper?, helperFunc]) rfl (List.mem_singleton.mpr rfl) rfl⟩

/-- Non-vacuity theorem: `validateMachineProgram = true`, `InputRep`, and `RuntimeAdmissibility`
are jointly satisfiable on `serializeTxWithCpiSp` (`initSp = STACK_MEM_LO + 4096`). -/
theorem helperCall_serializeTxWithCpiSp_satisfiable :
    validateMachineProgram helperCallProg entryCert [helperCert] = true ∧
      InputRep sampleInput sampleStateSp ∧
      RuntimeAdmissibility helperCallProg entryCert [helperCert] sampleInput := by
  refine ⟨helperCall_machine_checked, ⟨rfl, rfl, rfl⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, fun _ _ hp => hp,
     fun i hi => by
       change i < 0 at hi
       omega, ?_, ?_, ?_⟩⟩
  · intro f fc d saved loc ir env hr
    rcases helperCall_reach_inv hr with
      ⟨rfl, rfl, rfl, rfl, hsp, _⟩ | ⟨rfl, rfl, rfl, rfl, hsp, _⟩
    · exact ⟨by simpa using hsp, by decide, by decide, hsp ▸ by decide, hsp ▸ by decide,
        fun a ha => False.elim (empty_spill ir.stackPtr a ha), fun _ hf => nomatch hf⟩
    · exact ⟨by simpa using hsp, by decide, by decide, hsp ▸ by decide, hsp ▸ by decide,
        fun a ha => False.elim (empty_spill ir.stackPtr a ha),
        fun _ _ a ha => False.elim (empty_spill ir.stackPtr a ha)⟩
  · intro f fc d saved D stmt ss ir env hr
    rcases helperCall_reach_inv hr.toReach with ⟨_, _, _, _, _, h0 | h1 | h2⟩ | ⟨_, _, _, _, _, h0 | h1 | h2⟩
    all_goals try cases h0
    all_goals try cases h2
    all_goals cases h1
    all_goals trivial
  · intro f fc d saved dst sym args ss D ir env hr
    rcases helperCall_reach_inv hr.toReach with ⟨_, _, _, _, _, h0 | h1 | h2⟩ | ⟨_, _, _, _, _, h0 | h1 | h2⟩
    all_goals first | cases h0 | cases h1 | cases h2

/-- Regression witness: `serializeTxWithCpi` (`STACK_MEM_HI`) is provably unsatisfiable on
helper-calling programs (`depth ≥ 1`). -/
theorem helperCall_serializeTxWithCpi_unsatisfiable (x : Input)
    (hRep : InputRep x sampleStateHi) :
    ¬ RuntimeAdmissibility helperCallProg entryCert [helperCert] x := by
  intro hAdm
  obtain ⟨loc, ir, env, hr⟩ := helperCall_reaches_depth_one x
  have hf := hAdm.frame helperFunc helperCert 1
    [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] loc ir env hr
  have hHi := hf.2.2.2.2.1
  rw [hf.1, hRep.2.1] at hHi
  exact absurd hHi (by decide)

/-! ### Zero-Premise End-to-End ELF Discharge Witnesses (Issue #169) -/

/-- Zero-premise, zero-`Lean.Environment` end-to-end `.direct` ELF discharge witness
    via `StrictElfDischarge.witness_strict_discharge`. -/
theorem direct_strict_discharge_nonvacuous (progId : Pubkey) :
    StrictElfDischarge.StrictDischargeSpec
      StrictElfDischarge.witnessFullCert progId EntrypointSemantics.constOkEntry :=
  StrictElfDischarge.witness_strict_discharge progId

/-- Concrete zero-premise `.direct` execution witness: the kernel-checked ELF halts on an
    Agave-serialized transaction with `retCode = 0`, exact host state, exact account bytes,
    and fault freedom. -/
theorem direct_concrete_tx_halts_nonvacuous (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 backendPrivate
    ∃ (a : LoadedArtifact) (z : LowerObservation.Output),
      a.elfBytes = StrictElfDischarge.witnessElf ∧
      ArtifactBinding a StrictElfDischarge.witnessInsns ByteArray.empty ∧
      ProgramMachine.MachineHalts StrictElfDischarge.witnessInsns ByteArray.empty x z ∧
      z.retCode = 0 ∧ z.finalHost = s.toMeta ∧
      AccMemEq (machineSvmState z) s ∧
      (∀ n, (ProgramMachine.machineRun StrictElfDischarge.witnessInsns ByteArray.empty n
        (ProgramMachine.initState x)).status ≠ .trapped) :=
  StrictElfDischarge.witness_concrete_tx_halts progId

/-- Zero-premise, zero-`Lean.Environment` end-to-end `.cursorScratch` ELF discharge witness
    with positive stack frame allocation (`stackAllocBytes = 16 > 0`) via
    `StrictElfDischargeCursor.witness_cursor_strict_discharge`. -/
theorem cursor_strict_discharge_nonvacuous (progId : Pubkey) :
    0 < StrictElfDischargeCursor.witnessFullCursorCert.optReplay.optProg.entry.stackAllocBytes ∧
    StrictElfDischargeCursor.StrictCursorDischargeSpec
      StrictElfDischargeCursor.witnessFullCursorCert rfl rfl progId
      StrictElfDischargeCursor.allocOkEntry :=
  ⟨by decide, StrictElfDischargeCursor.witness_cursor_strict_discharge progId⟩

/-- Concrete zero-premise `.cursorScratch` execution witness (`stackAllocBytes = 16 > 0`):
    discharges `CheckedCursorRuntimeObligations` and proves the emitted sBPF ELF halts on an
    Agave-serialized transaction with `retCode = 0`, matching `observeHost`, exact account bytes,
    and fault freedom. -/
theorem cursor_concrete_tx_halts_nonvacuous (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let priv := StrictElfDischargeCursor.cursorSpillPriv
      StrictElfDischargeCursor.cursorWitnessProg StrictElfDischargeCursor.cursorWitnessBundle.frame
      StrictElfDischargeCursor.cursorWitnessMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    let post := { s with stackSp := s.stackSp - LowerStackAlloc.sourceAlign8 8 }
    0 < StrictElfDischargeCursor.witnessFullCursorCert.optReplay.optProg.entry.stackAllocBytes ∧
    ∃ (a : LoadedArtifact) (z : LowerObservation.Output),
      CheckedCursorRuntimeObligations
        (StrictElfDischargeCursor.witnessFullCursorCert.toCheckedArtifact rfl rfl)
        StrictElfDischargeCursor.allocOkEntry
        (LowerReachSafety.lowerPrivate StrictElfDischargeCursor.cursorWitnessLowerReplay.ctx) x s ∧
      a.elfBytes = StrictElfDischargeCursor.cursorWitnessElf ∧
      ArtifactBinding a StrictElfDischargeCursor.cursorWitnessInsns ByteArray.empty ∧
      ProgramMachine.MachineHalts StrictElfDischargeCursor.cursorWitnessInsns ByteArray.empty x z ∧
      z.retCode = 0 ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      AccMemEq (machineSvmState z) post ∧
      (∀ n, (ProgramMachine.machineRun StrictElfDischargeCursor.cursorWitnessInsns ByteArray.empty n
        (ProgramMachine.initState x)).status ≠ .trapped) :=
  ⟨by decide, StrictElfDischargeCursor.witness_cursor_concrete_tx_halts progId⟩

end Percolator.Verify.TypedCertifiedElfNonVacuity
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedElfNonVacuity."
