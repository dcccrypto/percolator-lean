import Percolator.Matchers.Proofs.CertBytes.FullCert
import LeanSVM.Verify.Hygiene

/-
  Direct kernel execution of the certified instruction array (`lean-svm#127`, `#339`).
  A concrete run is evaluated by `decide +kernel`, and `rawOutcome_of_run` carries it to the literal
  `.text` bytes through `assemble_sound`, with no source-level (`MatcherFrontendTcb`) premise.
  `runStaysIn` confines every store to non-account memory or one window `[lo, hi)`.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM SBPF Verify Compiler LowerCertificate LowerObservation ExecutionContract Proofs
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramRefinement LeanSVM.Svm

/-- A store `[a, a + n)` lands below account memory or inside `[lo, hi)`. -/
def spanOk (lo hi : Nat) (a : UInt64) (n : Nat) : Bool :=
  decide (a.toNat + n ≤ ACC_MEM_LO.toNat) ||
    (decide (lo ≤ a.toNat) && decide (a.toNat + n ≤ hi) && decide (hi ≤ 2 ^ 64))

/-- The instruction at `s` stores only within `spanOk`, and syscalls are rejected outright. -/
def insnStaysIn (lo hi : Nat) (s : MachineState) : Insn → Bool
  | .stx sz d _ off => spanOk lo hi (s.regs d + signExt16 off) (memSizeNat sz)
  | .stImm sz d off _ => spanOk lo hi (s.regs d + signExt16 off) (memSizeNat sz)
  | .callSyscall _ => false
  | _ => true

/-- Forward check of `insnStaysIn` along the first `n` steps from `s`. -/
def runStaysIn (lo hi : Nat) (insns : Array Insn) (rodata : ByteArray) : Nat → MachineState → Bool
  | 0, _ => true
  | n + 1, s =>
    match machineStep? insns rodata s with
    | none => true
    | some s' =>
      (match insns[s.pc]? with
        | some i => insnStaysIn lo hi s i
        | none => true) && runStaysIn lo hi insns rodata n s'

private theorem store_frame {lo hi : Nat} {mem : UInt64 → UInt8} {a addr val : UInt64} {sz : MemSize}
    (hOk : spanOk lo hi a (memSizeNat sz) = true)
    (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) (hOut : ¬ (lo ≤ addr.toNat ∧ addr.toNat < hi)) :
    storeBytes mem a sz val addr = mem addr := by
  refine storeBytes_eq_outside mem a sz val addr fun k hk hEq => ?_
  have hBig : ACC_MEM_LO.toNat < 2 ^ 64 := ACC_MEM_LO.toNat_lt
  simp only [spanOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hOk
  have hNW : a.toNat + k < 2 ^ 64 ∨ a.toNat + k = addr.toNat := by
    rcases hOk with h | ⟨⟨_, h⟩, h'⟩
    all_goals exact Or.inl (by omega)
  have hk64 : k < 2 ^ 64 := by
    cases sz
    all_goals exact Nat.lt_trans hk (by decide)
  have hLt : a.toNat + k < 2 ^ 64 := by
    rcases hOk with h | ⟨⟨_, h⟩, h'⟩
    all_goals omega
  have hN : addr.toNat = a.toNat + k := by
    rw [hEq, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hLt]
  rcases hOk with h | ⟨⟨h1, h2⟩, _⟩
  · omega
  · exact hOut ⟨by omega, by omega⟩

private theorem applyStraight_mem {lo hi : Nat} {s : MachineState} {i : Insn} {addr : UInt64}
    (hOk : insnStaysIn lo hi s i = true)
    (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) (hOut : ¬ (lo ≤ addr.toNat ∧ addr.toNat < hi)) :
    (applyStraight s i).mem addr = s.mem addr := by
  unfold applyStraight
  dsimp only
  split
  · rfl
  · next m' h =>
    rw [execInsnChecked_ok_eq_execInsn _ _ _ h]
    cases i
    case stx => exact store_frame hOk hAcc hOut
    case stImm => exact store_frame hOk hAcc hOut
    all_goals rfl

private theorem stepAt_mem {lo hi : Nat} {insns : Array Insn} {s : MachineState} {i : Insn}
    {addr : UInt64} (hOk : insnStaysIn lo hi s i = true)
    (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) (hOut : ¬ (lo ≤ addr.toNat ∧ addr.toNat < hi)) :
    (stepAt insns s i).mem addr = s.mem addr := by
  have hJump : ∀ tgt, (jumpTo insns s tgt).mem = s.mem := fun tgt => by
    unfold jumpTo
    split
    all_goals rfl
  cases i
  case ja => exact congrFun (hJump _) addr
  case jccReg =>
    unfold stepAt
    split
    · exact congrFun (hJump _) addr
    · rfl
  case jccImm =>
    unfold stepAt
    split
    · exact congrFun (hJump _) addr
    · rfl
  case callLocal =>
    unfold stepAt
    split
    · rfl
    · split
      all_goals rfl
  case callSyscall => cases hOk
  case exit =>
    unfold stepAt
    split
    all_goals rfl
  all_goals exact applyStraight_mem hOk hAcc hOut

private theorem machineRun_front {insns : Array Insn} {rodata : ByteArray} {s s' : MachineState}
    (h : machineStep? insns rodata s = some s') (n : Nat) :
    machineRun insns rodata (n + 1) s = machineRun insns rodata n s' := by
  rw [Nat.add_comm, SBPF.AssembleBridge.machineRun_add,
    show machineRun insns rodata 1 s = s' by simp only [machineRun, h]]

private theorem machineRun_stuck {insns : Array Insn} {rodata : ByteArray} {s : MachineState}
    (h : machineStep? insns rodata s = none) (n : Nat) : machineRun insns rodata n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [machineRun_succ, ih, h]

/-- Account memory outside the store window is never changed by a checked run. -/
theorem machineRun_mem_of_runStaysIn {lo hi : Nat} {insns : Array Insn} {rodata : ByteArray}
    {addr : UInt64} (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat)
    (hOut : ¬ (lo ≤ addr.toNat ∧ addr.toNat < hi)) (n : Nat) :
    ∀ s : MachineState, runStaysIn lo hi insns rodata n s = true →
      (machineRun insns rodata n s).mem addr = s.mem addr := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro s hRun
    cases hStep : machineStep? insns rodata s with
    | none => rw [machineRun_stuck hStep]
    | some s' =>
      simp only [runStaysIn, hStep, Bool.and_eq_true] at hRun
      rw [machineRun_front hStep, ih s' hRun.2]
      unfold machineStep? at hStep
      split at hStep
      · cases hStep
      · cases hStep
      · split at hStep
        · next hPc =>
          cases hStep
          rw [Array.getElem?_eq_getElem hPc] at hRun
          exact stepAt_mem hRun.1 hAcc hOut
        · cases hStep
          rfl

/-- A checked run whose window `[lo, lo + len)` matches `t` leaves account memory equal to `t`
    inside the window and to the initial machine memory outside it. -/
theorem machineRun_mem_window {lo : UInt64} {len n : Nat} {insns : Array Insn} {rodata : ByteArray}
    {s : MachineState} {t : UInt64 → UInt8} (hFit : lo.toNat + len ≤ 2 ^ 64)
    (hStays : runStaysIn lo.toNat (lo.toNat + len) insns rodata n s = true)
    (hWindow : (List.range len).all (fun i =>
      (machineRun insns rodata n s).mem (lo + UInt64.ofNat i) == t (lo + UInt64.ofNat i)) = true)
    (addr : UInt64) (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) :
    (machineRun insns rodata n s).mem addr =
      if lo.toNat ≤ addr.toNat ∧ addr.toNat < lo.toNat + len then t addr else s.mem addr := by
  split
  · next hIn =>
    have hi : addr.toNat - lo.toNat < len := by omega
    have h := List.all_eq_true.mp hWindow _ (List.mem_range.mpr hi)
    have hAddr : lo + UInt64.ofNat (addr.toNat - lo.toNat) = addr := by
      refine UInt64.toNat_inj.mp ?_
      have hLt := addr.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hAddr] at h
    exact beq_iff_eq.mp h
  · next hIn => exact machineRun_mem_of_runStaysIn hAcc hIn n s hStays

/-- A concrete halting run of the certified instruction array is a `RawOutcome` on the literal
    `.text` bytes of the ELF. -/
theorem rawOutcome_of_run {x : Input} {rc : UInt64} {post : SvmState} (n : Nat)
    (hBridge : fullCert.checkAsmBridge = true) (hRo : x.rodataBase = 0)
    (hMir : ProgramRefinement.RodataMirror x.initMem x.rodataBase fullCert.optReplay.optProg.rodata)
    (hHalt : (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
      (initState x)).status = .halted)
    (hRc : (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
      (initState x)).regs Reg.r0 = rc)
    (hMem : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat →
      (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
        (initState x)).mem addr = post.mem addr) :
    RawOutcome fullCert.elfReplay.textChunk.bytes fullCert.optReplay.optProg.rodata x rc post := by
  simp only [StrictElfDischargeCursor.FullCursorReplayCertificate.checkAsmBridge,
    Bool.and_eq_true] at hBridge
  obtain ⟨⟨⟨⟨hUniq, hRegs⟩, hCall32⟩, hSys⟩, _⟩ := hBridge
  exact RawOutcome.of_machineHalts
    (asm := { bytes := fullCert.elfReplay.textChunk.bytes,
              insnCount := fullCert.elfReplay.textChunk.endPc })
    (roBase := 0)
    (ElfReplay.assemble_of_replay fullCert.elfReplay) hUniq hRegs hCall32 hSys hRo
    (z := ⟨_, _, (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
      (initState x)).host⟩)
    ⟨initState x, _, ⟨rfl, hMir⟩, ⟨n, rfl⟩, hHalt, rfl, rfl, rfl⟩ hRc hMem

/-- `s` with only the window `[lo, lo + len)` of memory taken from `t`. -/
def withWindow (s : SvmState) (lo len : Nat) (t : UInt64 → UInt8) : SvmState :=
  { s with mem := fun a => if lo ≤ a.toNat ∧ a.toNat < lo + len then t a else s.mem a }

/-- `rawOutcome_of_run` for a run whose only account-memory effect is one window matching `t`. -/
theorem rawOutcome_of_window_run {x : Input} {rc lo : UInt64} {len n : Nat} {s : SvmState}
    {t : UInt64 → UInt8} (hInit : x.initMem = s.mem)
    (hBridge : fullCert.checkAsmBridge = true) (hRo : x.rodataBase = 0)
    (hMir : ProgramRefinement.RodataMirror x.initMem x.rodataBase fullCert.optReplay.optProg.rodata)
    (hHalt : (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
      (initState x)).status = .halted)
    (hRc : (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
      (initState x)).regs Reg.r0 = rc)
    (hFit : lo.toNat + len ≤ 2 ^ 64)
    (hStays : runStaysIn lo.toNat (lo.toNat + len) fullCert.machineReplay.whole
      fullCert.optReplay.optProg.rodata n (initState x) = true)
    (hWindow : (List.range len).all (fun i =>
      (machineRun fullCert.machineReplay.whole fullCert.optReplay.optProg.rodata n
        (initState x)).mem (lo + UInt64.ofNat i) == t (lo + UInt64.ofNat i)) = true) :
    RawOutcome fullCert.elfReplay.textChunk.bytes fullCert.optReplay.optProg.rodata x rc
      (withWindow s lo.toNat len t) := by
  refine rawOutcome_of_run n hBridge hRo hMir hHalt hRc fun addr hAcc => ?_
  rw [machineRun_mem_window hFit hStays hWindow addr hAcc]
  change (if _ then _ else x.initMem addr) = (if _ then _ else s.mem addr)
  rw [hInit]

end Percolator.Matchers.Proofs.CertBytes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers.Proofs.CertBytes.rawOutcome_of_run"
