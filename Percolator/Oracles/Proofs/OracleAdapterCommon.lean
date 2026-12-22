import Percolator.Oracles.Audit.OracleAdapter
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.InputCpiSpecs

/-!
# Percolator.Oracles.Proofs.OracleAdapterCommon

Shared kernel-pure helpers for both `OracleAdapter` and `EwmaOracle` proofs under
`AgaveTxBounds`: instruction readbacks, `getClockSlotAndTs` framing & trace safety,
`parseOracleFeed` pre-CPI trace safety, and `OracleAdapter` unknown-op rejection.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

theorem exec_err_accts {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : Percolator.OracleAdapter.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts := by
  simp [adapterOk, runAdapter, Contract.succeeded, executeChainTxn, hErr]

theorem u64_or4_ne_zero_iff (w0 w1 w2 w3 : UInt64) :
    (w0 ||| w1 ||| w2 ||| w3) ≠ 0 ↔ Pubkey.mk w0 w1 w2 w3 ≠ Pubkey.zero := by
  constructor
  · intro h hz
    cases hz
    exact h rfl
  · intro h hz
    apply h
    have hb : (w0.toBitVec ||| w1.toBitVec ||| w2.toBitVec ||| w3.toBitVec) = 0 := by
      have := congrArg UInt64.toBitVec hz
      simpa [UInt64.toBitVec_or] using this
    have h0 : w0 = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (fun x => x.getLsbD i) hb
      simp at hi
      simp [hi.1.1.1])
    have h1 : w1 = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (fun x => x.getLsbD i) hb
      simp at hi
      simp [hi.1.1.2])
    have h2 : w2 = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (fun x => x.getLsbD i) hb
      simp at hi
      simp [hi.1.2])
    have h3 : w3 = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (fun x => x.getLsbD i) hb
      simp at hi
      simp [hi.2])
    subst h0 h1 h2 h3
    rfl

private theorem ptr_add_nat_add (base : Ptr) (off d : Nat) (hNo : base.toNat + off + d < 2 ^ 64) :
    base + UInt64.ofNat off + UInt64.ofNat d = base + UInt64.ofNat (off + d) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ixBase_toNat {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) :
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
  have hv := hB.valid_input pid
  have hNo := hB.2.2
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    have h1 := hv.accPtr_toNat (k := (txAccSpecs c ms sg).length) (Nat.le_refl _)
    have hOff : accOffsetNat (txAccSpecs c ms sg) (txAccSpecs c ms sg).length =
        totalAccsBytes (txAccSpecs c ms sg) := by
      have hGen : ∀ (l : List SerializedAccSpec), accOffsetNat l l.length = totalAccsBytes l := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          change x.stride.toNat + accOffsetNat xs xs.length = x.stride.toNat + totalAccsBytes xs
          rw [ih]
      exact hGen _
    simpa [afterAccsPtr, hOff] using h1
  have h8 : (8 : UInt64).toNat = 8 := by decide
  rw [UInt64.toNat_add, hAfter, h8, Nat.mod_eq_of_lt (by omega)]

theorem ix_readU8 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off < ix.size) :
    (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off :=
  serializeTx_ix_byte c ms sg ix pid hB.2.2 hFit

theorem ix_readU16 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off + 2 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU16
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU16 ix off := by
  have hNo := hB.2.2
  have hBase := ixBase_toNat (pid := pid) hB
  have e1 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 1 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1) :=
    ptr_add_nat_add _ off 1 (by omega)
  unfold SvmState.readU16 byteArrayReadU16
  rw [e1, ix_readU8 hB (by omega), ix_readU8 hB (by omega)]

theorem ix_readU32 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off + 4 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU32
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU32 ix off := by
  have hNo := hB.2.2
  have hBase := ixBase_toNat (pid := pid) hB
  have e1 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 1 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1) :=
    ptr_add_nat_add _ off 1 (by omega)
  have e2 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 2 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 2) :=
    ptr_add_nat_add _ off 2 (by omega)
  have e3 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 3 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 3) :=
    ptr_add_nat_add _ off 3 (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  rw [e1, e2, e3, ix_readU8 hB (by omega), ix_readU8 hB (by omega),
    ix_readU8 hB (by omega), ix_readU8 hB (by omega)]

theorem ix_readU64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off + 8 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hNo := hB.2.2
  have hBase := ixBase_toNat (pid := pid) hB
  have e4 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 4) :=
    ptr_add_nat_add _ off 4 (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  rw [e4, ix_readU32 hB (by omega), ix_readU32 hB (by omega)]

theorem ix_readPubkey {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off + 32 ≤ ix.size) :
    readPubkey (serializeTx c ms sg ix pid)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadPubkey ix off := by
  have hNo := hB.2.2
  have hBase := ixBase_toNat (pid := pid) hB
  have e8 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 8 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 8) :=
    ptr_add_nat_add _ off 8 (by omega)
  have e16 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 16 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 16) :=
    ptr_add_nat_add _ off 16 (by omega)
  have e24 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 24 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 24) :=
    ptr_add_nat_add _ off 24 (by omega)
  unfold readPubkey byteArrayReadPubkey
  rw [e8, e16, e24, ix_readU64 hB (by omega), ix_readU64 hB (by omega),
    ix_readU64 hB (by omega), ix_readU64 hB (by omega)]

theorem some_of_size_pos {c : Chain} {k : Pubkey} {n : Nat}
    (hPos : 0 < n) (hSz : (c.acctOrEmpty k).data.size = n) :
    ∃ a, c.accts k = some a := by
  cases h : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, h] at hSz
    omega
  | some a => exact ⟨a, rfl⟩

theorem validAdapterSize_cases {n : Nat} (hLe : n < 2 ^ 64)
    (h : validAdapterSize (UInt64.ofNat n) = true) :
    n = 312 ∨ n = 328 := by
  unfold validAdapterSize at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h1 | h2
  · left
    have := congrArg UInt64.toNat h1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLe] at this
    exact this
  · right
    have := congrArg UInt64.toNat h2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLe] at this
    exact this

theorem dispatch_with_eq_op {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    let s0 := { serializeTx c ms sg ix pid with cpiHandler := cpiH }
    Percolator.OracleAdapter.dispatch ACC_MEM_LO s0 =
      if byteArrayRead ix 0 == 0 then handleInitAdapter ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 1 then handleCrank ACC_MEM_LO s0
      else .err PErr.invalidInstruction s0 := by
  intro s0
  have hv := hB.valid_input_withCpi pid cpiH
  have hParse := hv.parseIxOnly_valid
  have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by
        have := hB.2.2
        omega)
  have hGe1 : decide ((1 : UInt64) ≤ UInt64.ofNat ix.size) = true := by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    rw [hIxLen, h1]
    exact hPos
  have hOp : s0.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
    have hEq := ix_readU8 (pid := pid) hB hPos
    simpa [s0] using hEq
  have hParse0 : Input.parseIxOnly ACC_MEM_LO s0 =
      SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
        ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) s0 := hParse
  unfold Percolator.OracleAdapter.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse0, SolanaM.require, ge_iff_le,
    hGe1, ↓reduceIte, loadU8, rawLoadU8, SvmState.readU8, hOp, SolanaM.pure]
  split
  · rfl
  · split
    · rfl
    · rfl

theorem adapterUnknownOpRejects_proved : AdapterUnknownOpRejects := by
  intro c pid ms sg ix cpiH hB hBad
  have hForCpi : ∀ hC : VerifyCpiHandler,
      ∃ e t, adapterDispatchWith c pid ms sg ix hC = .err e t ∧ t.cpiTrace = [] := by
    intro hC
    have hv := hB.valid_input_withCpi pid hC
    have hParse : Input.parseIxOnly ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := hC } =
        SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
          ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len :=
              UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
          { serializeTx c ms sg ix pid with cpiHandler := hC } := hv.parseIxOnly_valid
    rcases hBad with hZero | hGe2
    · refine ⟨Err.invalidInstructionData, { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold adapterDispatchWith Percolator.OracleAdapter.dispatch
      have h0 : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = false := by
        rw [hZero]
        decide
      simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, h0,
        Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    · have hPos : 0 < ix.size := by
        cases hSz : ix.size with
        | zero =>
          have hB0 : byteArrayRead ix 0 = 0 := by
            unfold byteArrayRead
            simp [hSz]
          rw [hB0] at hGe2
          exact absurd hGe2 (by decide)
        | succ _ => exact Nat.succ_pos _
      have hDisp := dispatch_with_eq_op (pid := pid) (cpiH := hC) hB hPos
      have hNe0 : (byteArrayRead ix 0 == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe2
        exact absurd hGe2 (by decide)
      have hNe1 : (byteArrayRead ix 0 == 1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        rw [h] at hGe2
        exact absurd hGe2 (by decide)
      refine ⟨PErr.invalidInstruction, { serializeTx c ms sg ix pid with cpiHandler := hC }, ?_, rfl⟩
      unfold adapterDispatchWith
      rw [hDisp, hNe0, hNe1]
      rfl
  obtain ⟨e, t, hErr, hTr⟩ := hForCpi cpiH
  obtain ⟨eD, tD, hErrD, _⟩ := hForCpi defaultCpiHandler
  have hDef : Percolator.OracleAdapter.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err eD tD := by
    simpa [adapterDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, exec_err_accts hDef⟩

private theorem getClockSlotAndTs_ok_core
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpiH : VerifyCpiHandler} {sl ts : UInt64} {s1 : SvmState}
    (hClk : getClockSlotAndTs { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok (sl, ts) s1) :
    sl = c.slot ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c ms sg ix pid).mem x := by
  have hSp : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp = STACK_MEM_HI := rfl
  have hSpLo : 40 ≤ ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat := by
    rw [hSp]
    decide
  unfold getClockSlotAndTs at hClk
  svm_symexec hClk
  have hBufEq : buf = STACK_MEM_HI - 40 := by
    rw [← hSp]
    exact hbuf
  have hBufNe : buf ≠ 0 := by
    rw [hBufEq]
    decide
  rcases hclock_1 with ⟨h0, _⟩ | ⟨_, _, _, _, hSl, _⟩
  · exact False.elim (hBufNe h0)
  · refine ⟨?_, ?_⟩
    · have hSl0 : sl = s1.readU64 (buf + 0) := congrArg Prod.fst hret
      rw [hSl0, UInt64.add_zero, hSl, hs₁, withStackSp_slot]
      rfl
    · intro x hx
      apply hframe.1 x
      intro hW
      have hHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have hBufLt : buf.toNat + 40 < ACC_MEM_LO.toNat := by
        rw [hBufEq]
        decide
      rcases hW with h1 | h2
      · have h1' : x.toNat < STACK_MEM_HI.toNat := h1
        omega
      · unfold WSpan at h2
        have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
        omega

/-- A `SolanaM` action that never invokes CPI (preserves `cpiTrace` on both `.ok` and `.err`). -/
def CpiFree {α : Type} (m : SolanaM α) : Prop :=
  ∀ s, (∀ a u, m s = .ok a u → u.cpiTrace = s.cpiTrace) ∧
       (∀ e u, m s = .err e u → u.cpiTrace = s.cpiTrace)

theorem CpiFree.pure {α : Type} (a : α) : CpiFree (Pure.pure a : SolanaM α) := by
  intro s
  constructor
  · intro _ _ h
    cases h
    rfl
  · intro _ _ h
    cases h

theorem CpiFree.fail {α : Type} (e : UInt64) : CpiFree (SolanaM.fail e : SolanaM α) := by
  intro s
  constructor
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h
    rfl

theorem CpiFree.require (c : Bool) (e : UInt64) : CpiFree (SolanaM.require c e) := by
  intro s
  cases c
  · constructor
    · intro _ _ h
      cases h
    · intro _ _ h
      cases h
      rfl
  · constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h

theorem CpiFree.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hm : CpiFree m) (hk : ∀ a, CpiFree (k a)) : CpiFree (m >>= k) := by
  intro s
  constructor
  · intro b u h
    cases h1 : m s with
    | err e1 s1 => simp [Bind.bind, SolanaM.bind, h1] at h
    | ok a1 s1 =>
      simp only [Bind.bind, SolanaM.bind, h1] at h
      exact ((hk a1 s1).1 b u h).trans ((hm s).1 a1 s1 h1)
  · intro e u h
    cases h1 : m s with
    | err e1 s1 =>
      simp only [Bind.bind, SolanaM.bind, h1] at h
      have hEq : s1 = u := by
        cases h
        rfl
      rw [← hEq]
      exact (hm s).2 e1 s1 h1
    | ok a1 s1 =>
      simp only [Bind.bind, SolanaM.bind, h1] at h
      exact ((hk a1 s1).2 e u h).trans ((hm s).1 a1 s1 h1)

theorem CpiFree.ite {α : Type} {p : Prop} [Decidable p] {t f : SolanaM α}
    (ht : CpiFree t) (hf : CpiFree f) : CpiFree (if p then t else f) := by
  split
  · exact ht
  · exact hf

theorem CpiFree.of_pure {α : Type} {m : SolanaM α}
    (hP : ∀ s, ∃ a, m s = .ok a s) : CpiFree m := by
  intro s
  obtain ⟨a, ha⟩ := hP s
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
  · rw [ha] at h
    cases h
    rfl
  · rw [ha] at h
    cases h

theorem CpiFree.pubkeyEq (p q : Ptr) : CpiFree (LeanSVM.pubkeyEq p q) := by
  intro s
  constructor
  · intro b u h
    rw [((pubkeyEq_ok_iff p q b s u).mp h).2]
  · intro e u h
    have hOk := (pubkeyEq_ok_iff p q (decide (readPubkey s p = readPubkey s q)) s s).mpr ⟨rfl, rfl⟩
    rw [hOk] at h
    cases h

theorem CpiFree.loadU8 (p o : Ptr) : CpiFree (loadU8 p o) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

theorem CpiFree.loadU16 (p o : Ptr) : CpiFree (loadU16 p o) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

theorem CpiFree.loadU32 (p o : Ptr) : CpiFree (loadU32 p o) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

theorem CpiFree.loadU64 (p o : Ptr) : CpiFree (loadU64 p o) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

theorem CpiFree.dataLen (v : AccountView) : CpiFree (AccountView.dataLen v) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

theorem CpiFree.mulDiv64 (a b d : UInt64) : CpiFree (LeanSVM.Math.mulDiv64 a b d) := by
  intro s
  constructor
  · intro q u h
    rw [LeanSVM.Math.mulDiv64_eval] at h
    split at h
    · cases h
      rfl
    · cases h
  · intro e u h
    rw [LeanSVM.Math.mulDiv64_eval] at h
    split at h
    · cases h
    · cases h
      rfl

theorem cpiFree_stackAlloc (n : UInt64) : CpiFree (LeanSVM.stackAlloc n) := by
  intro s
  constructor
  · intro _ _ h
    simp only [LeanSVM.stackAlloc, rawStackAlloc] at h
    cases h
    rfl
  · intro _ _ h
    simp only [LeanSVM.stackAlloc, rawStackAlloc] at h
    cases h

theorem cpiFree_sysGetClock (buf : Ptr) : CpiFree (LeanSVM.sysGetClock buf) := by
  intro s
  unfold LeanSVM.sysGetClock
  split
  · constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h
  · split
    · constructor
      · intro _ _ h
        cases h
      · intro _ _ h
        cases h
        rfl
    · constructor
      · intro _ _ h
        cases h
        rfl
      · intro _ _ h
        cases h

theorem cpiFree_getClockSlotAndTs : CpiFree OracleAdapter.getClockSlotAndTs := by
  unfold OracleAdapter.getClockSlotAndTs
  exact CpiFree.bind (cpiFree_stackAlloc _) fun _ =>
    CpiFree.bind (cpiFree_sysGetClock _) fun _ =>
    CpiFree.bind (CpiFree.require _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU64 _ _) fun _ =>
    CpiFree.bind (CpiFree.loadU64 _ _) fun _ => CpiFree.pure _

theorem cpiFree_divU128By64 (hi lo d : UInt64) : CpiFree (OracleAdapter.divU128By64 hi lo d) := by
  unfold OracleAdapter.divU128By64
  refine CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.ite (CpiFree.pure _) ?_
  exact CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.pure _

theorem cpiFree_divU128By64Ceil (hi lo d : UInt64) : CpiFree (OracleAdapter.divU128By64Ceil hi lo d) := by
  unfold OracleAdapter.divU128By64Ceil
  refine CpiFree.bind (cpiFree_divU128By64 _ _ _) fun _ => CpiFree.ite (CpiFree.pure _) ?_
  exact CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.pure _

theorem cpiFree_scaleU64ToE6 (v n : UInt64) : CpiFree (OracleAdapter.scaleU64ToE6 v n) := by
  unfold OracleAdapter.scaleU64ToE6
  refine CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.ite (CpiFree.pure _) ?_
  refine CpiFree.ite (CpiFree.pure _) ?_
  exact CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.pure _

theorem cpiFree_scaleU64ToE6Ceil (v n : UInt64) : CpiFree (OracleAdapter.scaleU64ToE6Ceil v n) := by
  unfold OracleAdapter.scaleU64ToE6Ceil
  refine CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.ite (CpiFree.pure _) ?_
  exact cpiFree_scaleU64ToE6 _ _

theorem cpiFree_scaleU128ToE6 (hi lo dec : UInt64) : CpiFree (OracleAdapter.scaleU128ToE6 hi lo dec) := by
  unfold OracleAdapter.scaleU128ToE6
  refine CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.ite ?_ ?_
  · refine CpiFree.ite ?_ (cpiFree_divU128By64 _ _ _)
    exact CpiFree.bind (CpiFree.require _ _) fun _ => CpiFree.pure _
  · exact CpiFree.bind (CpiFree.require _ _) fun _ => cpiFree_scaleU64ToE6 _ _

theorem cpiFree_parseOracleFeed (feed : AccountView)
    (expectedKeyPtr expectedOwnerPtr expectedFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64) :
    CpiFree (OracleAdapter.parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      feedType pinFid allowStale maxAge curSlot curTs) := by
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat (first
    | intro _
    | apply CpiFree.bind
    | apply CpiFree.ite
    | apply CpiFree.pure
    | apply CpiFree.fail
    | apply CpiFree.require
    | apply CpiFree.pubkeyEq
    | apply CpiFree.loadU8
    | apply CpiFree.loadU32
    | apply CpiFree.loadU64
    | apply CpiFree.dataLen
    | apply cpiFree_scaleU64ToE6
    | apply cpiFree_scaleU64ToE6Ceil
    | apply cpiFree_scaleU128ToE6
    | apply cpiFree_divU128By64
    | apply cpiFree_divU128By64Ceil)

theorem parseOracleFeed_err_cpiTrace (feed : AccountView)
    (expectedKeyPtr expectedOwnerPtr expectedFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64)
    {s u : SvmState} (hTr : s.cpiTrace = []) {e : UInt64}
    (hErr : parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
      feedType pinFid allowStale maxAge curSlot curTs s = .err e u) :
    u.cpiTrace = [] :=
  ((cpiFree_parseOracleFeed feed expectedKeyPtr expectedOwnerPtr expectedFidPtr
    feedType pinFid allowStale maxAge curSlot curTs s).2 e u hErr).trans hTr

theorem mulDiv64_err_state_eq {a b d : UInt64} {s u : SvmState} {e : UInt64}
    (hErr : mulDiv64 a b d s = .err e u) : u = s := by
  rw [LeanSVM.Math.mulDiv64_eval] at hErr
  split at hErr
  · cases hErr
  · cases hErr
    rfl

theorem getClockSlotAndTs_ok_of_serializeTx
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpiH : VerifyCpiHandler} {sl ts : UInt64} {s1 : SvmState}
    (hClk : getClockSlotAndTs { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok (sl, ts) s1) :
    sl = c.slot ∧ s1.cpiTrace = [] ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c ms sg ix pid).mem x :=
  let ⟨h1, h2⟩ := getClockSlotAndTs_ok_core hClk
  ⟨h1, (cpiFree_getClockSlotAndTs _).1 _ _ hClk, h2⟩

theorem succeeded_ok {st : SvmStep Unit} (h : Contract.succeeded st = true) :
    ∃ post, st = .ok () post := by
  cases st with
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩
  | err _ _ => simp [Contract.succeeded] at h

theorem parseIxOnly_withCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) :
    Input.parseIxOnly ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
      SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
        ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
        { serializeTx c ms sg ix pid with cpiHandler := cpiH } :=
  (hB.valid_input_withCpi pid cpiH).parseIxOnly_valid

theorem nextCursor_withCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) {i : Nat} (hi : i < ms.length) :
    AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
        { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
      SvmStep.ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (i + 1))
        { serializeTx c ms sg ix pid with cpiHandler := cpiH } :=
  (hB.valid_input_withCpi pid cpiH).nextCursor_at (by
    rw [txAccSpecs_length]
    exact hi)

theorem length_ge_of_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) {k : Nat} (hk : k < 2 ^ 64)
    (hGe : UInt64.ofNat k ≤ UInt64.ofNat (txAccSpecs c ms sg).length) :
    k ≤ ms.length := by
  have h1 := UInt64.le_iff_toNat_le.mp hGe
  have hLt : ms.length < 2 ^ 64 := by
    have h0 := hB.1
    omega
  rw [txAccSpecs_length, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hLt] at h1
  exact h1

theorem readU32_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hnw : p.toNat + 4 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p := by
  have hAt : ∀ d : Nat, d < 4 → s1.mem (p + UInt64.ofNat d) = s2.mem (p + UInt64.ofNat d) := by
    intro d hd
    apply hEq
    unfold inSpanNat
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by simpa [UInt64.add_zero] using hAt 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := hAt 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := hAt 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := hAt 3 (by decide)
  rw [h0, h1, h2, h3]

theorem readU64_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hnw : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64
  have h0 := readU32_eq_of_inSpanNat (p := p) (by omega) fun x hx => by
    apply hEq x
    unfold inSpanNat at hx ⊢
    omega
  have h4 := readU32_eq_of_inSpanNat (p := p + 4)
    (by
      have hP4 : (p + 4).toNat = p.toNat + 4 :=
        u64_add_toNat_noWrap (by
          have h4n : (4 : UInt64).toNat = 4 := rfl
          omega)
      omega)
    fun x hx => by
      have hP4 : (p + 4).toNat = p.toNat + 4 :=
        u64_add_toNat_noWrap (by
          have h4n : (4 : UInt64).toNat = 4 := rfl
          omega)
      apply hEq x
      unfold inSpanNat at hx ⊢
      omega
  rw [h0, h4]

theorem readPubkey_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hnw : p.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have hAt : ∀ off : Nat, off + 8 ≤ 32 → s1.readU64 (p + UInt64.ofNat off) = s2.readU64 (p + UInt64.ofNat off) := by
    intro off hOff
    have hPO : (p + UInt64.ofNat off).toNat = p.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
      apply hEq x
      unfold inSpanNat at hx ⊢
      omega
  unfold readPubkey
  have h0 : s1.readU64 p = s2.readU64 p := by simpa [UInt64.add_zero] using hAt 0 (by decide)
  have h8 : s1.readU64 (p + 8) = s2.readU64 (p + 8) := hAt 8 (by decide)
  have h16 : s1.readU64 (p + 16) = s2.readU64 (p + 16) := hAt 16 (by decide)
  have h24 : s1.readU64 (p + 24) = s2.readU64 (p + 24) := hAt 24 (by decide)
  rw [h0, h8, h16, h24]

private theorem u64_sub_ge_of_lo_hi {a p w : UInt64}
    (ha : a.toNat < ACC_MEM_LO.toNat) (hp : ACC_MEM_LO.toNat ≤ p.toNat)
    (hNW : p.toNat + w.toNat ≤ 2 ^ 64) : ¬ (a - p < w) := by
  intro hlt
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have haLt := a.toNat_lt
  have hpLt := p.toNat_lt
  have hsub : (a - p).toNat = 2 ^ 64 + a.toNat - p.toNat := by
    rw [UInt64.toNat_sub]
    have hmod : (2 ^ 64 - p.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    omega
  omega

private theorem cpiAccountWritable_false_of_payload_bounds
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {a : UInt64} {mode : CpiWritebackMode}
    (haAcc : a.toNat < ACC_MEM_LO.toNat)
    (haInfo : info.infoPtr.toNat + 24 ≤ a.toNat)
    (hInfoNW : info.infoPtr.toNat + 24 ≤ 2 ^ 64)
    (hLamAcc : ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat)
    (hLamNW : info.lamportsPtr.toNat + 16 ≤ 2 ^ 64)
    (hOwnAcc : ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat)
    (hOwnNW : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (hDatAcc : ACC_MEM_LO.toNat ≤ info.dataPtr.toNat)
    (hDatInc : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hDatNW : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    cpiAccountWritable origMem proposedMem inv info a mode = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  cases hAllow : cpiMetaAllowsWrite origMem inv info
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : decide (a - info.lamportsPtr < 8) = false :=
      decide_eq_false (u64_sub_ge_of_lo_hi haAcc hLamAcc (by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega))
    have h2 : decide (a - info.ownerPtr < 32) = false :=
      decide_eq_false (u64_sub_ge_of_lo_hi haAcc hOwnAcc hOwnNW)
    have h3 : decide (a - (info.infoPtr + 16) < 8) = false := by
      apply decide_eq_false
      intro hlt
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
        u64_add_toNat_noWrap (by omega)
      have hsub : (a - (info.infoPtr + 16)).toNat = a.toNat - (info.infoPtr.toNat + 16) := by
        rw [UInt64.toNat_sub, hP16]
        have hltA : a.toNat < 2 ^ 64 := a.toNat_lt
        have hEq : 2 ^ 64 - (info.infoPtr.toNat + 16) + a.toNat =
            2 ^ 64 + (a.toNat - (info.infoPtr.toNat + 16)) := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have h4 : decide (a - (info.lamportsPtr + 8) < 8) = false := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 :=
        u64_add_toNat_noWrap (by omega)
      exact decide_eq_false (u64_sub_ge_of_lo_hi haAcc (by omega) (by omega))
    have h5 : decide (a - info.dataPtr <
        (if (mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr) = true then
          cpiWritebackDataLen info.dataLen (memReadU64 proposedMem (info.infoPtr + 16))
        else 0)) = false := by
      apply decide_eq_false
      split
      · have hNW : info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hDatInc]
          omega
        have hLe := UInt64.le_iff_toNat_le.mp
          (cpiWritebackDataLen_le (origLen := info.dataLen)
            (newLen := memReadU64 proposedMem (info.infoPtr + 16)) hNW)
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hDatInc] at hLe
        exact u64_sub_ge_of_lo_hi haAcc hDatAcc (by omega)
      · exact u64_sub_ge_of_lo_hi haAcc hDatAcc (by
          have h0 : (0 : UInt64).toNat = 0 := rfl
          have hDLt := info.dataPtr.toNat_lt
          omega)
    simp only [CpiWriteWindow.contains, h1, h2, h3, h4, h5, Bool.and_false, Bool.or_false]

/-- Shared CPI payload extraction & stack-buffer preservation for 2-account
    `UpdateOracle(mkt[W], authPda[S])` CPI calls (`OracleAdapter.invokeOracleUpdate` and
    `EwmaOracle.cpiUpdateOracle`), valid for ANY `cpiH : VerifyCpiHandler`! -/
theorem sysInvokeSignedC_updateOracle_ok
    {buf infos signersArr rc newP fundE6 : UInt64} {fundSign : UInt8} {s s' : SvmState}
    (hBufHi : buf.toNat + 280 ≤ ACC_MEM_LO.toNat)
    (hInfos : infos = buf + 72)
    (hTr0 : s.cpiTrace = [])
    (hMlen : s.readU64 (buf + 16) = 2)
    (hDptr : s.readU64 (buf + 24) = buf + 184)
    (hDlen : s.readU64 (buf + 32) = 18)
    (hOp : s.readU8 (buf + 184) = IxOp.updateOracle)
    (hNewP : s.readU64 (buf + 184 + 1) = newP)
    (hFSign : s.readU8 (buf + 184 + 9) = fundSign)
    (hFE6 : s.readU64 (buf + 184 + 10) = fundE6)
    (hInfo0 : ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 72 + 8)).toNat ∧
      (s.readU64 (buf + 72 + 8)).toNat + 16 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 72 + 32)).toNat ∧
      (s.readU64 (buf + 72 + 32)).toNat + 32 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 72 + 24)).toNat ∧
      (s.readU64 (buf + 72 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (s.readU64 (buf + 72 + 24)).toNat + (s.readU64 (buf + 72 + 16)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hInfo1 : ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 128 + 8)).toNat ∧
      (s.readU64 (buf + 128 + 8)).toNat + 16 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 128 + 32)).toNat ∧
      (s.readU64 (buf + 128 + 32)).toNat + 32 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (s.readU64 (buf + 128 + 24)).toNat ∧
      (s.readU64 (buf + 128 + 16)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (s.readU64 (buf + 128 + 24)).toNat + (s.readU64 (buf + 128 + 16)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hCall : sysInvokeSignedC buf infos 2 signersArr 1 s = .ok rc s')
    (hRc0 : rc = 0) :
    ∃ inv,
      s'.cpiTrace = [inv] ∧
      inv.metasLen = 2 ∧
      inv.dataLen = 18 ∧
      inv.dataPtr = buf + 184 ∧
      s'.readU8 inv.dataPtr = IxOp.updateOracle ∧
      s'.readU64 (inv.dataPtr + 1) = newP ∧
      s'.readU8 (inv.dataPtr + 9) = fundSign ∧
      s'.readU64 (inv.dataPtr + 10) = fundE6 ∧
      (∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → x.toNat < buf.toNat + 202 →
        s'.mem x = s.mem x) := by
  subst infos
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hTr := (sysInvokeSignedC_cpiTrace_spec buf (buf + 72) 2 signersArr 1 s s' rc hCall).1 hRc0
  have hPres := (sysInvokeSignedC_preserves_non_writable buf (buf + 72) 2 signersArr 1 s s' rc hCall).2
  let inv := decodeCpiInvocation s.mem buf (buf + 72) 2 signersArr 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens
  have hInvDef : inv = decodeCpiInvocation s.mem buf (buf + 72) 2 signersArr 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens := rfl
  have hMemEq : ∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → x.toNat < buf.toNat + 202 →
      s'.mem x = s.mem x := by
    intro x hxLo hxHi
    apply hPres x
    unfold cpiAddrWritable cpiActiveInfos
    have hInfosEq : inv.infos = [
        { infoPtr := buf + 72
          keyPtr := memReadU64 s.mem (buf + 72)
          lamportsPtr := memReadU64 s.mem (buf + 72 + 8)
          dataLen := memReadU64 s.mem (buf + 72 + 16)
          dataPtr := memReadU64 s.mem (buf + 72 + 24)
          ownerPtr := memReadU64 s.mem (buf + 72 + 32)
          isSigner := s.mem (buf + 72 + 48) != 0
          isWritable := s.mem (buf + 72 + 49) != 0 },
        { infoPtr := buf + 128
          keyPtr := memReadU64 s.mem (buf + 128)
          lamportsPtr := memReadU64 s.mem (buf + 128 + 8)
          dataLen := memReadU64 s.mem (buf + 128 + 16)
          dataPtr := memReadU64 s.mem (buf + 128 + 24)
          ownerPtr := memReadU64 s.mem (buf + 128 + 32)
          isSigner := s.mem (buf + 128 + 48) != 0
          isWritable := s.mem (buf + 128 + 49) != 0 }] := by
      have hB128 : buf + 72 + 56 = buf + 128 := by
        apply UInt64.toNat_inj.mp
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have h56 : (56 : UInt64).toNat = 56 := rfl
        have h128 : (128 : UInt64).toNat = 128 := rfl
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, h72, h56, h128,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hInvDef, decodeCpiInvocation, decodeCpiInfos, show (2 : UInt64).toNat = 2 from rfl,
        hB128]
    rw [hInfosEq]
    have h72 : (buf + 72).toNat = buf.toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : (72 : UInt64).toNat = 72 := rfl
        omega)
    have h128 : (buf + 128).toNat = buf.toNat + 128 :=
      u64_add_toNat_noWrap (by
        have : (128 : UInt64).toNat = 128 := rfl
        omega)
    have hW0 : cpiAccountWritable s.mem (s.cpiHandler s.mem inv).2 inv
        { infoPtr := buf + 72
          keyPtr := memReadU64 s.mem (buf + 72)
          lamportsPtr := memReadU64 s.mem (buf + 72 + 8)
          dataLen := memReadU64 s.mem (buf + 72 + 16)
          dataPtr := memReadU64 s.mem (buf + 72 + 24)
          ownerPtr := memReadU64 s.mem (buf + 72 + 32)
          isSigner := s.mem (buf + 72 + 48) != 0
          isWritable := s.mem (buf + 72 + 49) != 0 } x (cpiModeOf s inv) = false :=
      cpiAccountWritable_false_of_payload_bounds (by omega)
        (by rw [h72]
            omega)
        (by rw [h72]
            omega)
        hInfo0.1 hInfo0.2.1 hInfo0.2.2.1 hInfo0.2.2.2.1 hInfo0.2.2.2.2.1
        hInfo0.2.2.2.2.2.1 hInfo0.2.2.2.2.2.2
    have hW1 : cpiAccountWritable s.mem (s.cpiHandler s.mem inv).2 inv
        { infoPtr := buf + 128
          keyPtr := memReadU64 s.mem (buf + 128)
          lamportsPtr := memReadU64 s.mem (buf + 128 + 8)
          dataLen := memReadU64 s.mem (buf + 128 + 16)
          dataPtr := memReadU64 s.mem (buf + 128 + 24)
          ownerPtr := memReadU64 s.mem (buf + 128 + 32)
          isSigner := s.mem (buf + 128 + 48) != 0
          isWritable := s.mem (buf + 128 + 49) != 0 } x (cpiModeOf s inv) = false :=
      cpiAccountWritable_false_of_payload_bounds (by omega)
        (by rw [h128]
            omega)
        (by rw [h128]
            omega)
        hInfo1.1 hInfo1.2.1 hInfo1.2.2.1 hInfo1.2.2.2.1 hInfo1.2.2.2.2.1
        hInfo1.2.2.2.2.2.1 hInfo1.2.2.2.2.2.2
    rw [List.any_eq_false]
    intro info hMem
    rw [List.mem_filterMap] at hMem
    obtain ⟨⟨info', idx⟩, hZip, hOpt⟩ := hMem
    dsimp only at hOpt
    split at hOpt
    · cases hOpt
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hZip
      rcases hZip with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Bool.eq_false_iff.mp hW0
      · exact Bool.eq_false_iff.mp hW1
    · cases hOpt
  have hB184 : (buf + 184).toNat = buf.toNat + 184 :=
    u64_add_toNat_noWrap (by
      have : (184 : UInt64).toNat = 184 := rfl
      omega)
  have hB185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
    rw [u64_add_toNat_noWrap (by
      have : (1 : UInt64).toNat = 1 := rfl
      omega), hB184]
    rfl
  have hB193 : (buf + 184 + 9).toNat = buf.toNat + 193 := by
    rw [u64_add_toNat_noWrap (by
      have : (9 : UInt64).toNat = 9 := rfl
      omega), hB184]
    rfl
  have hB194 : (buf + 184 + 10).toNat = buf.toNat + 194 := by
    rw [u64_add_toNat_noWrap (by
      have : (10 : UInt64).toNat = 10 := rfl
      omega), hB184]
    rfl
  have hRd64Eq : ∀ p, memReadU64 s.mem p = s.readU64 p := fun _ => rfl
  have hInvDptr : inv.dataPtr = buf + 184 := by
    simpa [hInvDef, decodeCpiInvocation, hRd64Eq] using hDptr
  refine ⟨inv, by simpa [hTr0] using hTr,
    by simpa [hInvDef, decodeCpiInvocation, hRd64Eq] using hMlen,
    by simpa [hInvDef, decodeCpiInvocation, hRd64Eq] using hDlen,
    hInvDptr, ?_, ?_, ?_, ?_, hMemEq⟩
  · rw [hInvDptr]
    exact (hMemEq (buf + 184) (by omega) (by omega)).trans hOp
  · rw [hInvDptr]
    exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hMemEq x (by omega) (by omega)).trans hNewP
  · rw [hInvDptr]
    exact (hMemEq (buf + 184 + 9) (by omega) (by omega)).trans hFSign
  · rw [hInvDptr]
    exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hMemEq x (by omega) (by omega)).trans hFE6

theorem getClockSlotAndTs_stackSp_of_serializeTx
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpiH : VerifyCpiHandler} {sl ts : UInt64} {s1 : SvmState}
    (hClk : getClockSlotAndTs { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok (sl, ts) s1) :
    s1.stackSp = STACK_MEM_HI - 40 := by
  unfold getClockSlotAndTs at hClk
  obtain ⟨buf, sA, hA, hClk⟩ := step_bind hClk
  have hASp : sA.stackSp = STACK_MEM_HI - 40 := by
    unfold stackAlloc rawStackAlloc at hA
    have hSp : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp = STACK_MEM_HI := rfl
    rw [hSp] at hA
    cases hA
    rfl
  obtain ⟨rc, sC, hC, hClk⟩ := step_bind hClk
  have hCSp : sC.stackSp = STACK_MEM_HI - 40 := by
    unfold sysGetClock at hC
    split at hC
    · cases hC
      exact hASp
    · split at hC
      · cases hC
      · cases hC
        simpa using hASp
  obtain ⟨_, sR, hR, hClk⟩ := step_bind hClk
  unfold SolanaM.require at hR
  split at hR
  · cases hR
    obtain ⟨_, sL1, hL1, hClk⟩ := step_bind hClk
    cases hL1
    obtain ⟨_, sL2, hL2, hClk⟩ := step_bind hClk
    cases hL2
    cases hClk
    exact hCSp
  · cases hR

theorem storeU8_preserves_stack_and_cpiTrace {d off : Ptr} {v : UInt8} {s u : SvmState}
    (hAcc : ACC_MEM_LO.toNat ≤ (d + off).toNat)
    (hSt : storeU8 d off v s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → u.mem x = s.mem x := by
  unfold storeU8 rawStoreU8 at hSt
  cases hSt
  refine ⟨rfl, fun x hx => ?_⟩
  unfold SvmState.writeU8
  have hNe : (x == d + off) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h
    subst h
    omega
  simp [hNe]

theorem storeU64_preserves_stack_and_cpiTrace {d off v : UInt64} {s u : SvmState}
    (hAcc : ACC_MEM_LO.toNat ≤ (d + off).toNat)
    (hNW : (d + off).toNat + 8 ≤ 2 ^ 64)
    (hSt : storeU64 d off v s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → u.mem x = s.mem x := by
  unfold storeU64 rawStoreU64 at hSt
  cases hSt
  have hW8 : ∀ (st : SvmState) (p : Ptr) (b : UInt8) (x : UInt64),
      ACC_MEM_LO.toNat ≤ p.toNat → x.toNat < ACC_MEM_LO.toNat →
      (st.writeU8 p b).mem x = st.mem x := by
    intro st p b x hp hx
    unfold SvmState.writeU8
    have hNe : (x == p) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h
      subst h
      omega
    simp [hNe]
  have hW16 : ∀ (st : SvmState) (p : Ptr) (w : UInt16) (x : UInt64),
      ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 2 ≤ 2 ^ 64 → x.toNat < ACC_MEM_LO.toNat →
      (st.writeU16 p w).mem x = st.mem x := by
    intro st p w x hp hnw hx
    unfold SvmState.writeU16
    have hP1 : (p + 1).toNat = p.toNat + 1 :=
      u64_add_toNat_noWrap (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
    exact (hW8 _ _ _ x (by omega) hx).trans (hW8 _ _ _ x hp hx)
  have hW32 : ∀ (st : SvmState) (p : Ptr) (w : UInt32) (x : UInt64),
      ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → x.toNat < ACC_MEM_LO.toNat →
      (st.writeU32 p w).mem x = st.mem x := by
    intro st p w x hp hnw hx
    unfold SvmState.writeU32
    have hP2 : (p + 2).toNat = p.toNat + 2 :=
      u64_add_toNat_noWrap (by
        have : (2 : UInt64).toNat = 2 := rfl
        omega)
    exact (hW16 _ _ _ x (by omega) (by omega) hx).trans (hW16 _ _ _ x hp (by omega) hx)
  refine ⟨rfl, fun x hx => ?_⟩
  unfold SvmState.writeU64
  have hP4 : ((d + off) + 4).toNat = (d + off).toNat + 4 :=
    u64_add_toNat_noWrap (by
      have : (4 : UInt64).toNat = 4 := rfl
      omega)
  exact (hW32 _ _ _ x (by omega) (by omega) hx).trans (hW32 _ _ _ x hAcc (by omega) hx)

end Percolator.Oracles.Proofs
