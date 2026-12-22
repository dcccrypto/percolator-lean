import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene
import Percolator.Core.SimpleOps
import Percolator.Verify.AbstractKernelSpecs

/-!
# Percolator.Verify.InitDexDslSpec

Compact (`< 450L`), kernel-pure verification leaf for the `#128` declarative
`VerifiedHandlerEv` specifications of Op 0 (`IxOp.initDex`):
- `initDexCheck_spec`: account, signer, writable, token/system program, and parameter checks
- `initDexWrite_spec`: 17-word genesis `Dex` initialization + `MemStackOr` write footprint
-/
namespace Percolator.Verify.InitDexDslSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.SimpleOps Percolator.TypedAccounts

/-! ### 1. Byte-level helpers for word-0 packed fields -/

theorem writeU64_mem_byte (s : SvmState) (p v : UInt64) (j : Nat) (hj : j < 8)
    (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).mem (p + UInt64.ofNat j) = (v >>> UInt64.ofNat (j * 8)).toUInt8 := by
  have hNe : ∀ a b : UInt64, a.toNat < 8 → b.toNat < 8 → a ≠ b → p + a ≠ p + b :=
    fun a b ha hb hne heq => hne (UInt64.toNat_inj.mp (by
      have hT := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hT
      omega))
  have hNe0 : ∀ a : UInt64, a.toNat < 8 → a ≠ 0 → p ≠ p + a := fun a ha hne => by
    have := hNe 0 a (by decide) ha (Ne.symm hne)
    simpa [UInt64.add_zero] using this
  have hNe0' : ∀ a : UInt64, a.toNat < 8 → a ≠ 0 → p + a ≠ p := fun a ha hne => by
    have := hNe a 0 ha (by decide) hne
    simpa [UInt64.add_zero] using this
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  simp only [UInt64.add_assoc]
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
      show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
      show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
      show (4 : UInt64) + 2 = 6 by decide,
      show (4 : UInt64) + 1 = 5 by decide, show (2 : UInt64) + 1 = 3 by decide,
      UInt64.add_zero, UInt64.shiftRight_zero]
    repeat'
      first
      | rw [ite_eq_left rfl]
      | rw [ite_eq_right (hNe _ _ (by decide) (by decide) (by decide))]
      | rw [ite_eq_right (hNe0 _ (by decide) (by decide))]
      | rw [ite_eq_right (hNe0' _ (by decide) (by decide))]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt16, UInt16.toBitVec_toUInt8,
        UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
        UInt32.toBitVec_shiftRight, UInt16.toBitVec_shiftRight]

theorem readU64_mem_byte (s : SvmState) (p : UInt64) (j : Nat) (hj : j < 8) :
    (s.readU64 p >>> UInt64.ofNat (j * 8)).toUInt8 = s.mem (p + UInt64.ofNat j) := by
  unfold SvmState.readU64 SvmState.readU32
  dsimp only
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 by decide,
    show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
      show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
      show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
      UInt64.add_zero, UInt64.shiftRight_zero]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
      simp

private theorem dex_w0_magic (b d f : UInt8) :
    let w0 := MAGIC_DEX.toUInt64 ||| (b.toUInt64 <<< 40) ||| (d.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56)
    (w0 >>> 0).toUInt8.toUInt32 ||| ((w0 >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w0 >>> 16).toUInt8.toUInt32 <<< 16) ||| ((w0 >>> 24).toUInt8.toUInt32 <<< 24) = MAGIC_DEX := by
  dsimp only [MAGIC_DEX]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk32 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hk32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    simp

private theorem dex_w0_bytes (b d f : UInt8) :
    let w0 := MAGIC_DEX.toUInt64 ||| (b.toUInt64 <<< 40) ||| (d.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56)
    (w0 >>> 32).toUInt8 = 0 ∧ (w0 >>> 40).toUInt8 = b ∧
    (w0 >>> 48).toUInt8 = d ∧ (w0 >>> 56).toUInt8 = f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
        BitVec.getLsbD_setWidth]
      simp

theorem byte_mask_eq_toUInt64 (x : UInt64) : (x &&& 0xFF) = x.toUInt8.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_and, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8,
    BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h8 : k < 8
  · have hFF : (255#64).getLsbD k = true := by
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    simp [h8, hk, hFF]
  · have hFF : (255#64).getLsbD k = false := by
      rw [BitVec.getLsbD_ofNat]
      have hLt : 255 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hTB : Nat.testBit 255 k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hLt]
        rfl
      simp [hk, hTB]
    simp [h8, hFF]

/-! ### 2. `handleInitDex` exact unfolding (no `VerifiedHandler.run` whnf blowup) -/

theorem handleInitDex_eq (input : Ptr) :
    handleInitDex input =
      (do
        let (dex, admin, mint, vaultPda, tokProg, sysProg, ix, progId) ← Lifecycle.InitDexAccs.unpack input
        initDexCheckHandler.run (SolanaM.pure 0)
          ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩
        let vaultBump ← loadU8 ix.ptr 1
        let decimals ← loadU8 ix.ptr 2
        let allowFreeze ← loadU8 ix.ptr 3
        let rentLamports ← loadU64 ix.ptr 4
        LeanSVM.Token2022.requireCollateralMint mint tokProg decimals (allowFreeze == 1)
          Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
        let curLam ← AccountView.lamports vaultPda
        if curLam < rentLamports then
          CPI.systemTransfer sysProg admin vaultPda (rentLamports - curLam)
        CPI.systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
        CPI.systemAssignSigned sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT
          (AccountView.keyPtr dex) vaultBump
        CPI.tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
        initDexWriteHandler.run (SolanaM.pure 0)
          ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩) := rfl

/-! ### 3. Stage 1: `initDexCheck_spec` -/

theorem readKey_run_ok {ι : Type} {l : Nat} (i : ι) (cur : Query.Cursor ι)
    (s : SvmState) (v : Pubkey) (t : SvmState)
    (h : (readKey (l := l) i).run cur s = .ok v t) :
    t = s ∧ v = readPubkey s (AccountView.keyPtr (cur.slot i)) := by
  simp only [readKey] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  unfold readPubkey AccountView.keyPtr
  simp only [UInt64.add_zero, UInt64.zero_add]

private theorem isCanonicalTokenProg_true (k : Pubkey)
    (h : isCanonicalTokenProg k = true) :
    k = splTokenProgId ∨ k = splToken2022ProgId := by
  unfold isCanonicalTokenProg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · left
    cases k
    simp only at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl
  · right
    cases k
    simp only at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl

private theorem pubkey_or_zero_eq (k : Pubkey)
    (h : (k.w0 ||| k.w1 ||| k.w2 ||| k.w3) = 0) :
    k = systemProgId := by
  have hZero : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    constructor
    · apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hB := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hab
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, show (0 : UInt64).toBitVec.getLsbD i = false by simp] at hB
      simpa [show (0 : UInt64).toBitVec.getLsbD i = false by simp] using (Bool.or_eq_false_iff.mp hB).1
    · apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hB := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hab
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, show (0 : UInt64).toBitVec.getLsbD i = false by simp] at hB
      simpa [show (0 : UInt64).toBitVec.getLsbD i = false by simp] using (Bool.or_eq_false_iff.mp hB).2
  obtain ⟨h012, h3⟩ := hZero _ _ h
  obtain ⟨h01, h2⟩ := hZero _ _ h012
  obtain ⟨h0, h1⟩ := hZero _ _ h01
  cases k
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

private theorem check_run_iff {b : Bool} {e : UInt64} {s t : SvmState} :
    SolanaM.require b e s = SvmStep.ok () t ↔ b = true ∧ t = s := by
  unfold SolanaM.require SolanaM.pure SolanaM.fail
  cases b
  · simp
  · simp [eq_comm]

theorem scalar_req_ok {α : Type} {b : Bool} {e : UInt64} {k : Unit → Scalar α} {r : α} {s t : SvmState}
    (h : (Scalar.require b e >>= k).run s = .ok r t) : b = true ∧ (k ()).run s = .ok r t :=
  SvmPeel.bind_require_ok h

theorem scalar_req_last_ok {b : Bool} {e : UInt64} {s t : SvmState}
    (h : (Scalar.require b e).run s = .ok () t) : b = true ∧ t = s :=
  check_run_iff.mp h

theorem freshSpec_check_ok {ι : Type} {l : Nat} (i : ι) (sz : UInt64) (hSzPos : sz > 0)
    (cur : Query.Cursor ι) (s t : SvmState)
    (h : ((freshAccountSpec (ι := ι) sz).check (l := l) i).run cur s = .ok () t) :
    t = s ∧
    s.readU8 (cur.slot i + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid ∧
    sz ≤ s.readU64 (cur.slot i + ABI.accDataLenOffset) ∧
    s.readU32 (AccountView.dataPtr (cur.slot i) + 0) = 0 := by
  have hUnf : ((freshAccountSpec (ι := ι) sz).check (l := l) i).run cur s =
      (do
        let _ ← SolanaM.require (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0) Err.invalidAccountData
        let _ ← SolanaM.pure ()
        let _ ← (do
          let bO ← pubkeyEq (cur.slot i).ownerPtr cur.pid
          SolanaM.require bO Err.illegalOwner)
        let szR ← AccountView.dataLen (cur.slot i)
        let _ ← SolanaM.require (szR >= sz) Err.invalidAccountData
        let _ ← SolanaM.pure ()
        let tg ← loadU32 (cur.slot i).dataPtr 0
        SolanaM.require (tg == 0) Err.accountAlreadyInitialized) s := by
    unfold AccountSpec.check freshAccountSpec
    simp only [hSzPos, ↓reduceIte, Bool.false_eq_true, Bind.bind, Query.bind, Query.check,
      Query.writable, Query.same, Query.Key.ptr, Query.size, Query.tag, Query.pure, Pure.pure,
      AccountView.isWritable, AccountView.dataLen, rawLoadU8, rawLoadU64,
      loadU32, rawLoadU32, SolanaM.bind, SolanaM.pure]
  rw [hUnf] at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hWOk, hS1⟩ := check_run_iff.mp h1
  rw [hS1] at h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  rw [(SvmStep.ok.inj h2).2.symm] at h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨bO, s3a, hO, h3⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨hBO, hS3a⟩ := (pubkeyEq_ok_iff ..).mp hO
  rw [hBO, hS3a] at h3
  obtain ⟨hOOk, hS3⟩ := check_run_iff.mp h3
  rw [hS3] at h
  obtain ⟨szR, s4a, hSz, h⟩ := (bind_ok_iff ..).mp h
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSz
  rw [← hSz.1, ← hSz.2] at h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSzOk, hS4⟩ := check_run_iff.mp h4
  rw [hS4] at h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  rw [(SvmStep.ok.inj h5).2.symm] at h
  obtain ⟨tg, s6, hTg, h⟩ := (bind_ok_iff ..).mp h
  simp only [loadU32, rawLoadU32, SvmStep.ok.injEq] at hTg
  rw [← hTg.1, ← hTg.2] at h
  obtain ⟨hTgOk, hT⟩ := check_run_iff.mp h
  exact ⟨hT, by simpa [bne_iff_ne] using hWOk, of_decide_eq_true hOOk,
    of_decide_eq_true hSzOk, beq_iff_eq.mp hTgOk⟩

/-- Backward spec for Op 0 (`initDexCheckHandler`): preserves state (`t = s`), checks all
    account/signer/writable/freshness/program constraints and parameter bounds. -/
theorem initDexCheck_spec (dex admin mint vaultPda tokProg sysProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s t : SvmState)
    (h : initDexCheckHandler.run (SolanaM.pure 0)
      ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩ s = .ok () t) :
    t = s ∧
    (12 : UInt64) ≤ ix.len ∧
    s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU32 (AccountView.dataPtr dex + 0) = 0 ∧
    s.readU8 (admin + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (vaultPda + ABI.accIsSignerOffset) = 0 ∧
    (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) ∧
    accKey s sysProg = systemProgId ∧
    s.readU8 (ix.ptr + 3) ≤ 1 ∧
    (2_039_280 : UInt64) ≤ s.readU64 (ix.ptr + 4) := by
  let cur : Query.Cursor (Fin 6) := ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩
  have hUnf : initDexCheckHandler.run (SolanaM.pure 0) cur s =
      (do
        SolanaM.require (ix.len ≥ 12) Err.invalidInstructionData
        let a ← (guardedRead initDexCheckHandler.specs initDexCheckHandler.errAlias
          initDexCheckHandler.distinct initDexCheckHandler.read).run cur
        let sl ← SolanaM.pure (0 : UInt64)
        let b ← (initDexCheckHandler.compute a sl).run
        (initDexCheckHandler.fields a sl b).emit (cur.slot 0).dataPtr DeclEvent.silent.emit) s := rfl
  rw [hUnf] at h
  obtain ⟨hLen, h⟩ := SvmPeel.bind_require_ok h
  have hLen' : (12 : UInt64) ≤ ix.len := by
    simpa [UInt64.le_iff_toNat_le] using of_decide_eq_true hLen
  obtain ⟨a, s1, hGRd, hComp⟩ := (bind_ok_iff ..).mp h
  unfold guardedRead at hGRd
  obtain ⟨_, s2, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, s3, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  have hSpUnf : (checkSpecs (l := 12) initDexCheckHandler.specs).run cur s =
      (do
        let _ ← ((freshAccountSpec (ι := Fin 6) Dex.size).check (l := 12) 0).run cur
        let _ ← (signerSpec.check (l := 12) 1).run cur
        let _ ← (writableSpec.check (l := 12) 3).run cur
        SolanaM.pure ()) s := rfl
  rw [hSpUnf] at hSp
  obtain ⟨_, s0, hSp0, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS0, hDexWrt, hDexOwn, _, hDexMagEq⟩ := freshSpec_check_ok 0 Dex.size (by decide) cur s s0 hSp0
  rw [hS0] at hSp
  obtain ⟨_, s1a, hSp1, hSp⟩ := (bind_ok_iff ..).mp hSp
  have hAdminSig : s1a = s ∧ s.readU8 (admin + ABI.accIsSignerOffset) ≠ 0 := by
    have h1 : (signerSpec.check (l := 12) 1).run cur s =
        (do
          let _ ← SolanaM.pure ()
          let sg ← AccountView.isSigner admin
          let _ ← SolanaM.require sg Err.missingRequiredSignature
          SolanaM.pure ()) s := rfl
    rw [h1] at hSp1
    simp only [AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.pure] at hSp1
    obtain ⟨hSig, hEnd⟩ := SvmPeel.bind_require_ok hSp1
    exact ⟨(SvmStep.ok.inj hEnd).2.symm, by simpa [bne_iff_ne] using hSig⟩
  rw [hAdminSig.1] at hSp
  obtain ⟨_, s1b, hSp3, hSp⟩ := (bind_ok_iff ..).mp hSp
  have hVaultWrt : s1b = s ∧ s.readU8 (vaultPda + ABI.accIsWritableOffset) ≠ 0 := by
    have h3 : (writableSpec.check (l := 12) 3).run cur s =
        (do
          let wr ← AccountView.isWritable vaultPda
          let _ ← SolanaM.require wr Err.invalidAccountData
          SolanaM.pure ()) s := rfl
    rw [h3] at hSp3
    simp only [AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.pure] at hSp3
    obtain ⟨hWr, hEnd⟩ := SvmPeel.bind_require_ok hSp3
    exact ⟨(SvmStep.ok.inj hEnd).2.symm, by simpa [bne_iff_ne] using hWr⟩
  rw [hVaultWrt.1] at hSp
  have hS2 : s2 = s := (SvmStep.ok.inj hSp).2.symm
  rw [hS2] at hDist
  have hS3 : s3 = s := (SvmStep.ok.inj hDist).2.symm
  rw [hS3] at hRd
  have hRdUnf : initDexCheckHandler.read.run cur s =
      (do
        let sz ← AccountView.dataLen dex
        let _ ← SolanaM.require (sz == Dex.size) Err.invalidAccountData
        let sg3 ← AccountView.isSigner vaultPda
        let _ ← SolanaM.require (!sg3) PErr.invalidParams
        let tokKey ← (readKey (l := 12) 4).run cur
        let sysKey ← (readKey (l := 12) 5).run cur
        let hdr ← loadU64 ix.ptr 0
        let rent ← loadU64 ix.ptr 4
        SolanaM.pure (tokKey, sysKey, ((hdr >>> 24) &&& 0xFF).toUInt8, rent)) s := rfl
  rw [hRdUnf] at hRd
  obtain ⟨szR, s1d, hSzR, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSzR
  rw [← hSzR.1, ← hSzR.2] at hRd
  obtain ⟨hDexEqSz, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨sg3, s1e, hSg3, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    SvmStep.ok.injEq] at hSg3
  rw [← hSg3.1, ← hSg3.2] at hRd
  obtain ⟨hVaultNotSig, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨tokKey, s1f, hTokR, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hS1f, hTokEq⟩ := readKey_run_ok _ _ _ _ _ hTokR
  rw [hS1f, hTokEq] at hRd
  obtain ⟨sysKey, s1g, hSysR, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hS1g, hSysEq⟩ := readKey_run_ok _ _ _ _ _ hSysR
  rw [hS1g, hSysEq] at hRd
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq] at hRd
  obtain ⟨hAEq, hS1Eq⟩ := hRd
  rw [← hAEq, ← hS1Eq] at hComp
  -- Compute phase
  obtain ⟨sl, sSl, hSl, hComp⟩ := (bind_ok_iff ..).mp hComp
  simp only [SolanaM.pure, SvmStep.ok.injEq] at hSl
  rw [← hSl.1, ← hSl.2] at hComp
  obtain ⟨_, sC, hC, hEmit⟩ := (bind_ok_iff ..).mp hComp
  dsimp only [initDexCheckHandler, cur, slot6] at hC hEmit
  obtain ⟨hTokC, hC⟩ := scalar_req_ok hC
  obtain ⟨hSysC, hC⟩ := scalar_req_ok hC
  obtain ⟨hParC, hSC⟩ := scalar_req_last_ok hC
  rw [hSC] at hEmit
  simp only [DslEvent.DeclEvent.silent, LeanSVM.Writes.nil,
    DeclEvent.emit, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at hEmit
  have hDexSzEq : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size := of_decide_eq_true hDexEqSz
  have hVNotSig : s.readU8 (vaultPda + ABI.accIsSignerOffset) = 0 := by
    have hb : (s.readU8 (vaultPda + ABI.accIsSignerOffset) != 0) = false := by
      simpa [Bool.not_eq_true'] using hVaultNotSig
    simpa using hb
  have hPar := Bool.and_eq_true_iff.mp hParC
  have hFreeze : s.readU8 (ix.ptr + 3) ≤ 1 := by
    have h1 : (((s.readU64 (ix.ptr + 0) >>> 24) &&& 0xFF).toUInt8) ≤ 1 := of_decide_eq_true hPar.1
    have h2 : ((s.readU64 (ix.ptr + 0) >>> 24) &&& 0xFF).toUInt8 = s.readU8 (ix.ptr + 3) := by
      rw [byte_mask_eq_toUInt64, UInt8.toUInt8_toUInt64, UInt64.add_zero]
      simpa [SvmState.readU8] using readU64_mem_byte s ix.ptr 3 (by decide)
    rwa [h2] at h1
  have hRent : (2_039_280 : UInt64) ≤ s.readU64 (ix.ptr + 4) := of_decide_eq_true hPar.2
  exact ⟨hEmit.2.symm, hLen', hDexWrt, hDexOwn, hDexSzEq, hDexMagEq, hAdminSig.2, hVaultWrt.2, hVNotSig,
    isCanonicalTokenProg_true _ hTokC, pubkey_or_zero_eq _ (of_decide_eq_true hSysC),
    hFreeze, hRent⟩

/-! ### 4. Generic Multi-Word Write Helpers (reused by Op 0 and Op 2) -/

theorem writeU64_memStackOr_inSpan {s : SvmState} {base off val : UInt64} {sz : UInt64}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    MemStackOr s (s.writeU64 (base + off) val) (inSpan base sz) := by
  intro a ha
  have hNotSpan : ¬ inSpan base sz a := fun hIn => ha (Or.inr hIn)
  have hDisj : ¬ inSpan (base + off) 8 a := fun hIn => hNotSpan (hv.inSpan_sub hFit hIn)
  exact mem_writeU64_outside_span s (base + off) a val (hv.field_noWrap hFit).2.1 hDisj

private theorem readU64_congr {s1 s2 : SvmState} {p : UInt64}
    (h : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 by decide,
    show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
  have h0 : s1.mem p = s2.mem p := by simpa [UInt64.add_zero] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (p + 4) := h 4 (by decide)
  have h5 : s1.mem (p + 5) = s2.mem (p + 5) := h 5 (by decide)
  have h6 : s1.mem (p + 6) = s2.mem (p + 6) := h 6 (by decide)
  have h7 : s1.mem (p + 7) = s2.mem (p + 7) := h 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem writeU64_read_ne {s : SvmState} {base o1 o2 v : UInt64} {sz : UInt64}
    (hv : SpanValid base sz) (h1 : o1.toNat + 8 ≤ sz.toNat) (h2 : o2.toNat + 8 ≤ sz.toNat)
    (hDisj : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
    (s.writeU64 (base + o1) v).readU64 (base + o2) = s.readU64 (base + o2) := by
  have hF1 := hv.field_noWrap h1
  have hF2 := hv.field_noWrap h2
  apply readU64_congr
  intro k hk
  apply mem_writeU64_outside_span s (base + o1) (base + o2 + UInt64.ofNat k) v hF1.2.1
  intro hIn
  unfold inSpan at hIn
  have hkNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAddr : (base + o2 + UInt64.ofNat k).toNat = base.toNat + o2.toNat + k := by
    rw [UInt64.toNat_add, hF2.1, hkNat, Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [hAddr, hF1.1, h8] at hIn
  omega

theorem wordStores_silent_eq (base : Ptr) (ws : List (UInt64 × UInt64)) (s : SvmState) :
    wordStores base ws DeclEvent.silent.emit s = .ok () (Contract.writeWords base s ws) := by
  induction ws generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨off, v⟩
    simp only [wordStores, Contract.writeWords, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact ih (s.writeU64 (base + off) v)

theorem writeWords_memStackOr {base sz : UInt64} (hv : SpanValid base sz)
    (ws : List (UInt64 × UInt64)) (hFit : ∀ p ∈ ws, p.1.toNat + 8 ≤ sz.toNat) (s : SvmState) :
    MemStackOr s (Contract.writeWords base s ws) (inSpan base sz) := by
  induction ws generalizing s with
  | nil => exact MemStackOr.refl s _
  | cons p rest ih =>
    exact (writeU64_memStackOr_inSpan hv (hFit p List.mem_cons_self)).trans_same
      (ih (fun q hq => hFit q (List.mem_cons_of_mem p hq)) (s.writeU64 (base + p.1) p.2))

/-- Check that every offset in `os` is 8-byte disjoint from `off` (pure closed `List UInt64`). -/
def allDisjOff (off : UInt64) : List UInt64 → Bool
  | [] => true
  | o :: rest => (decide (o.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ o.toNat)) && allDisjOff off rest

/-- Check that all offsets in `os` are pairwise 8-byte disjoint. -/
def pairwiseDisjOff : List UInt64 → Bool
  | [] => true
  | o :: rest => allDisjOff o rest && pairwiseDisjOff rest

theorem writeWords_readU64_disj {base sz off : UInt64} (hv : SpanValid base sz)
    (ws : List (UInt64 × UInt64)) (hFit : ∀ p ∈ ws, p.1.toNat + 8 ≤ sz.toNat)
    (hOff : off.toNat + 8 ≤ sz.toNat) (hD : allDisjOff off (ws.map Prod.fst) = true) (s : SvmState) :
    (Contract.writeWords base s ws).readU64 (base + off) = s.readU64 (base + off) := by
  induction ws generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    simp only [List.map_cons, allDisjOff, Bool.and_eq_true, decide_eq_true_eq] at hD
    rw [Contract.writeWords, ih (fun q hq => hFit q (List.mem_cons_of_mem _ hq)) hD.2,
      writeU64_read_ne hv (hFit _ List.mem_cons_self) hOff hD.1]

/-- Pure offset-value lookup without repeated disjointness checks. -/
def lookupW (off : UInt64) : List (UInt64 × UInt64) → Option UInt64
  | [] => none
  | (o, v) :: rest => if o == off then some v else lookupW off rest

theorem writeWords_read_lookup {base sz off v : UInt64} (hv : SpanValid base sz)
    (ws : List (UInt64 × UInt64)) (hFit : ∀ p ∈ ws, p.1.toNat + 8 ≤ sz.toNat)
    (hPair : pairwiseDisjOff (ws.map Prod.fst) = true)
    (hOff : off.toNat + 8 ≤ sz.toNat) (hL : lookupW off ws = some v) (s : SvmState) :
    (Contract.writeWords base s ws).readU64 (base + off) = v := by
  induction ws generalizing s with
  | nil => cases hL
  | cons p rest ih =>
    rcases p with ⟨o, w⟩
    simp only [List.map_cons, pairwiseDisjOff, Bool.and_eq_true] at hPair
    unfold lookupW at hL
    by_cases hEq : (o == off) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hL
      have ho : o = off := of_decide_eq_true hEq
      subst ho hL
      rw [Contract.writeWords,
        writeWords_readU64_disj hv rest (fun q hq => hFit q (List.mem_cons_of_mem _ hq)) hOff hPair.1,
        SvmState.readU64_writeU64_same]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hL
      exact ih (fun q hq => hFit q (List.mem_cons_of_mem _ hq)) hPair.2 hL (s.writeU64 (base + o) w)

theorem writeWords_mem_disj {base sz : UInt64} (hv : SpanValid base sz)
    (ws : List (UInt64 × UInt64)) (hFit : ∀ p ∈ ws, p.1.toNat + 8 ≤ sz.toNat)
    (j : Nat) (hj : j < 8) (hD : allDisjOff 0 (ws.map Prod.fst) = true) (s : SvmState) :
    (Contract.writeWords base s ws).mem (base + UInt64.ofNat j) = s.mem (base + UInt64.ofNat j) := by
  induction ws generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    simp only [List.map_cons, allDisjOff, Bool.and_eq_true, decide_eq_true_eq] at hD
    rw [Contract.writeWords, ih (fun q hq => hFit q (List.mem_cons_of_mem _ hq)) hD.2]
    have hF1 := hv.field_noWrap (hFit (o, v) List.mem_cons_self)
    dsimp only at hF1
    apply mem_writeU64_outside_span s (base + o) (base + UInt64.ofNat j) v hF1.2.1
    intro hIn
    unfold inSpan at hIn
    have hjNat : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAddr : (base + UInt64.ofNat j).toNat = base.toNat + j := by
      have hSz8 : 8 ≤ sz.toNat := by
        have hP := hFit (o, v) List.mem_cons_self
        dsimp only at hP
        omega
      have h0Nat : (0 : UInt64).toNat = 0 := rfl
      have hWrap := (hv.field_noWrap (by omega : (0 : UInt64).toNat + 8 ≤ sz.toNat)).2.1
      rw [UInt64.add_zero] at hWrap
      rw [UInt64.toNat_add, hjNat, Nat.mod_eq_of_lt (by omega)]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [hAddr, hF1.1, h8] at hIn
    rw [h0] at hD
    omega

private theorem writeU64_w0_readU32 (s : SvmState) (base : UInt64) (b d f : UInt8)
    (hv : SpanValid base Dex.size) :
    let w0 := MAGIC_DEX.toUInt64 ||| (b.toUInt64 <<< 40) ||| (d.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56)
    (s.writeU64 (base + 0) w0).readU32 (base + 0) = MAGIC_DEX := by
  have hp : base.toNat + 8 ≤ 2 ^ 64 := by
    simpa [UInt64.add_zero] using (hv.field_noWrap (by decide : (0 : UInt64).toNat + 8 ≤ Dex.size.toNat)).2.1
  intro w0
  simp only [UInt64.add_zero]
  unfold SvmState.readU32
  have h0 := writeU64_mem_byte s base w0 0 (by decide) hp
  have h1 := writeU64_mem_byte s base w0 1 (by decide) hp
  have h2 := writeU64_mem_byte s base w0 2 (by decide) hp
  have h3 := writeU64_mem_byte s base w0 3 (by decide) hp
  simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
    show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, UInt64.add_zero] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  exact dex_w0_magic b d f

private theorem writeU64_w0_readU8 (s : SvmState) (base : UInt64) (b d f : UInt8)
    (hv : SpanValid base Dex.size) :
    let w0 := MAGIC_DEX.toUInt64 ||| (b.toUInt64 <<< 40) ||| (d.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56)
    (s.writeU64 (base + 0) w0).readU8 (base + 4) = 0 ∧
    (s.writeU64 (base + 0) w0).readU8 (base + 5) = b ∧
    (s.writeU64 (base + 0) w0).readU8 (base + 6) = d ∧
    (s.writeU64 (base + 0) w0).readU8 (base + 7) = f := by
  have hp : base.toNat + 8 ≤ 2 ^ 64 := by
    simpa [UInt64.add_zero] using (hv.field_noWrap (by decide : (0 : UInt64).toNat + 8 ≤ Dex.size.toNat)).2.1
  have hB := dex_w0_bytes b d f
  intro w0
  dsimp only [SvmState.readU8]
  simp only [UInt64.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (writeU64_mem_byte s base w0 4 (by decide) hp).trans hB.1
  · simpa using (writeU64_mem_byte s base w0 5 (by decide) hp).trans hB.2.1
  · simpa using (writeU64_mem_byte s base w0 6 (by decide) hp).trans hB.2.2.1
  · simpa using (writeU64_mem_byte s base w0 7 (by decide) hp).trans hB.2.2.2

private theorem dex_writeWords_spec (base : Ptr) (b d f : UInt8) (mK vK : Pubkey) (s : SvmState)
    (hv : SpanValid base Dex.size) :
    let w0 := MAGIC_DEX.toUInt64 ||| (b.toUInt64 <<< 40) ||| (d.toUInt64 <<< 48) ||| (f.toUInt64 <<< 56)
    let ws : List (UInt64 × UInt64) :=
      [(0, w0), (8, mK.w0), (16, mK.w1), (24, mK.w2), (32, mK.w3),
       (40, vK.w0), (48, vK.w1), (56, vK.w2), (64, vK.w3),
       (72, 1), (80, 0), (88, 0), (96, 0), (104, 0), (112, 0), (120, 0), (128, 0)]
    Dex.read (Contract.writeWords base s ws) base = { Dex.zero with
      magic := MAGIC_DEX
      vaultBump := b
      decimals := d
      allowFreeze := f
      quoteMint := mK
      vaultPda := vK
      nextMarketId := 1 } ∧
    MemStackOr s (Contract.writeWords base s ws) (inSpan base Dex.size) := by
  intro w0 ws
  let wsTail : List (UInt64 × UInt64) :=
    [(8, mK.w0), (16, mK.w1), (24, mK.w2), (32, mK.w3),
     (40, vK.w0), (48, vK.w1), (56, vK.w2), (64, vK.w3),
     (72, 1), (80, 0), (88, 0), (96, 0), (104, 0), (112, 0), (120, 0), (128, 0)]
  have hFitTail : ∀ p ∈ wsTail, p.1.toNat + 8 ≤ Dex.size.toNat := by
    intro p hp
    simp only [wsTail, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  have hFit : ∀ p ∈ ws, p.1.toNat + 8 ≤ Dex.size.toNat := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hT
    · dsimp only
      decide
    · exact hFitTail p hT
  have hPair : pairwiseDisjOff (ws.map Prod.fst) = true := by
    have hOffs : ws.map Prod.fst = [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128] := rfl
    rw [hOffs]
    decide
  have hDisj0 : allDisjOff 0 (wsTail.map Prod.fst) = true := by
    have hOffs : wsTail.map Prod.fst = [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128] := rfl
    rw [hOffs]
    decide
  refine ⟨?_, writeWords_memStackOr hv ws hFit s⟩
  have hLk : ∀ (off v : UInt64), off.toNat + 8 ≤ Dex.size.toNat → lookupW off ws = some v →
      (Contract.writeWords base s ws).readU64 (base + off) = v :=
    fun off v hO hL => writeWords_read_lookup hv ws hFit hPair hO hL s
  have hMem0 : ∀ j : Nat, j < 8 →
      (Contract.writeWords base s ws).mem (base + UInt64.ofNat j) =
      (s.writeU64 (base + 0) w0).mem (base + UInt64.ofNat j) := fun j hj => by
    rw [show ws = (0, w0) :: wsTail from rfl, Contract.writeWords]
    exact writeWords_mem_disj hv wsTail hFitTail j hj hDisj0 (s.writeU64 (base + 0) w0)
  have hW0 : (Contract.writeWords base s ws).readU32 (base + 0) = MAGIC_DEX := by
    have hEq : (Contract.writeWords base s ws).readU32 (base + 0) =
        (s.writeU64 (base + 0) w0).readU32 (base + 0) := by
      simp only [UInt64.add_zero]
      unfold SvmState.readU32
      have m0 := hMem0 0 (by decide)
      have m1 := hMem0 1 (by decide)
      have m2 := hMem0 2 (by decide)
      have m3 := hMem0 3 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, UInt64.add_zero] at m0 m1 m2 m3
      rw [m0, m1, m2, m3]
    exact hEq.trans (writeU64_w0_readU32 s base b d f hv)
  have hW0B := writeU64_w0_readU8 s base b d f hv
  unfold Dex.read Dex.zero readPubkey
  simp only [Dex.magicOff, Dex.versionOff, Dex.vaultBumpOff, Dex.decimalsOff, Dex.allowFreezeOff,
    Dex.quoteMintOff, Dex.vaultPdaOff, Dex.nextMarketIdOff, Dex.nextPortfolioIdOff,
    Dex.vaultBalanceOff, Dex.totalCapitalOff, Dex.totalInsuranceOff, Dex.totalResidualOff,
    Dex.totalRewardsOff, Dex.totalBufferOff, UInt64.add_assoc,
    show (8 : UInt64) + 8 = 16 by decide, show (8 : UInt64) + 16 = 24 by decide,
    show (8 : UInt64) + 24 = 32 by decide, show (40 : UInt64) + 8 = 48 by decide,
    show (40 : UInt64) + 16 = 56 by decide, show (40 : UInt64) + 24 = 64 by decide]
  have hQ : Pubkey.mk ((Contract.writeWords base s ws).readU64 (base + 8))
      ((Contract.writeWords base s ws).readU64 (base + 16))
      ((Contract.writeWords base s ws).readU64 (base + 24))
      ((Contract.writeWords base s ws).readU64 (base + 32)) = mK := by
    cases mK
    simp only [Pubkey.mk.injEq]
    exact ⟨hLk 8 _ (by decide) rfl, hLk 16 _ (by decide) rfl,
      hLk 24 _ (by decide) rfl, hLk 32 _ (by decide) rfl⟩
  have hV : Pubkey.mk ((Contract.writeWords base s ws).readU64 (base + 40))
      ((Contract.writeWords base s ws).readU64 (base + 48))
      ((Contract.writeWords base s ws).readU64 (base + 56))
      ((Contract.writeWords base s ws).readU64 (base + 64)) = vK := by
    cases vK
    simp only [Pubkey.mk.injEq]
    exact ⟨hLk 40 _ (by decide) rfl, hLk 48 _ (by decide) rfl,
      hLk 56 _ (by decide) rfl, hLk 64 _ (by decide) rfl⟩
  simp only [Dex.mk.injEq]
  exact ⟨hW0, (hMem0 4 (by decide)).trans hW0B.1, (hMem0 5 (by decide)).trans hW0B.2.1,
    (hMem0 6 (by decide)).trans hW0B.2.2.1, (hMem0 7 (by decide)).trans hW0B.2.2.2,
    hQ, hV, hLk 72 _ (by decide) rfl, hLk 80 _ (by decide) rfl, hLk 88 _ (by decide) rfl,
    hLk 96 _ (by decide) rfl, hLk 104 _ (by decide) rfl, hLk 112 _ (by decide) rfl,
    hLk 120 _ (by decide) rfl, hLk 128 _ (by decide) rfl⟩

/-- Backward spec for Op 0 (`initDexWriteHandler`): produces the exact 17-word genesis `Dex`
    record and restricts memory writes strictly to `inSpan dex.dataPtr Dex.size`. -/
theorem initDexWrite_spec (dex admin mint vaultPda tokProg sysProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s t : SvmState)
    (hv : SpanValid (AccountView.dataPtr dex) Dex.size)
    (h : initDexWriteHandler.run (SolanaM.pure 0)
      ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩ s = .ok () t) :
    Dex.read t (AccountView.dataPtr dex) = { Dex.zero with
      magic := MAGIC_DEX
      vaultBump := s.readU8 (ix.ptr + 1)
      decimals := s.readU8 (ix.ptr + 2)
      allowFreeze := s.readU8 (ix.ptr + 3)
      quoteMint := readPubkey s (AccountView.keyPtr mint)
      vaultPda := readPubkey s (AccountView.keyPtr vaultPda)
      nextMarketId := 1 } ∧
    MemStackOr s t (inSpan (AccountView.dataPtr dex) Dex.size) := by
  let cur : Query.Cursor (Fin 6) := ⟨slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩
  have hUnf : initDexWriteHandler.run (SolanaM.pure 0) cur s =
      (do
        SolanaM.require (ix.len ≥ 12) Err.invalidInstructionData
        let a ← (guardedRead initDexWriteHandler.specs initDexWriteHandler.errAlias
          initDexWriteHandler.distinct initDexWriteHandler.read).run cur
        let sl ← SolanaM.pure (0 : UInt64)
        let b ← (initDexWriteHandler.compute a sl).run
        (initDexWriteHandler.fields a sl b).emit (cur.slot 0).dataPtr DeclEvent.silent.emit) s := rfl
  rw [hUnf] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨a, s1, hGRd, hComp⟩ := (bind_ok_iff ..).mp h
  unfold guardedRead at hGRd
  obtain ⟨_, s2, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, s3, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  rw [(SvmStep.ok.inj hSp).2.symm] at hDist
  rw [(SvmStep.ok.inj hDist).2.symm] at hRd
  have hRdUnf : initDexWriteHandler.read.run cur s =
      (do
        let hdr ← loadU64 ix.ptr 0
        let mintKey ← (readKey (l := 12) 2).run cur
        let vaultKey ← (readKey (l := 12) 3).run cur
        SolanaM.pure (hdr, mintKey, vaultKey)) s := rfl
  rw [hRdUnf] at hRd
  obtain ⟨hdr, s1a, hHdr, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hHdr
  rw [← hHdr.1, ← hHdr.2] at hRd
  obtain ⟨mintKey, s1b, hMintR, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hS1b, hMintEq⟩ := readKey_run_ok _ _ _ _ _ hMintR
  rw [hS1b, hMintEq] at hRd
  obtain ⟨vaultKey, s1c, hVaultR, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hS1c, hVaultEq⟩ := readKey_run_ok _ _ _ _ _ hVaultR
  rw [hS1c, hVaultEq] at hRd
  obtain ⟨hAEq, hS1Eq⟩ := SvmStep.ok.inj hRd
  rw [← hAEq, ← hS1Eq] at hComp
  obtain ⟨sl, sSl, hSl, hComp⟩ := (bind_ok_iff ..).mp hComp
  simp only [SolanaM.pure, SvmStep.ok.injEq] at hSl
  rw [← hSl.1, ← hSl.2] at hComp
  obtain ⟨_, sC, hC, hEmit⟩ := (bind_ok_iff ..).mp hComp
  simp only [initDexWriteHandler, Pure.pure, Scalar.pure, SolanaM.pure, SvmStep.ok.injEq] at hC
  rw [← hC.2] at hEmit
  dsimp only [cur, slot6] at hEmit
  rw [LeanSVM.Writes.valid, wordStores_silent_eq] at hEmit
  obtain ⟨_, hTEq⟩ := SvmStep.ok.inj hEmit
  rw [← hTEq]
  have hb : ((s.readU64 (ix.ptr + 0) >>> 8) &&& 0xFF) = (s.readU8 (ix.ptr + 1)).toUInt64 := by
    rw [byte_mask_eq_toUInt64, UInt64.add_zero]
    congr 1
    simpa [SvmState.readU8] using readU64_mem_byte s ix.ptr 1 (by decide)
  have hd : ((s.readU64 (ix.ptr + 0) >>> 16) &&& 0xFF) = (s.readU8 (ix.ptr + 2)).toUInt64 := by
    rw [byte_mask_eq_toUInt64, UInt64.add_zero]
    congr 1
    simpa [SvmState.readU8] using readU64_mem_byte s ix.ptr 2 (by decide)
  have hf : ((s.readU64 (ix.ptr + 0) >>> 24) &&& 0xFF) = (s.readU8 (ix.ptr + 3)).toUInt64 := by
    rw [byte_mask_eq_toUInt64, UInt64.add_zero]
    congr 1
    simpa [SvmState.readU8] using readU64_mem_byte s ix.ptr 3 (by decide)
  have hWs : (initDexWriteHandler.fields (s.readU64 (ix.ptr + 0),
      readPubkey s (AccountView.keyPtr mint), readPubkey s (AccountView.keyPtr vaultPda)) 0 ()).words =
      ([(0, MAGIC_DEX.toUInt64 ||| ((s.readU8 (ix.ptr + 1)).toUInt64 <<< 40) |||
          ((s.readU8 (ix.ptr + 2)).toUInt64 <<< 48) ||| ((s.readU8 (ix.ptr + 3)).toUInt64 <<< 56)),
       (8, (readPubkey s (AccountView.keyPtr mint)).w0),
       (16, (readPubkey s (AccountView.keyPtr mint)).w1),
       (24, (readPubkey s (AccountView.keyPtr mint)).w2),
       (32, (readPubkey s (AccountView.keyPtr mint)).w3),
       (40, (readPubkey s (AccountView.keyPtr vaultPda)).w0),
       (48, (readPubkey s (AccountView.keyPtr vaultPda)).w1),
       (56, (readPubkey s (AccountView.keyPtr vaultPda)).w2),
       (64, (readPubkey s (AccountView.keyPtr vaultPda)).w3),
       (72, 1), (80, 0), (88, 0), (96, 0), (104, 0), (112, 0), (120, 0), (128, 0)] : List (UInt64 × UInt64)) := by
    simp only [initDexWriteHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
      Dex.magicOff, Dex.quoteMintOff, Dex.vaultPdaOff, Dex.nextMarketIdOff, hb, hd, hf]
    rfl
  rw [hWs]
  exact dex_writeWords_spec (AccountView.dataPtr dex) (s.readU8 (ix.ptr + 1))
    (s.readU8 (ix.ptr + 2)) (s.readU8 (ix.ptr + 3))
    (readPubkey s (AccountView.keyPtr mint)) (readPubkey s (AccountView.keyPtr vaultPda)) s hv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.InitDexDslSpec."

end Percolator.Verify.InitDexDslSpec
