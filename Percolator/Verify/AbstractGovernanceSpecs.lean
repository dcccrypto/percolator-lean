import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.TxEnv
import Percolator.Verify.AbstractGovernanceSpecsCore
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-! ## 4. Record allocation: System-program calls only -/
/-- One System-program call: the trace grows by one invocation whose program key is `sysProg.key`. -/
abbrev SystemCall (sysProg : AccountView) (spent : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat - spent ≤ t.stackSp.toNat ∧ ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ inv.progKeyPtr = keyPtr sysProg
set_option hygiene false in
/-- Closes `SystemCall` after `svm_symexec`: the preparation writes keep the CPI trace and the stack pointer of
    the allocation, and the successful invocation appends one entry whose program key is the header's. -/
local macro "system_call " defs:ident* : tactic => `(tactic| (
  unfold $defs* at run
  svm_symexec run
  repeat cases ‹_ = SvmStep.ok () _›
  subst_vars
  have sp : (s.stackSp - _).toNat - 0 ≤ _ := hstack.1
  exact ⟨by omega, _, (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hcpi).1 rfl,
    (memReadU64_eq_readU64 ..).trans hwriteInstruction_1.program⟩))
theorem transfer_trace {sysProg a b : AccountView} {l : UInt64} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (run : systemTransfer sysProg a b l s = .ok () t) : SystemCall sysProg 200 s t := by
  system_call systemTransfer
theorem allocate_trace {sysProg a : AccountView} {size seeds : UInt64} {s t : SvmState}
    (room : 144 ≤ s.stackSp.toNat) (run : Token2022.systemAllocateWithSeeds sysProg a size seeds 4 s = .ok () t) :
    SystemCall sysProg 144 s t := by
  system_call Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup
theorem assign_trace {sysProg a : AccountView} {owner seeds : UInt64} {s t : SvmState}
    (room : 168 ≤ s.stackSp.toNat) (run : Token2022.systemAssignWithSeeds sysProg a owner seeds 4 s = .ok () t) :
    SystemCall sysProg 168 s t := by
  system_call Token2022.systemAssignWithSeeds Token2022.writeSignerGroup
/-- `allocTail` invokes only the System program: every invocation it appends to the CPI trace names
    `sysProg.key` as its program. -/
theorem allocTail_system_only {payer acc sysProg : AccountView} {progId buf : Ptr} {size lamports : UInt64}
    {s t : SvmState} (room : 512 ≤ s.stackSp.toNat)
    (run : allocTail payer acc sysProg progId size lamports buf s = .ok () t) :
    ∃ invs, t.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg := by
  unfold allocTail at run
  split at run
  case' isTrue =>
    obtain ⟨_, u, paid, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp, inv, grown, prog⟩ := transfer_trace (by omega) paid
  all_goals
    obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
    obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
  · exact ⟨[inv, inv₂, inv₃], by simp [*], by simp [*]⟩
  · exact ⟨[inv₂, inv₃], by simp [*], by simp [*]⟩
/-- What a successful record allocation checked in `s`, left untouched up to `mid` (the state handed to the
    System program) and invoked up to `s'`. The System program is pinned by its all-zero key, the record sits at
    the canonical program address of `[tag, k1, k2]`, the prefix writes no byte of the account input region (no
    realm, escrow, config, pool or token account) and invokes nothing, and every invocation of the whole
    instruction names `sysProg.key` as its program: no token-program call, so no `MintTo` and no transfer. -/
abbrev Allocated (s mid s' : SvmState) (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr)
    (len : UInt64) : Prop :=
  accKey s sysProg = systemProgId ∧ AtCanonicalPda s acc progId tag k1 k2 len ∧ WritesOnly s mid [] ∧
  mid.cpiTrace = s.cpiTrace ∧
  ∃ invs, s'.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg
theorem allocated {payer acc sysProg : AccountView} {progId k1 k2 buf : Ptr} {tag : UInt32}
    {len size lamports : UInt64} {s mid s' : SvmState} (hLo : 616 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pre : allocPrefix acc sysProg progId tag k1 k2 len s = .ok buf mid)
    (tail : allocTail payer acc sysProg progId size lamports buf mid = .ok () s') :
    Allocated s mid s' acc sysProg progId tag k1 k2 len := by
  have run := pre
  unfold allocPrefix at pre run
  svm_symexec pre
  obtain ⟨-, run⟩ := SymExec.step_checkSystemProg run
  obtain ⟨b, u, derive, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  have quiet : mid.cpiTrace = s.cpiTrace := hpost ▸ derivePda_trace ⟨by omega, hHi⟩ derive
  exact ⟨hsysProg, atCanonicalPda (len := len) hF₁ hHi hderivePda hreq, fun x high _ =>
    input_mem_kept hF₁ hHi x (by omega), quiet, quiet ▸ allocTail_system_only (Nat.le_trans (by omega) hstack.1) tail⟩
theorem drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold drainClosedAccount at h
  svm_symexec h
  have _redundant := hAccMagicDisj
  rw [← UInt64.add_zero (dataPtr acc)] at hDestMagicDisj ⊢
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
abbrev DrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
/-- What a successful `FinalizeProposal` checked in `s` and wrote in `s'`. -/
abbrev Finalized (s s' : SvmState) (prop realm mint : AccountView) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max p.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  p.realm = readPubkey s (keyPtr realm) ∧ r.mint = readPubkey s (keyPtr mint) ∧
  p.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧ p.actionKind ≠ 3 ∧ p.passed = 0 ∧
  supply < 2 * p.yesVotes.toNat ∧ supply / 2 < p.yesVotes.toNat ∧
  (SpanValid (dataPtr prop) GovProposal.size → GovProposal.read s' (dataPtr prop) = { p with passed := 1 } ∧
    WritesOnly s s' [(dataPtr prop, GovProposal.size)])
private theorem skipAccounts_step {cur nxt : Ptr} {rem : UInt64} {s : SvmState}
    (hne : rem ≠ 0) (hn : nextCursor cur s = .ok nxt s) :
    skipAccounts cur rem s = skipAccounts nxt (rem - 1) s := by
  rw [skipAccounts]
  simp [hne, Bind.bind, SolanaM.bind, hn]

private theorem u32_bytes_roundtrip (b0 b1 b2 b3 : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    u.toUInt16.toUInt8 = b0 ∧ (u.toUInt16 >>> 8).toUInt8 = b1 ∧
    (u >>> 16).toUInt16.toUInt8 = b2 ∧ ((u >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
  have hGe : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, hi, show i < 16 by omega, show i < 32 by omega, decide_true, Bool.true_and]
    simp [hi, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega, show i < 16 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, hi, show i < 16 by omega, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + i) (by omega), hGe _ (16 + i - 8) (by omega), show ¬ 16 + i < 8 by omega,
      show ¬ 16 + i < 16 by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
      show i < 32 by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
      UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    simp [hi, hGe _ (16 + (8 + i)) (by omega), hGe _ (16 + (8 + i) - 8) (by omega),
      show 8 + i < 16 by omega, show ¬ 16 + (8 + i) < 8 by omega,
      show ¬ 16 + (8 + i) < 16 by omega, show ¬ 16 + (8 + i) < 24 by omega,
      show 16 + (8 + i) < 32 by omega, show 16 + (8 + i) - 24 = i by omega]

private theorem patchPassedWord0_halves (lo hi : UInt32) (st : UInt8) :
    let w := Percolator.Governance.Impl.patchPassedWord0 (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) st
    w.toUInt32 = lo ∧ (w >>> 32).toUInt32 = ((hi &&& 0xFFFFFF00) ||| st.toUInt32) := by
  dsimp only [Percolator.Governance.Impl.patchPassedWord0]
  have hMaskLow : ∀ (j : Fin 32), (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD j.val = true := by
    decide
  have hMaskHigh : ∀ (j : Fin 32),
      (0xFFFFFF00FFFFFFFF#64 : BitVec 64).getLsbD (32 + j.val) =
        (0xFFFFFF00#32 : BitVec 32).getLsbD j.val := by
    decide
  constructor
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, show i < 64 by omega, decide_true, Bool.true_and]
    simp [hiLt, show i < 64 by omega, hMaskLow ⟨i, hiLt⟩]
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    have hGe32 : (lo.toBitVec).getLsbD (32 + i) = false :=
      BitVec.getLsbD_of_ge lo.toBitVec (32 + i) (by omega)
    have hMH : (0xFFFFFF00FFFFFFFF#64 : BitVec 64)[32 + i]'(by omega) =
        (0xFFFFFF00#32 : BitVec 32)[i]'hiLt := hMaskHigh ⟨i, hiLt⟩
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_and, UInt8.toBitVec_toUInt32,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hiLt, decide_true, Bool.true_and]
    simp [hiLt, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
      show i < 64 by omega, hMH]

private theorem writeU32_readU32_eq (s : SvmState) (p : Ptr) :
    s.writeU32 p (s.readU32 p) = s := by
  have hb := u32_bytes_roundtrip (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  have h21 : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU32]
    congr 1
    funext a
    rw [h21, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 3
    · subst h3
      simp
    · by_cases h2 : a = p + 2
      · subst h2
        simp [beq_iff_eq, h3]
      · by_cases h1 : a = p + 1
        · subst h1
          simp [beq_iff_eq, h3, h2]
        · by_cases h0 : a = p
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem u32_patch_low_byte (b0 b1 b2 b3 st : UInt8) :
    let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    ((u &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  have hGe8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  have hM0 : ∀ (j : Fin 8), (0xFFFFFF00#32 : BitVec 32)[j.val]'(by omega) = false := by decide
  have hM1 : ∀ (j : Fin 32), 8 ≤ j.val → (0xFFFFFF00#32 : BitVec 32)[j.val] = true := by decide
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hiLt, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [hM0 ⟨i, h8⟩, h8, hiLt, show i < 16 by omega, show i < 24 by omega]
  · simp [hM1 ⟨i, hiLt⟩ (show 8 ≤ i by omega), hGe8 _ i (by omega), h8, hiLt]

private theorem writeU64_patchPassedWord0_eq_writeU8 (s : SvmState) (p : Ptr) (st : UInt8) :
    s.writeU64 p (Percolator.Governance.Impl.patchPassedWord0 (s.readU64 p) st) =
      s.writeU8 (p + 4) st := by
  have hh := patchPassedWord0_halves (s.readU32 p) (s.readU32 (p + 4)) st
  simp only [SvmState.writeU64, SvmState.readU64]
  rw [hh.1, hh.2, writeU32_readU32_eq]
  have hPatch : ((s.readU32 (p + 4) &&& (0xFFFFFF00 : UInt32)) ||| st.toUInt32) =
      st.toUInt32 ||| ((s.mem (p + 4 + 1)).toUInt32 <<< 8) |||
      ((s.mem (p + 4 + 2)).toUInt32 <<< 16) ||| ((s.mem (p + 4 + 3)).toUInt32 <<< 24) := by
    unfold SvmState.readU32
    exact u32_patch_low_byte _ _ _ _ st
  rw [hPatch]
  have hb := u32_bytes_roundtrip st (s.mem (p + 4 + 1)) (s.mem (p + 4 + 2)) (s.mem (p + 4 + 3))
  have h421 : p + 4 + 2 + 1 = p + 4 + 3 := by
    rw [UInt64.add_assoc]
    rfl
  cases s with
  | mk mem _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    congr 1
    funext a
    rw [h421, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    by_cases h3 : a = p + 4 + 3
    · subst h3
      simp [beq_iff_eq, show p + 4 + 3 ≠ p + 4 by
        intro heq
        have := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add] at this
        change ((p + 4).toNat + 3) % 2 ^ 64 = (p + 4).toNat at this
        have hlt := (p + 4).toNat_lt
        omega]
    · by_cases h2 : a = p + 4 + 2
      · subst h2
        simp [beq_iff_eq, h3, show p + 4 + 2 ≠ p + 4 by
          intro heq
          have := congrArg UInt64.toNat heq
          rw [UInt64.toNat_add] at this
          change ((p + 4).toNat + 2) % 2 ^ 64 = (p + 4).toNat at this
          have hlt := (p + 4).toNat_lt
          omega]
      · by_cases h1 : a = p + 4 + 1
        · subst h1
          simp [beq_iff_eq, h3, h2, show p + 4 + 1 ≠ p + 4 by
            intro heq
            have := congrArg UInt64.toNat heq
            rw [UInt64.toNat_add] at this
            change ((p + 4).toNat + 1) % 2 ^ 64 = (p + 4).toNat at this
            have hlt := (p + 4).toNat_lt
            omega]
        · by_cases h0 : a = p + 4
          · subst h0
            simp [beq_iff_eq, h3, h2, h1]
          · simp [beq_iff_eq, h3, h2, h1, h0]

private theorem u64_add_no_overflow_of_ge {a b : UInt64} (h : a + b ≥ a) :
    a.toNat + b.toNat < 2 ^ 64 := by
  have hle := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_add] at hle
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

private theorem u64_sub1_toNat {x : UInt64} (h : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le (a := x) (b := 1) (UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ _
    omega))]
  rfl

private theorem u64_ne_zero_of_pos {x : UInt64} (h : 1 ≤ x.toNat) : x ≠ 0 :=
  fun hz => by simp [hz] at h

private theorem skip3_eq {input next next_1 next_2 after : Ptr} {s : SvmState}
    (hGe : s.readU64 input ≥ 3)
    (hc0 : nextCursor (firstAccount input) s = .ok next s)
    (hc1 : nextCursor next s = .ok next_1 s)
    (hc2 : nextCursor next_1 s = .ok next_2 s)
    (hsk : skipAccounts next_2 (s.readU64 input - 3) s = .ok after s) :
    parseIxOnly input s =
      .ok (s.readU64 input, firstAccount input,
        { ptr := after + 8, len := s.readU64 after }, after + 8 + s.readU64 after) s := by
  let num := s.readU64 input
  have hGe3 : 3 ≤ num.toNat := UInt64.le_iff_toNat_le.mp hGe
  have h1 := u64_sub1_toNat (x := num) (by omega)
  have h2 := u64_sub1_toNat (x := num - 1) (by omega)
  have h3 := u64_sub1_toNat (x := num - 1 - 1) (by omega)
  have hSub3 : num - 1 - 1 - 1 = num - 3 := by
    apply UInt64.toNat_inj.mp
    rw [h3, h2, h1, UInt64.toNat_sub_of_le (a := num) (b := 3) (UInt64.le_iff_toNat_le.mpr hGe3)]
    change num.toNat - 1 - 1 - 1 = num.toNat - 3
    omega
  have hSkip : skipAccounts (firstAccount input) num s = .ok after s := by
    rw [skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc0,
      skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc1,
      skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc2, hSub3]
    exact hsk
  unfold parseIxOnly
  simp [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, numAccounts, rawLoadU64, hSkip, num]

private theorem skip4_eq {input next next_1 next_2 next_3 after : Ptr} {s : SvmState}
    (hGe : s.readU64 input ≥ 4)
    (hc0 : nextCursor (firstAccount input) s = .ok next s)
    (hc1 : nextCursor next s = .ok next_1 s)
    (hc2 : nextCursor next_1 s = .ok next_2 s)
    (hc3 : nextCursor next_2 s = .ok next_3 s)
    (hsk : skipAccounts next_3 (s.readU64 input - 4) s = .ok after s) :
    parseIxOnly input s =
      .ok (s.readU64 input, firstAccount input,
        { ptr := after + 8, len := s.readU64 after }, after + 8 + s.readU64 after) s := by
  let num := s.readU64 input
  have hGe4 : 4 ≤ num.toNat := UInt64.le_iff_toNat_le.mp hGe
  have h1 := u64_sub1_toNat (x := num) (by omega)
  have h2 := u64_sub1_toNat (x := num - 1) (by omega)
  have h3 := u64_sub1_toNat (x := num - 1 - 1) (by omega)
  have h4 := u64_sub1_toNat (x := num - 1 - 1 - 1) (by omega)
  have hSub4 : num - 1 - 1 - 1 - 1 = num - 4 := by
    apply UInt64.toNat_inj.mp
    rw [h4, h3, h2, h1, UInt64.toNat_sub_of_le (a := num) (b := 4) (UInt64.le_iff_toNat_le.mpr hGe4)]
    change num.toNat - 1 - 1 - 1 - 1 = num.toNat - 4
    omega
  have hSkip : skipAccounts (firstAccount input) num s = .ok after s := by
    rw [skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc0,
      skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc1,
      skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc2,
      skipAccounts_step (u64_ne_zero_of_pos (by omega)) hc3, hSub4]
    exact hsk
  unfold parseIxOnly
  simp [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, numAccounts, rawLoadU64, hSkip, num]

private theorem mem_eq_u32 {s1 s2 : SvmState} {p : Ptr} {off : UInt64}
    (h0 : s1.mem (p + off) = s2.mem (p + off))
    (h1 : s1.mem (p + off + 1) = s2.mem (p + off + 1))
    (h2 : s1.mem (p + off + 2) = s2.mem (p + off + 2))
    (h3 : s1.mem (p + off + 3) = s2.mem (p + off + 3)) :
    s1.readU32 (p + off) = s2.readU32 (p + off) := by
  simp only [SvmState.readU32, h0, h1, h2, h3]

private theorem mem_eq_u64 {s1 s2 : SvmState} {p : Ptr} {off : UInt64}
    (h : ∀ j : Nat, j < 8 → s1.mem (p + off + UInt64.ofNat j) = s2.mem (p + off + UInt64.ofNat j)) :
    s1.readU64 (p + off) = s2.readU64 (p + off) := by
  have h0 : s1.mem (p + off) = s2.mem (p + off) := by simpa using h 0 (by omega)
  have h1 : s1.mem (p + off + 1) = s2.mem (p + off + 1) := h 1 (by omega)
  have h2 : s1.mem (p + off + 2) = s2.mem (p + off + 2) := h 2 (by omega)
  have h3 : s1.mem (p + off + 3) = s2.mem (p + off + 3) := h 3 (by omega)
  have h4 : s1.mem (p + off + 4) = s2.mem (p + off + 4) := h 4 (by omega)
  have h5 : s1.mem (p + off + 4 + 1) = s2.mem (p + off + 4 + 1) := by
    rw [UInt64.add_assoc]
    exact h 5 (by omega)
  have h6 : s1.mem (p + off + 4 + 2) = s2.mem (p + off + 4 + 2) := by
    rw [UInt64.add_assoc]
    exact h 6 (by omega)
  have h7 : s1.mem (p + off + 4 + 3) = s2.mem (p + off + 4 + 3) := by
    rw [UInt64.add_assoc]
    exact h 7 (by omega)
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem mem_eq_pubkey {s1 s2 : SvmState} {p : Ptr} {off : UInt64}
    (h : ∀ j : Nat, j < 32 → s1.mem (p + off + UInt64.ofNat j) = s2.mem (p + off + UInt64.ofNat j)) :
    readPubkey s1 (p + off) = readPubkey s2 (p + off) := by
  unfold readPubkey
  have hw : ∀ k : Nat, k < 4 →
      s1.readU64 (p + off + UInt64.ofNat (8 * k)) = s2.readU64 (p + off + UInt64.ofNat (8 * k)) := by
    intro k hk
    apply mem_eq_u64 (p := p + off) (off := UInt64.ofNat (8 * k))
    intro j hj
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact h (8 * k + j) (by omega)
  have w0 : s1.readU64 (p + off) = s2.readU64 (p + off) := by simpa using hw 0 (by omega)
  have w1 : s1.readU64 (p + off + 8) = s2.readU64 (p + off + 8) := hw 1 (by omega)
  have w2 : s1.readU64 (p + off + 16) = s2.readU64 (p + off + 16) := hw 2 (by omega)
  have w3 : s1.readU64 (p + off + 24) = s2.readU64 (p + off + 24) := hw 3 (by omega)
  simp only [w0, w1, w2, w3]

private theorem govProposal_read_congr {s1 s2 : SvmState} {p : Ptr}
    (hEq : ∀ k : Nat, k < GovProposal.size.toNat →
      s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    GovProposal.read s1 p = GovProposal.read s2 p := by
  have hOff : ∀ (off : UInt64) (j : Nat), off.toNat + j < GovProposal.size.toNat →
      s1.mem (p + off + UInt64.ofNat j) = s2.mem (p + off + UInt64.ofNat j) := by
    intro off j hlt
    have hSum : off + UInt64.ofNat j = UInt64.ofNat (off.toNat + j) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      have : off.toNat + j < 144 := hlt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.add_assoc, hSum]
    exact hEq (off.toNat + j) hlt
  unfold GovProposal.read
  congr 1
  · exact mem_eq_u32 (by simpa using hEq 0 (by decide)) (by simpa using hEq 1 (by decide))
      (by simpa using hEq 2 (by decide)) (by simpa using hEq 3 (by decide))
  · exact hEq 4 (by decide)
  · exact hEq 5 (by decide)
  · exact hEq 6 (by decide)
  · exact mem_eq_pubkey fun j hj => hOff GovProposal.realmOff j (by
      change 8 + j < 144
      omega)
  · exact mem_eq_u64 fun j hj => hOff GovProposal.proposalIdOff j (by
      change 40 + j < 144
      omega)
  · exact mem_eq_pubkey fun j hj => hOff GovProposal.targetKeyOff j (by
      change 48 + j < 144
      omega)
  · exact mem_eq_pubkey fun j hj => hOff GovProposal.receiptProgramOff j (by
      change 80 + j < 144
      omega)
  · exact mem_eq_u64 fun j hj => hOff GovProposal.newValueOff j (by
      change 112 + j < 144
      omega)
  · exact mem_eq_u64 fun j hj => hOff GovProposal.votingEndSlotOff j (by
      change 120 + j < 144
      omega)
  · exact mem_eq_u64 fun j hj => hOff GovProposal.snapshotSupplyOff j (by
      change 128 + j < 144
      omega)
  · exact mem_eq_u64 fun j hj => hOff GovProposal.yesVotesOff j (by
      change 136 + j < 144
      omega)

private theorem u64_add_ne_of_ne {p a b : UInt64} (hne : a ≠ b) : p + a ≠ p + b := by
  intro heq
  apply hne
  apply UInt64.toNat_inj.mp
  have hNat := congrArg UInt64.toNat heq
  rw [UInt64.toNat_add, UInt64.toNat_add] at hNat
  have hp := p.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

private theorem govProposal_read_writeU8_passed {s s1 : SvmState} {p : Ptr} {st : UInt8}
    (hEq : ∀ k : Nat, k < GovProposal.size.toNat →
      s1.mem (p + UInt64.ofNat k) = s.mem (p + UInt64.ofNat k)) :
    GovProposal.read (s1.writeU8 (p + 4) st) p = { GovProposal.read s p with passed := st } := by
  have hNe : ∀ k : Nat, k < GovProposal.size.toNat → k ≠ 4 →
      (s1.writeU8 (p + 4) st).mem (p + UInt64.ofNat k) = s.mem (p + UInt64.ofNat k) := by
    intro k hk hne
    have hKNe : UInt64.ofNat k ≠ 4 := by
      intro heq
      have hNat := congrArg UInt64.toNat heq
      have hk144 : k < 144 := hk
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hNat
      exact hne hNat
    have hDiff : p + UInt64.ofNat k ≠ p + 4 := u64_add_ne_of_ne hKNe
    simp only [SvmState.writeU8, beq_iff_eq, hDiff, ↓reduceIte]
    exact hEq k hk
  have hNeOff : ∀ (off : UInt64) (j : Nat), off.toNat + j < GovProposal.size.toNat →
      off.toNat + j ≠ 4 →
      (s1.writeU8 (p + 4) st).mem (p + off + UInt64.ofNat j) = s.mem (p + off + UInt64.ofNat j) := by
    intro off j hlt hne
    have hSum : off + UInt64.ofNat j = UInt64.ofNat (off.toNat + j) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      have : off.toNat + j < 144 := hlt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.add_assoc, hSum]
    exact hNe (off.toNat + j) hlt hne
  have hMag : (s1.writeU8 (p + 4) st).readU32 p = s.readU32 p := by
    have h0 := mem_eq_u32 (s1 := s1.writeU8 (p + 4) st) (s2 := s) (p := p) (off := 0)
      (by simpa using hNe 0 (by decide) (by omega))
      (by simpa using hNe 1 (by decide) (by omega))
      (by simpa using hNe 2 (by decide) (by omega))
      (by simpa using hNe 3 (by decide) (by omega))
    simpa [UInt64.add_zero] using h0
  have hPas : (s1.writeU8 (p + 4) st).readU8 (p + GovProposal.passedOff) = st := by
    simp [SvmState.readU8, SvmState.writeU8, GovProposal.passedOff]
  have hAct : (s1.writeU8 (p + 4) st).readU8 (p + GovProposal.actionKindOff) =
      s.readU8 (p + GovProposal.actionKindOff) := hNe 5 (by decide) (by omega)
  have hTgk : (s1.writeU8 (p + 4) st).readU8 (p + GovProposal.targetKindOff) =
      s.readU8 (p + GovProposal.targetKindOff) := hNe 6 (by decide) (by omega)
  have hRlm : readPubkey (s1.writeU8 (p + 4) st) (p + GovProposal.realmOff) =
      readPubkey s (p + GovProposal.realmOff) :=
    mem_eq_pubkey fun j hj => hNeOff GovProposal.realmOff j (by
      change 8 + j < 144
      omega) (by
      change 8 + j ≠ 4
      omega)
  have hPid : (s1.writeU8 (p + 4) st).readU64 (p + GovProposal.proposalIdOff) =
      s.readU64 (p + GovProposal.proposalIdOff) :=
    mem_eq_u64 fun j hj => hNeOff GovProposal.proposalIdOff j (by
      change 40 + j < 144
      omega) (by
      change 40 + j ≠ 4
      omega)
  have hTgt : readPubkey (s1.writeU8 (p + 4) st) (p + GovProposal.targetKeyOff) =
      readPubkey s (p + GovProposal.targetKeyOff) :=
    mem_eq_pubkey fun j hj => hNeOff GovProposal.targetKeyOff j (by
      change 48 + j < 144
      omega) (by
      change 48 + j ≠ 4
      omega)
  have hRcp : readPubkey (s1.writeU8 (p + 4) st) (p + GovProposal.receiptProgramOff) =
      readPubkey s (p + GovProposal.receiptProgramOff) :=
    mem_eq_pubkey fun j hj => hNeOff GovProposal.receiptProgramOff j (by
      change 80 + j < 144
      omega) (by
      change 80 + j ≠ 4
      omega)
  have hVal : (s1.writeU8 (p + 4) st).readU64 (p + GovProposal.newValueOff) =
      s.readU64 (p + GovProposal.newValueOff) :=
    mem_eq_u64 fun j hj => hNeOff GovProposal.newValueOff j (by
      change 112 + j < 144
      omega) (by
      change 112 + j ≠ 4
      omega)
  have hEnd : (s1.writeU8 (p + 4) st).readU64 (p + GovProposal.votingEndSlotOff) =
      s.readU64 (p + GovProposal.votingEndSlotOff) :=
    mem_eq_u64 fun j hj => hNeOff GovProposal.votingEndSlotOff j (by
      change 120 + j < 144
      omega) (by
      change 120 + j ≠ 4
      omega)
  have hSnp : (s1.writeU8 (p + 4) st).readU64 (p + GovProposal.snapshotSupplyOff) =
      s.readU64 (p + GovProposal.snapshotSupplyOff) :=
    mem_eq_u64 fun j hj => hNeOff GovProposal.snapshotSupplyOff j (by
      change 128 + j < 144
      omega) (by
      change 128 + j ≠ 4
      omega)
  have hYes : (s1.writeU8 (p + 4) st).readU64 (p + GovProposal.yesVotesOff) =
      s.readU64 (p + GovProposal.yesVotesOff) :=
    mem_eq_u64 fun j hj => hNeOff GovProposal.yesVotesOff j (by
      change 136 + j < 144
      omega) (by
      change 136 + j ≠ 4
      omega)
  simp only [GovProposal.read, GovProposal.magicOff, UInt64.add_zero,
    hMag, hPas, hAct, hTgk, hRlm, hPid, hTgt, hRcp, hVal, hEnd, hSnp, hYes]

private theorem spanValid_frame_mem {s s1 : SvmState} {p : Ptr}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymExec.SymFrame (fun _ => False) s s1)
    (hV : SpanValid p GovProposal.size) :
    ∀ k : Nat, k < GovProposal.size.toNat →
      s1.mem (p + UInt64.ofNat k) = s.mem (p + UInt64.ofNat k) := by
  intro k hk
  apply hF.mem
  rintro (hLt | hFalse)
  · have hAbove := hV.1
    have hNoWrap := hV.2
    have hk144 : k < 144 := hk
    have hNoW : p.toNat + 144 < 2 ^ 64 := hNoWrap
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hLt
    omega
  · exact hFalse

private theorem disjoint_ne_off4 {p q : Ptr} {k : Nat}
    (hVp : SpanValid p GovProposal.size) (hVq : SpanValid q GovProposal.size)
    (hApart : spansDisjoint p GovProposal.size q GovProposal.size)
    (hk : k < GovProposal.size.toNat) : p + UInt64.ofNat k ≠ q + 4 := by
  intro heq
  have hNat := congrArg UInt64.toNat heq
  have hNp : p.toNat + 144 < 2 ^ 64 := hVp.2
  have hNq : q.toNat + 144 < 2 ^ 64 := hVq.2
  have hk144 : k < 144 := hk
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', h4,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
  rcases hApart with hL | hR
  · change p.toNat + 144 ≤ q.toNat at hL
    omega
  · change q.toNat + 144 ≤ p.toNat at hR
    omega

theorem gov_finalize_requires_strict_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleFinalizeProposal input s = .ok () s') :
    CpiHandlerFree (handleFinalizeProposal input) ∧ ∃ n prop ix progId realm mint,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleFinalizeProposal LeanSVM.Verify.DslEvent.verifiedBody checkedAdd64Err at h
  svm_symexec h
  have hparse := skip3_eq hreq hcursor hcursor_1 hcursor_2 hskipAccounts
  have hadd := u64_add_no_overflow_of_ge hreq_17
  have majority := (strictMajority_iff ..).mp hreq_21
  refine ⟨_, _, _, _, _, _, hparse, hcursor, hcursor_1, hreq_15, hreq_16, hadd,
    MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_18, hreq_19, hreq_20, majority,
    Nat.div_lt_of_lt_mul majority, fun valid => ⟨?_, by close_writes_only hframe⟩⟩
  have hEq := spanValid_frame_mem hHi hF₁ valid
  have hReadEq : s₁.readU64 (dataPtr (firstAccount input)) = s.readU64 (dataPtr (firstAccount input)) := by
    have h0 := mem_eq_u64 (s1 := s₁) (s2 := s) (p := dataPtr (firstAccount input)) (off := 0) fun j hj => by
      rw [UInt64.add_zero]
      exact hEq j (by
        change j < 144
        omega)
    simpa [UInt64.add_zero] using h0
  have hWrEq : s' = s₁.writeU8 (dataPtr (firstAccount input) + 4) 1 := by
    rw [hs₂, UInt64.add_zero]
    dsimp only
    rw [← hReadEq]
    exact writeU64_patchPassedWord0_eq_writeU8 s₁ (dataPtr (firstAccount input)) 1
  rw [hWrEq]
  exact govProposal_read_writeU8_passed hEq
/-- What a successful `VetoProposal` checked in `s` and wrote in `s'`. -/
abbrev Vetoed (s s' : SvmState) (vetoProp origProp realm mint : AccountView) : Prop :=
  let vp := GovProposal.read s (dataPtr vetoProp)
  let op := GovProposal.read s (dataPtr origProp)
  let r := GovRealm.read s (dataPtr realm)
  let supply := max vp.snapshotSupply.toNat (s.readU64 (dataPtr mint + 36)).toNat
  readPubkey s (keyPtr vetoProp) ≠ readPubkey s (keyPtr origProp) ∧
  vp.realm = readPubkey s (keyPtr realm) ∧ op.realm = readPubkey s (keyPtr realm) ∧
  r.mint = readPubkey s (keyPtr mint) ∧ vp.actionKind = 3 ∧ op.actionKind ≠ 3 ∧
  vp.targetKey = readPubkey s (keyPtr origProp) ∧ vp.passed = 0 ∧ op.passed = 1 ∧
  vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < vp.votingEndSlot.toNat + r.votingPeriodSlots.toNat ∧
  0 < supply ∧ supply / 2 < vp.yesVotes.toNat ∧
  min op.yesVotes.toNat (supply - 1) < vp.yesVotes.toNat ∧
  (SpanValid (dataPtr vetoProp) GovProposal.size →
    SpanValid (dataPtr origProp) GovProposal.size →
    spansDisjoint (dataPtr vetoProp) GovProposal.size (dataPtr origProp) GovProposal.size →
    GovProposal.read s' (dataPtr vetoProp) = { vp with passed := 1 } ∧
    GovProposal.read s' (dataPtr origProp) = { op with passed := 2 } ∧
    WritesOnly s s' [(dataPtr vetoProp, GovProposal.size), (dataPtr origProp, GovProposal.size)])
theorem gov_veto_requires_strict_veto_majority_and_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoProposal input s = .ok () s') :
    CpiHandlerFree (handleVetoProposal input) ∧ ∃ n vetoProp ix progId origProp realm mint,
      parseIxOnly input s = .ok (n, vetoProp, ix, progId) s ∧
      nextCursor vetoProp s = .ok origProp s ∧ nextCursor origProp s = .ok realm s ∧
      nextCursor realm s = .ok mint s ∧ Vetoed s s' vetoProp origProp realm mint := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleVetoProposal LeanSVM.Verify.DslEvent.verifiedBody checkedAdd64Err at h
  svm_symexec h
  simp only [Fin.val_zero, Nat.zero_add] at h
  svm_symexec h
  have hparse := skip4_eq hreq hcursor hcursor_1 hcursor_2 hcursor_3 hskipAccounts
  have hadd := u64_add_no_overflow_of_ge hreq_31
  have hmaj := (strictVetoMajority_iff ..).mp hreq_33
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_14, hreq_23, hreq_24,
    hreq_25, hreq_27, hreq_28, hreq_26, hreq_29, hreq_30, hadd,
    MathAuto.toNat_add_eq hadd ▸ UInt64.lt_iff_toNat_lt.mp hreq_32, hmaj.1, hmaj.2.1, hmaj.2.2,
    fun validVp validOp apart => ?_⟩
  have hEqVp := spanValid_frame_mem hHi hF₁ validVp
  have hEqOp1 := spanValid_frame_mem hHi hF₁ validOp
  have hReadVp : s₁.readU64 (dataPtr (firstAccount input)) = s.readU64 (dataPtr (firstAccount input)) := by
    have h0 := mem_eq_u64 (s1 := s₁) (s2 := s) (p := dataPtr (firstAccount input)) (off := 0) fun j hj => by
      rw [UInt64.add_zero]
      exact hEqVp j (by
        change j < 144
        omega)
    simpa [UInt64.add_zero] using h0
  have hS2Eq : s₂ = s₁.writeU8 (dataPtr (firstAccount input) + 4) 1 := by
    rw [hs₂, UInt64.add_zero]
    rw [← hReadVp]
    exact writeU64_patchPassedWord0_eq_writeU8 s₁ (dataPtr (firstAccount input)) 1
  have hEqOp : ∀ k : Nat, k < GovProposal.size.toNat →
      s₂.mem (dataPtr next + UInt64.ofNat k) = s.mem (dataPtr next + UInt64.ofNat k) := by
    intro k hk
    rw [hS2Eq]
    have hNe := disjoint_ne_off4 validOp validVp apart.symm hk
    simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]
    exact hEqOp1 k hk
  have hReadOp : s₂.readU64 (dataPtr next) = s.readU64 (dataPtr next) := by
    have h0 := mem_eq_u64 (s1 := s₂) (s2 := s) (p := dataPtr next) (off := 0) fun j hj => by
      rw [UInt64.add_zero]
      exact hEqOp j (by
        change j < 144
        omega)
    simpa [UInt64.add_zero] using h0
  have hWrEq : s' = s₂.writeU8 (dataPtr next + 4) 2 := by
    rw [hs₃, UInt64.add_zero]
    rw [← hReadOp]
    exact writeU64_patchPassedWord0_eq_writeU8 s₂ (dataPtr next) 2
  refine ⟨?_, ?_, by close_writes_only hframe⟩
  · have hSwap : GovProposal.read s' (dataPtr (firstAccount input)) =
        GovProposal.read s₂ (dataPtr (firstAccount input)) := by
      rw [hWrEq]
      exact govProposal_read_congr fun k hk => by
        have hNe := disjoint_ne_off4 validVp validOp apart hk
        simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]
    rw [hSwap, hS2Eq]
    exact govProposal_read_writeU8_passed hEqVp
  · rw [hWrEq]
    exact govProposal_read_writeU8_passed hEqOp
/-- What a successful `CastVote` checked in `s` and wrote in `s'`. The vote record sits at the canonical address
    of `[TAG_GOV_VOTE, prop.key, voter.key]`, so a voter has exactly one record per proposal. The signer is the
    escrow owner, the escrow keeps its `amount` and `owner`, and its lock moves to exactly
    `max(unlockSlot, votingEndSlot)`. -/
abbrev VoteCast (s s' : SvmState) (prop escrow voteRec voter : AccountView) (progId : Ptr) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let e := VoteEscrow.read s (dataPtr escrow)
  let v := VoteRecord.read s (dataPtr voteRec)
  let vMagic := s.readU32 (dataPtr voteRec + VoteRecord.magicOff)
  let sameProp := vMagic == GOV_VOTE_MAGIC && decide (v.realm = p.realm) && v.proposalId == p.proposalId
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr voter) ∧ e.realm = p.realm ∧
  s.slot.toNat < p.votingEndSlot.toNat ∧ 0 < e.amount.toNat ∧
  (vMagic = 0 ∨ vMagic = GOV_VOTE_MAGIC) ∧ (sameProp = false ∨ v.voted = 0) ∧
  AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
  (SpanValid (dataPtr prop) GovProposal.size → SpanValid (dataPtr escrow) VoteEscrow.size →
    SpanValid (dataPtr voteRec) VoteRecord.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr escrow) VoteEscrow.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr prop) GovProposal.size →
    spansDisjoint (dataPtr escrow) VoteEscrow.size (dataPtr prop) GovProposal.size →
    (VoteRecord.read s' (dataPtr voteRec)).voted = 1 ∧
    (VoteEscrow.read s' (dataPtr escrow)).unlockSlot.toNat = max e.unlockSlot.toNat p.votingEndSlot.toNat ∧
    (VoteEscrow.read s' (dataPtr escrow)).amount = e.amount ∧
    (VoteEscrow.read s' (dataPtr escrow)).owner = e.owner ∧
    (GovProposal.read s' (dataPtr prop)).yesVotes.toNat = p.yesVotes.toNat + e.amount.toNat ∧
    WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (dataPtr prop, GovProposal.size)])
theorem gov_castVote_no_double_vote_and_locks_past_end (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    CpiHandlerFree (handleCastVote input) ∧ ∃ n prop ix progId escrow voteRec voter,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok escrow s ∧
      nextCursor escrow s = .ok voteRec s ∧ nextCursor voteRec s = .ok voter s ∧
      VoteCast s s' prop escrow voteRec voter progId := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCastVote checkRec checkSized checkPdaKey at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_7, hkey,
    hreq_13, hF₁.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, UInt64.lt_iff_toNat_lt.mp hreq_18, hreq_15,
    by simpa [VoteRecord.read, GovProposal.read] using hreq_16,
    atCanonicalPda hF₁ hHi hderivePda hreq_14, fun validProp validEscrow validRec _ _ _ => ?_⟩
  exact ⟨by svm_struct_update, (congrArg UInt64.toNat (by svm_struct_update)).trans (maxU64_toNat ..),
    by svm_struct_update, by svm_struct_update,
    (congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_add_eq hadd), by close_writes_only hframe⟩
/-- What a successful `UnlockVoteCoins` checked in `s` before its only CPI. The last conjunct states the time
    separation from `CastVote`: once an escrow may exit, every proposal it voted on (`votingEnd ≤ unlockSlot`)
    is closed for voting (`CastVote` needs `nowSlot < votingEnd`). -/
abbrev Unlocked (s : SvmState) (realm escrow owner : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr owner) ∧
  e.realm = readPubkey s (keyPtr realm) ∧ e.unlockSlot.toNat ≤ s.slot.toNat ∧ 0 < amount.toNat ∧
  amount.toNat ≤ e.amount.toNat ∧ ∀ votingEnd : UInt64, votingEnd.toNat ≤ e.unlockSlot.toNat →
    ¬ s.slot.toNat < votingEnd.toNat
/-- Exit path of `UnlockVoteCoins`: the source is the vault pinned in the realm, the destination is a different,
    initialized token account of the realm mint chosen by the signing owner (its delegate and close authority
    are not inspected), and in `mid` (the state handed to the transfer) the escrow is debited by exactly
    `amount`, with `owner` and `unlockSlot` unchanged. The owner's signature and the time lock are the only
    conditions: no fee, no haircut, no pause flag and no quorum. -/
abbrev Exited (s mid : SvmState) (realm escrow ownerTok vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let r := GovRealm.read s (dataPtr realm)
  r.escrowVault = readPubkey s (keyPtr vault) ∧ readPubkey s (keyPtr vault) ≠ readPubkey s (keyPtr ownerTok) ∧
  readPubkey s (dataPtr ownerTok) = r.mint ∧ s.readU8 (dataPtr ownerTok + 108) = 1 ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    (VoteEscrow.read mid (dataPtr escrow)).amount.toNat + amount.toNat = e.amount.toNat ∧
    (VoteEscrow.read mid (dataPtr escrow)).owner = e.owner ∧
    (VoteEscrow.read mid (dataPtr escrow)).unlockSlot = e.unlockSlot ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
theorem gov_unlock_owner_only_and_disjoint_from_voting (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleUnlockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
      nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ unlockPrefix input s = .ok args mid ∧
      args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
      Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold unlockPrefix checkRec checkUserSplAccount at pre
  svm_symexec pre
  subst hret
  have unlocked := UInt64.le_iff_toNat_le.mp hreq_15
  exact ⟨_, _, _, _, escrow, owner, ownerTok, mint, vault, _, mid, hparse, hcursor, hcursor_1,
    hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, rfl, ⟨hreq_7, hkey_1, hkey, unlocked,
      UInt64.lt_iff_toNat_lt.mp hreq_14, hsub, fun _ closed => Nat.not_lt.mpr (Nat.le_trans closed unlocked)⟩,
    hkey_3, hreq_9, hreq_12.trans hkey_2.symm, hreq_13, fun valid => ⟨((Nat.sub_eq_iff_eq_add hsub).mp
      ((congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_sub_eq hsub)).symm).symm,
      by svm_struct_update, by svm_struct_update, by close_writes_only hframe⟩⟩
/-- What a successful `InitGovRealm` checked in `s` and pinned in `s'`: the mint has no freeze authority, the
    escrow vault is a token account of that mint with no delegate and no close authority, and its key is stored
    in the realm. -/
abbrev RealmPinned (s s' : SvmState) (realm mint vault : AccountView) : Prop :=
  s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (dataPtr vault) 165 → AboveStack (keyPtr mint) 32 →
    readPubkey s (dataPtr vault) = readPubkey s (keyPtr mint) ∧ s.readU32 (dataPtr vault + 72) = 0 ∧
    s.readU32 (dataPtr vault + 129) = 0) ∧
  (SpanValid (dataPtr realm) GovRealm.size → WritesOnly s s' [(dataPtr realm, GovRealm.size)] ∧
    (spansDisjoint (dataPtr realm) GovRealm.size (keyPtr vault) 32 → AboveStack (keyPtr vault) 32 →
      (GovRealm.read s' (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault)))
theorem gov_init_pins_unfreezable_single_vault (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitGovRealm input s = .ok () s') :
    ∃ n realm ix progId mint vault, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault := by
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount at h
  svm_symexec h
  refine ⟨_, _, _, _, mint, vault, hparse, hcursor, hcursor_1, hreq_9, fun aboveVault aboveMint => ?_,
    fun valid => ⟨by close_writes_only hframe, fun apart aboveKey => ?_⟩⟩
  · rw [← input_pubkey_kept hF₁ hHi ⟨aboveVault.1, by omega⟩,
      ← input_pubkey_kept hF₁ hHi aboveMint, ← input_u32_kept hF₁ hHi aboveVault (off := 72) (by decide),
      ← input_u32_kept hF₁ hHi aboveVault (off := 129) (by decide)]
    exact ⟨hreq_13, hreq_16, hreq_17⟩
  · exact copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x w => by
      rcases w with (((((w | w) | w) | w) | w) | w) | w
      all_goals exact inSpan_of_field valid (by decide) w) hcopy_1
open LeanSVM.Verify.StructFrameAuto
/-- A successful `CreateProposal` requires the fresh proposal account to sign. -/
theorem createProposal_requires_prop_signer (input : Ptr) (s s' : SvmState)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      s.readU8 (prop + ABI.accIsSignerOffset) ≠ 0 := by
  unfold handleCreateProposal checkRec checkSized at h
  simp only [bind_assoc] at h
  svm_symexec h 20
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, hreq_7⟩
/-- A successful `CreateProposal` writes only the realm and the fresh proposal. -/
theorem gov_createProposal_writes_only_realm_and_proposal (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    CpiHandlerFree (handleCreateProposal input) ∧ ∃ n realm ix progId prop,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok prop s ∧
      (SpanValid (dataPtr realm) GovRealm.size → SpanValid (dataPtr prop) GovProposal.size →
        WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)]) := by
  refine ⟨by cpi_free, ?_⟩
  unfold handleCreateProposal checkRec checkSized at h
  svm_symexec h
  exact ⟨_, _, _, _, prop, hparse, hcursor, fun validRealm validProp => by close_writes_only hframe⟩
/-- What a successful `LockVoteCoins` checked in `s` and credited in `mid` (the state handed to the transfer):
    the voter signed, the destination is the vault pinned in the realm, an existing escrow belongs to the voter,
    and the escrow grows by exactly `amount` while an existing lock slot and owner are unchanged. A fresh escrow
    (`magic = 0`) is stamped with the escrow magic, an open lock slot and the realm key, whatever its other bytes
    held. On both paths the owner recorded in `mid` is the signing voter's key. -/
abbrev Locked (s mid : SvmState) (realm escrow voter vault : AccountView) (amount : UInt64) : Prop :=
  let e := VoteEscrow.read s (dataPtr escrow)
  let e' := VoteEscrow.read mid (dataPtr escrow)
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
  (e.magic = 0 → s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) ∧
  (GovRealm.read s (dataPtr realm)).escrowVault = readPubkey s (keyPtr vault) ∧ 0 < amount.toNat ∧
  (e.magic ≠ 0 → e.owner = readPubkey s (keyPtr voter)) ∧
  (SpanValid (dataPtr escrow) VoteEscrow.size →
    e'.amount.toNat = (if e.magic = 0 then 0 else e.amount.toNat) + amount.toNat ∧
    (e.magic ≠ 0 → e'.owner = e.owner ∧ e'.unlockSlot = e.unlockSlot) ∧
    (e.magic = 0 → e'.magic = GOV_ESCROW_MAGIC ∧ e'.unlockSlot = 0) ∧
    (spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr voter) 32 → AboveStack (keyPtr voter) 32 →
      VoteEscrow.get_owner (dataPtr escrow) mid = .ok (readPubkey s (keyPtr voter)) mid ∧
      e'.owner = readPubkey s (keyPtr voter)) ∧
    (e.magic = 0 → spansDisjoint (dataPtr escrow) VoteEscrow.size (keyPtr realm) 32 →
      AboveStack (keyPtr realm) 32 → e'.realm = readPubkey s (keyPtr realm)) ∧
    WritesOnly s mid [(dataPtr escrow, VoteEscrow.size)])
local macro "spans" : tactic => `(tactic| grind [SymExec.WSpan, inSpan, SpanValid])
theorem gov_lock_credits_exact_amount (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧ lockPrefix input s = .ok args mid ∧
      args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
      Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount at pre
  svm_symexec +split pre
  all_goals
    subst hret
    refine ⟨_, _, _, _, escrow, voter, voterTok, mint, vault, _, mid, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, run, rfl, rfl, hreq_7, by grind [VoteEscrow.read], hkey_1,
      UInt64.lt_iff_toNat_lt.mp hreq_12, by grind [VoteEscrow.read], fun valid => ?_⟩
  · rw [ite_eq_left (beq_iff_eq.mpr hc)] at hs₆
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount = 0 + s.readU64 (ix.ptr + 1) := by
      svm_struct_update
    have tail : ∀ y, ¬ (SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) → mid.mem y = s₄.mem y := fun y out => by
      simp [hs₆, hs₅, SymExec.mem_writeU64_of_not_wspan, not_or.mp out]
    refine ⟨by grind [VoteEscrow.read], fun live => (live hc).elim, fun _ => ⟨by svm_struct_update,
      by svm_struct_update⟩, fun apart above => ?_, fun _ apart above => ?_, by close_writes_only hframe⟩
    · have owner := copied_key_then_kept valid (by decide) apart above hHi hframe (fun x w => by spans) hcopy_1
        tail fun y w => by spans
      exact ⟨(get_owner_reads ..).trans (congrArg (SvmStep.ok · mid) owner), owner⟩
    have sp : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe (hs₂ ▸ Nat.le_trans hF₁.spLe hHi)
    exact copied_key_then_kept (W₂ := fun y => y.toNat < STACK_MEM_HI.toNat ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.ownerOff) 32 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (dataPtr escrow + VoteEscrow.amountOff) 8 y) valid (by decide) apart above hHi hframe
      (fun x w => by spans) hcopy (fun y out => (tail y (by grind)).trans (hF₄.mem y (by grind))) fun y w => by spans
  · rw [ite_eq_right (mt beq_iff_eq.mp hc)] at hs₂
    have total : (VoteEscrow.read mid (dataPtr escrow)).amount =
        (VoteEscrow.read s (dataPtr escrow)).amount + s.readU64 (ix.ptr + 1) := by svm_struct_update
    have owned : (VoteEscrow.read mid (dataPtr escrow)).owner = (VoteEscrow.read s (dataPtr escrow)).owner := by
      svm_struct_update
    exact ⟨by grind [VoteEscrow.read], fun _ => ⟨owned, by svm_struct_update⟩, fun fresh => (hc fresh).elim,
      by grind [get_owner_reads, VoteEscrow.read], fun fresh => (hc fresh).elim, by close_writes_only hframe⟩
theorem gov_lock_fresh_escrow_requires_escrow_signer (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleLockVoteCoins input s = .ok () s') :
    ∃ n realm ix progId escrow voter voterTok mint vault args mid,
      parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      nextCursor realm s = .ok escrow s ∧
      nextCursor escrow s = .ok voter s ∧
      nextCursor voter s = .ok voterTok s ∧
      nextCursor voterTok s = .ok mint s ∧
      nextCursor mint s = .ok vault s ∧
      lockPrefix input s = .ok args mid ∧
      ((VoteEscrow.read s (dataPtr escrow)).magic = 0 →
        s.readU8 (escrow + ABI.accIsSignerOffset) ≠ 0) := by
  obtain ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, locked⟩ :=
    gov_lock_credits_exact_amount input s s' hLo hHi h
  exact ⟨n, realm, ix, progId, escrow, voter, voterTok, mint, vault, args, mid, by grind⟩
theorem gov_closeVoteEscrow_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteEscrow input s = .ok () s') :
    ∃ n escrow ix progId owner dest target pre,
      parseIxOnly input s = .ok (n, escrow, ix, progId) s ∧
      nextCursor escrow s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).owner = readPubkey s (keyPtr owner) ∧
      (VoteEscrow.read s (dataPtr escrow)).amount = 0 ∧
      (VoteEscrow.read s (dataPtr escrow)).unlockSlot.toNat ≤ s.slot.toNat ∧
      DrainTargetChoice pre owner dest target 1 ∧
      (SpanValid (dataPtr escrow) VoteEscrow.size →
        (VoteEscrow.read pre (dataPtr escrow)).amount = 0 ∧
        (VoteEscrow.read pre (dataPtr escrow)).unlockSlot = 0) ∧
      drainClosedAccount escrow target pre = .ok () s' := by
  unfold handleCloseVoteEscrow checkRec resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨n, escrow, _, progId, owner, dest, _, s₃, hparse, hcursor, hcursor_1, hreq_5, hkey, hreq_6,
      UInt64.le_iff_toNat_le.mp hreq_7, by simp [DrainTargetChoice], fun valid => ⟨by svm_field_eq, by svm_field_eq⟩, h⟩
theorem gov_closeVoteRecord_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteRecord input s = .ok () s') :
    ∃ n voteRec ix progId prop voter dest target entry pre,
      parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      nextCursor voteRec s = .ok prop s ∧
      nextCursor prop s = .ok voter s ∧
      nextCursor voter s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      entry.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteRecord.read entry (dataPtr voteRec)).voter = readPubkey entry (keyPtr voter) ∧
      AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
      DrainTargetChoice pre voter dest target 2 ∧
      (((readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (((VoteRecord.read entry (dataPtr voteRec)).realm = (GovProposal.read entry (dataPtr prop)).realm ∧
            (VoteRecord.read entry (dataPtr voteRec)).proposalId =
              (GovProposal.read entry (dataPtr prop)).proposalId) →
          (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat ≤ entry.slot.toNat)) ∨
        (readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
        (entry.readU64 (prop + ABI.accDataLenOffset) = 0 ∧
          entry.readU64 (prop + ABI.accLamportsOffset) = 0)) ∧
      (VoteRecord.read pre (dataPtr voteRec)).voted = 0 ∧
      drainClosedAccount voteRec target pre = .ok () s' := by
  unfold handleCloseVoteRecord checkRec checkPdaKey resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨_, _, _, _, prop, voter, dest, _, s₁, _, hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_6,
      by simpa [VoteRecord.read] using hreq_7, atCanonicalPda hF₁ hHi hderivePda hreq_4, by simp [DrainTargetChoice],
      by grind [VoteRecord.read, GovProposal.read, UInt64.le_iff_toNat_le], by svm_struct_update, h⟩
theorem gov_closeProposal_drains_after_finalize_window (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseProposal input s = .ok () s') :
    ∃ n prop ix progId realm dest pre,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
      nextCursor prop s = .ok realm s ∧
      nextCursor realm s = .ok dest s ∧
      (GovProposal.read s (dataPtr prop)).realm = readPubkey s (keyPtr realm) ∧
      ((GovProposal.read s (dataPtr prop)).passed = 0 ∨
        (GovProposal.read s (dataPtr prop)).actionKind = 3) ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
          (GovRealm.read s (dataPtr realm)).votingPeriodSlots.toNat ≤ s.slot.toNat ∧
      drainClosedAccount prop dest pre = .ok () s' := by
  unfold handleCloseProposal finalizeEndSlot checkRec at h
  svm_symexec h
  exact ⟨n, prop, _, progId, realm, dest, _, hparse, hcursor, hcursor_1, hkey, hreq_8,
    by grind [GovProposal.read, GovRealm.read], by grind [GovProposal.read, GovRealm.read], h⟩
theorem gov_closeVoteRecord_later_slots_cannot_cast
    (inputClose inputCast : Ptr) (sClose sClose' sCast sCast' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoCast : 145 ≤ sCast.stackSp.toNat) (hHiCast : sCast.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseVoteRecord inputClose sClose = .ok () sClose')
    (cast : handleCastVote inputCast sCast = .ok () sCast') :
    ∃ nClose voteRecClose ixClose progIdClose propClose voterClose destClose entryClose
      nCast propCast ixCast progIdCast escrowCast voteRecCast voterCast,
      parseIxOnly inputClose sClose = .ok (nClose, voteRecClose, ixClose, progIdClose) sClose ∧
      nextCursor voteRecClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok voterClose sClose ∧
      nextCursor voterClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputCast sCast = .ok (nCast, propCast, ixCast, progIdCast) sCast ∧
      nextCursor propCast sCast = .ok escrowCast sCast ∧
      nextCursor escrowCast sCast = .ok voteRecCast sCast ∧
      nextCursor voteRecCast sCast = .ok voterCast sCast ∧
      (((readPubkey entryClose (ownerPtr propClose) = readPubkey entryClose progIdClose ∧
          entryClose.readU64 (propClose + ABI.accDataLenOffset) = GovProposal.size ∧
          entryClose.readU32 (dataPtr propClose + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).realm =
          (GovProposal.read entryClose (dataPtr propClose)).realm ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).proposalId =
          (GovProposal.read entryClose (dataPtr propClose)).proposalId) →
        sClose.slot.toNat ≤ sCast.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sCast (dataPtr propCast)).votingEndSlot →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, hCloseInfo, -, -⟩ :=
    gov_closeVoteRecord_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, _, _, _, _, _, _, _, hpCast, hh1, hh2, hh3, hCastInfo⟩ :=
    gov_castVote_no_double_vote_and_locks_past_end inputCast sCast sCast' hLoCast hHiCast cast
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpCast, hh1, hh2, hh3,
    by grind [hEntryClose.slotEq]⟩
theorem gov_closeProposal_later_slots_cannot_finalize
    (inputClose inputFin : Ptr) (sClose sClose' sFin sFin' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoFin : 41 ≤ sFin.stackSp.toNat) (hHiFin : sFin.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseProposal inputClose sClose = .ok () sClose')
    (fin : handleFinalizeProposal inputFin sFin = .ok () sFin') :
    ∃ nClose propClose ixClose progIdClose realmClose destClose
      nFin propFin ixFin progIdFin realmFin mintFin,
      parseIxOnly inputClose sClose = .ok (nClose, propClose, ixClose, progIdClose) sClose ∧
      nextCursor propClose sClose = .ok realmClose sClose ∧
      nextCursor realmClose sClose = .ok destClose sClose ∧
      parseIxOnly inputFin sFin = .ok (nFin, propFin, ixFin, progIdFin) sFin ∧
      nextCursor propFin sFin = .ok realmFin sFin ∧
      nextCursor realmFin sFin = .ok mintFin sFin ∧
      (sClose.slot.toNat ≤ sFin.slot.toNat →
        (GovProposal.read sClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sFin (dataPtr propFin)).votingEndSlot →
        (GovRealm.read sClose (dataPtr realmClose)).votingPeriodSlots =
          (GovRealm.read sFin (dataPtr realmFin)).votingPeriodSlots →
        False) := by
  have closed := gov_closeProposal_drains_after_finalize_window inputClose sClose sClose' hLoClose hHiClose close
  have final := gov_finalize_requires_strict_majority_and_window inputFin sFin sFin' hLoFin hHiFin fin
  grind
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm` needs a mint without freeze authority and a vault without delegate or close authority, and
       pins the vault key in the realm.
    2. `CreateProposal` is CPI-free and writes only the realm and the new proposal.
    3. `CastVote` is CPI-free, is signed by the escrow owner, keeps the escrow `amount` and `owner`, and moves
       its lock to exactly `max(unlockSlot, votingEndSlot)`.
    4. `FinalizeProposal` is CPI-free and writes only the proposal.
    5. `LockVoteCoins` is voter-signed, pays into the pinned vault, and credits the escrow by the exact amount,
       leaving an existing `owner` and `unlockSlot` unchanged. On a fresh and on an existing escrow alike,
       `VoteEscrow.get_owner` then returns the signing voter's key.
    6. `UnlockVoteCoins` needs only the escrow owner's signature and `nowSlot ≥ unlockSlot`, pays out of the pinned
       vault into a different initialized token account of the realm mint that the owner names (delegated and
       closeable accounts included), and debits the escrow by the exact amount.
    By `WritesOnly.escrow_kept`, every escrow record outside the listed writes keeps all its fields, so no
    instruction reduces another voter's `amount`, changes an `owner`, or moves another escrow's `unlockSlot`:
    the only write to `unlockSlot` of an existing escrow is the owner-signed `CastVote`. -/
theorem gov_participation_risk_free :
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitGovRealm input s = .ok () s' → ∃ n realm ix progId mint vault,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok mint s ∧
        nextCursor mint s = .ok vault s ∧ RealmPinned s s' realm mint vault) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCreateProposal input s = .ok () s' → CpiHandlerFree (handleCreateProposal input) ∧
        ∃ n realm ix progId prop, parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
        nextCursor realm s = .ok prop s ∧ (SpanValid (dataPtr realm) GovRealm.size →
          SpanValid (dataPtr prop) GovProposal.size →
          WritesOnly s s' [(dataPtr realm, GovRealm.size), (dataPtr prop, GovProposal.size)])) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCastVote input s = .ok () s' → CpiHandlerFree (handleCastVote input) ∧
        ∃ n prop ix progId escrow voteRec voter, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok escrow s ∧ nextCursor escrow s = .ok voteRec s ∧
        nextCursor voteRec s = .ok voter s ∧ VoteCast s s' prop escrow voteRec voter progId) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleFinalizeProposal input s = .ok () s' → CpiHandlerFree (handleFinalizeProposal input) ∧
        ∃ n prop ix progId realm mint, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok realm s ∧ nextCursor realm s = .ok mint s ∧ Finalized s s' prop realm mint) ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleLockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow voter voterTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok voter s ∧ nextCursor voter s = .ok voterTok s ∧
        nextCursor voterTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        lockPrefix input s = .ok args mid ∧ args.2.2.2.1 = vault ∧ args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧
        Locked s mid realm escrow voter vault (s.readU64 (ix.ptr + 1))) ∧
    (∀ input s s', 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleUnlockVoteCoins input s = .ok () s' → ∃ n realm ix progId escrow owner ownerTok mint vault args mid,
        parseIxOnly input s = .ok (n, realm, ix, progId) s ∧ nextCursor realm s = .ok escrow s ∧
        nextCursor escrow s = .ok owner s ∧ nextCursor owner s = .ok ownerTok s ∧
        nextCursor ownerTok s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
        unlockPrefix input s = .ok args mid ∧ args.2.1 = vault ∧ args.2.2.2.1 = ownerTok ∧
        args.2.2.2.2.2.1 = s.readU64 (ix.ptr + 1) ∧ Unlocked s realm escrow owner (s.readU64 (ix.ptr + 1)) ∧
        Exited s mid realm escrow ownerTok vault (s.readU64 (ix.ptr + 1))) :=
  ⟨gov_init_pins_unfreezable_single_vault, gov_createProposal_writes_only_realm_and_proposal,
    gov_castVote_no_double_vote_and_locks_past_end, gov_finalize_requires_strict_majority_and_window,
    gov_lock_credits_exact_amount, gov_unlock_owner_only_and_disjoint_from_voting⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation, voting and
    finalization are CPI-free, and the only CPI of `LockVoteCoins`/`UnlockVoteCoins` is the SDK's SPL
    `TransferChecked` (never `MintTo`), reached after a CPI-free prefix. `AllocVoteRecord` invokes only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) ∧
    CpiHandlerFree (lockPrefix input) ∧ CpiHandlerFree (unlockPrefix input) ∧
    handleLockVoteCoins input = (lockPrefix input >>= fun a =>
      tokenTransferChecked a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    handleUnlockVoteCoins input = (unlockPrefix input >>= fun a =>
      tokenTransferCheckedSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
        TAG_GOV_ESCROW a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl, rfl⟩
/-- The escrow vault check is the destination check plus exactly three requirements: the token owner is the
    escrow authority, there is no delegate and there is no close authority. `UnlockVoteCoins` runs only the
    first line on the voter's destination, so a delegated or closeable token account is a valid exit. -/
theorem gov_unlock_destination_only_adds_vault_checks (tok tokProg : AccountView) (mintKey ownerKey : Ptr) :
    checkSplAccount tok tokProg mintKey ownerKey = (do
      checkUserSplAccount tok tokProg mintKey
      SolanaM.require (← pubkeyEq (dataPtr tok + 32) ownerKey) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 72) == 0) GErr.vaultMismatch
      SolanaM.require ((← loadU32 (dataPtr tok) 129) == 0) GErr.vaultMismatch) :=
  rfl
/-- `AllocVoteRecord` (op 6) checks the canonical vote record address and invokes only the System program.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `voteRec` at the canonical
    address of `["govr", proposalKey, voterKey]` and writes no account data (`Allocated`). The rest of the
    instruction is `allocTail`: SDK `Transfer`, `Allocate` and `Assign` calls, and every invocation in the CPI
    trace names `sysProg.key`. No token-program call exists on this path, so it cannot mint or move coins, and by
    `WritesOnly.escrow_kept` no `GovRealm` or `VoteEscrow` byte is written by the program. -/
theorem gov_allocVoteRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocVoteRecord input s = .ok () s') :
    CpiHandlerFree (allocVotePrefix input) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ∃ n payer ix progId voteRec sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok voteRec s ∧ nextCursor voteRec s = .ok sysProg s ∧
      allocVotePrefix input s = .ok args mid ∧ args.2.1 = voteRec ∧ args.2.2.1 = sysProg ∧
      Allocated s mid s' voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32 := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocVotePrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, ⟨⟩⟩ := (bind_ok_iff ..).mp pre
  exact ⟨_, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, allocated hLo hHi alloc tail⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow
    (`gov_participation_risk_free`, including the fresh-escrow owner readback of `Locked`), the single unfreezable
    vault covers every escrow at once (`gov_escrow_solvency_trace`), the exit destination needs no delegate or
    close-authority condition (`gov_unlock_destination_only_adds_vault_checks`), the program holds no mint
    authority or treasury (`gov_no_mint_authority_or_treasury`), and record allocation calls only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_unlock_destination_only_adds_vault_checks ∧ gov_no_mint_authority_or_treasury ∧
  gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: no vote counts twice. A vote needs the unused record at the one canonical address of
    `(proposal, voter)` and marks it, one key tuple has one canonical address, and allocating that record only
    calls the System program, which cannot reset a program-owned record. -/
story_theorem story_gov_no_vote_counts_twice := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins past the window end, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := gov_finalize_requires_strict_majority_and_window ∧
  strictMajority_iff ∧ gov_castVote_no_double_vote_and_locks_past_end ∧
  gov_unlock_owner_only_and_disjoint_from_voting
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
