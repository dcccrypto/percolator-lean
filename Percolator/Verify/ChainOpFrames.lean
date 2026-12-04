/-
  Percolator.Verify.ChainOpFrames
  **Per-Opcode `defaultCpiHandler` Swap & General-Frame Theorems (Ops 0, 2, 6, 7, 8, 9, 12, 20, 21, 23)**:

  Builds on `ChainOpSwap` (`CpiFreeSpec`) and `ChainSplLaws` (`safeSplCpiHandler`) to discharge
  EVERY CPI-invoking opcode of `Percolator.Program.dispatch` directly under `defaultCpiHandler`:
    - `TxSlotsWellFormed` + `serializeTx_txSlotsWellFormed`: uniform slot bounds & disjointness
      for any `serializeTx c metas signers ix progId` satisfying `AgaveTxBounds`.
    - `op0_defaultCpi_frame` (`InitDex`): exact frame outside `dex.data ∪ admin.lamports ∪ vaultPda[0..253)`.
    - `op2_defaultCpi_frame` (`CreateMarket`): exact frame + `mkt.magic = 0`, `mkt.rewardBps' ≤ BPS_DEN`,
      and optional SPL transfer (`createFee > 0`).
    - `op{6,7,8,9,12,20,21}_swap_or_general`: for every SPL-transferring DEX opcode, proves BOTH
      the `defaultCpiHandler → safeSplCpiHandler` swap (reusing existing `compiled_op*_spec` with
      ZERO re-proving of protocol arithmetic!) AND the general `defaultCpiHandler` frame (handling
      foreign/wrapped-SOL DEXes with `dex.key ≠ df.dexKey`).
    - `op23_defaultCpi_fails` (`TradeWithMatcher`): proves Op 23 rejects under `defaultCpiHandler`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpSwap

namespace Percolator.Verify.ChainOpFrames

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator
open Percolator.Program
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap

/-! ===========================================================================
    SECTION 1: `TxSlotsWellFormed` & EXTRA `CpiFreeSpec` HELPERS
    =========================================================================== -/

private theorem writeU8_mem_ne (s : SvmState) (p x : UInt64) (v : UInt8) (hne : x ≠ p) :
    (s.writeU8 p v).mem x = s.mem x := by
  unfold SvmState.writeU8; simp [beq_false_of_ne hne]

private theorem writeU32_mem_out (s : SvmState) (p x : UInt64) (v : UInt32)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hOut : ¬ inSpanNat p 4 x) :
    (s.writeU32 p v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16
  have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega)
  have h3 : (p + 2 + 1).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by rw [h2]; have : (1 : UInt64).toNat = 1 := rfl; omega), h2]; rfl
  rw [writeU8_mem_ne _ (p + 2 + 1) x _ (fun h => hOut ⟨by rw [h, h3]; omega, by rw [h, h3]; omega⟩),
      writeU8_mem_ne _ (p + 2) x _ (fun h => hOut ⟨by rw [h, h2]; omega, by rw [h, h2]; omega⟩),
      writeU8_mem_ne _ (p + 1) x _ (fun h => hOut ⟨by rw [h, h1]; omega, by rw [h, h1]; omega⟩),
      writeU8_mem_ne _ p x _ (fun h => hOut ⟨by rw [h]; omega, by rw [h]; omega⟩)]

private theorem writeU64_mem_out (s : SvmState) (p x : UInt64) (v : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpanNat p 8 x) :
    (s.writeU64 p v).mem x = s.mem x := by
  unfold SvmState.writeU64
  have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  rw [writeU32_mem_out _ (p + 4) x _ (by rw [h4]; omega) (fun hin => by unfold inSpanNat at hin; rw [h4] at hin; exact hOut ⟨by omega, by omega⟩),
      writeU32_mem_out _ p x _ (by omega) (fun hin => by unfold inSpanNat at hin; exact hOut ⟨by omega, by omega⟩)]

/-- Minimal Agave serialized-buffer slot regularity satisfied by EVERY `serializeTx` with `AgaveTxBounds`. -/
def TxSlotsWellFormed (s : SvmState) (input : Ptr) : Prop :=
  ∀ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
    (∀ a, UserSecurity.AccInTx n acc0 s a → s.mem a = ABI.nonDupMarker →
      ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64) ∧
    (∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b →
      s.mem a = ABI.nonDupMarker → s.mem b = ABI.nonDupMarker → a ≠ b →
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr b) ∧
      (a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 ≤ b.toNat ∨
       b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))

/-- Helper: `CursorReachableN (firstAccount ACC_MEM_LO) s idx a` on `ValidSerializedInput` yields `a = accPtr ACC_MEM_LO specs idx`. -/
theorem cursorReachable_accPtr {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) :
    ∀ (idx : Nat) (a : AccountView), idx < specs.length →
      UserSecurity.CursorReachableN (firstAccount ACC_MEM_LO) s idx a →
      a = accPtr ACC_MEM_LO specs idx := by
  intro idx
  induction idx with
  | zero =>
    intro a _ hr; cases hr
    have hOff0 : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    unfold firstAccount accPtr; rw [hOff0]; exact (u64_add_0 (ACC_MEM_LO + 8)).symm
  | succ k ih =>
    intro a hlt hr; cases hr with
    | next hrPrev hStep =>
      have hPrev := ih _ (Nat.lt_of_succ_lt hlt) hrPrev
      rw [hPrev] at hStep
      have hNext := hv.nextCursor_at (Nat.lt_of_succ_lt hlt)
      rw [hNext] at hStep; cases hStep; rfl

/-- Every `serializeTx c metas signers ix progId` with `AgaveTxBounds` satisfies `TxSlotsWellFormed`! -/
theorem serializeTx_txSlotsWellFormed
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) :
    TxSlotsWellFormed (serializeTx c metas signers ix progId) ACC_MEM_LO := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP0 := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = firstAccount ACC_MEM_LO := by
    have hOff0 : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr firstAccount; rw [hOff0]; exact u64_add_0 (ACC_MEM_LO + 8)
  intro n acc0 ix0 pid hP
  rw [hP0] at hP; cases hP
  rw [hAcc0]
  have hOfAcc : ∀ a, UserSecurity.AccInTx (UInt64.ofNat (txAccSpecs c metas signers).length)
        (firstAccount ACC_MEM_LO) (serializeTx c metas signers ix progId) a →
      (serializeTx c metas signers ix progId).mem a = ABI.nonDupMarker →
      ∃ j : Nat, ∃ hj : j < metas.length,
        a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∧
        ((txAccSpecs c metas signers)[j]'(by rw [hLenS]; exact hj)).isDup = false ∧
        (serializeTx c metas signers ix progId).readU64 (a + ABI.accDataLenOffset) =
          ((txAccSpecs c metas signers)[j]'(by rw [hLenS]; exact hj)).dataLen ∧
        LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr a) = (metas[j]'hj).key := by
    intro a ⟨j, hj, hr⟩ hndM
    have hjLt : j < (txAccSpecs c metas signers).length := by
      have hBnd : (txAccSpecs c metas signers).length ≤ 255 := by rw [hLenS]; exact hB.1
      have hOf : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = (txAccSpecs c metas signers).length := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hjM : j < metas.length := hLenS ▸ hjLt
    have haEq := cursorReachable_accPtr hv j a hjLt hr
    have hSlot := hv.slotsValid j hjLt
    unfold ValidAccSlot at hSlot
    cases hDup : ((txAccSpecs c metas signers)[j]'hjLt).isDup
    · simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
      have hF := txAccSpecs_nonDup_fields c metas signers hjM hDup
      have hKey : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = (metas[j]'hjM).key := by
        rw [hSlot.2.2.2.2.1]; exact hF.1
      exact ⟨j, hjM, haEq, hDup, by rw [haEq]; exact hSlot.2.2.2.2.2.2.2.1, by rw [haEq]; exact hKey⟩
    · simp only [hDup, ↓reduceIte] at hSlot
      have h1 : (serializeTx c metas signers ix progId).mem a = ((txAccSpecs c metas signers)[j]'hjLt).dupIdx := by
        rw [haEq]; exact hSlot.1
      rw [hndM] at h1
      exact absurd h1.symm hSlot.2
  constructor
  · intro a ha hndM
    obtain ⟨j, hjM, haEq, hDup, hDlen, _⟩ := hOfAcc a ha hndM
    have hSv := serializeTx_slot_valid_and_disj_progId c metas signers ix progId hB hjM hDup
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [hDlen, haEq]; exact ⟨hSv.1, by rw [← h10k]; exact hSv.2.1⟩
  · intro a b ha hb hndA hndB hne
    obtain ⟨i, hiM, haEq, hDupI, hDlenI, hKeyI⟩ := hOfAcc a ha hndA
    obtain ⟨j, hjM, hbEq, hDupJ, hDlenJ, hKeyJ⟩ := hOfAcc b hb hndB
    have hij : i ≠ j := fun heq => hne (by rw [haEq, hbEq, heq])
    have hPair := serializeTx_nonDup_pair_disjoint c metas signers ix progId hB hiM hjM hij hDupI hDupJ
    refine ⟨by rw [hKeyI, hKeyJ]; exact hPair.1, ?_⟩
    have hi' : i < (txAccSpecs c metas signers).length := hLenS ▸ hiM
    have hj' : j < (txAccSpecs c metas signers).length := hLenS ▸ hjM
    have hDisj := hv.slots_disjoint hi' hj' hij
    have hsi := hv.slotsValid i hi'; unfold ValidAccSlot at hsi; simp only [hDupI, Bool.false_eq_true, ↓reduceIte] at hsi
    have hsj := hv.slotsValid j hj'; unfold ValidAccSlot at hsj; simp only [hDupJ, Bool.false_eq_true, ↓reduceIte] at hsj
    have hbi := accStride_bounds ((txAccSpecs c metas signers)[i]'hi').dataLen hsi.2.2.2.2.2.2.2.2
    have hbj := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hsj.2.2.2.2.2.2.2.2
    have hStrI : ((txAccSpecs c metas signers)[i]'hi').stride =
        (((txAccSpecs c metas signers)[i]'hi').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; simp [hDupI]
    have hStrJ : ((txAccSpecs c metas signers)[j]'hj').stride =
        (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride; simp [hDupJ]
    rw [← hStrI] at hbi; rw [← hStrJ] at hbj
    have hpi := hv.accPtr_toNat (Nat.le_of_lt hi')
    have hpj := hv.accPtr_toNat (Nat.le_of_lt hj')
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [hDlenI, hDlenJ, haEq, hbEq]
    rcases hDisj with h1 | h2
    · left; rw [hpi, hpj]; omega
    · right; rw [hpi, hpj]; omega

/-- Generic CPI-swap bind helper: if `m1` is `CpiFree` and `m2` swaps at the intermediate state, `m1 >>= m2` swaps. -/
theorem bind_swap_cpi {α β : Type} {m1 : SolanaM α} {m2 : α → SolanaM β}
    {s s' : SvmState} {b : β} {h2 : UserSecurity.CpiHandler}
    (h1Free : CpiFree m1)
    (hOk : (m1 >>= m2) s = .ok b s')
    (h2Swap : ∀ a s1, m1 s = .ok a s1 → m2 a s1 = .ok b s' →
      m2 a { s1 with cpiHandler := h2 } = .ok b { s' with cpiHandler := h2 }) :
    (m1 >>= m2) { s with cpiHandler := h2 } = .ok b { s' with cpiHandler := h2 } := by
  obtain ⟨a, s1, h1, h2'⟩ := bind_ok_elim hOk
  simp only [Bind.bind, SolanaM.bind, h1Free h2 s s1 a h1]
  exact h2Swap a s1 h1 h2'

/-- Non-dup account header check helper (`requireNonDup` / `AccountView.requireNonDup`). -/
private theorem accRequireNonDup_cfs {R : UInt64 → Prop} (a : AccountView) (err : UInt64) :
    CpiFreeSpec R 0 (AccountView.requireNonDup a err) := by
  unfold AccountView.requireNonDup; exact cfs_bind0 (cfs_rawLoadU8 a) fun _ => cfs_require _ _

theorem cfs_parse6 {R : UInt64 → Prop} (input : Ptr) : CpiFreeSpec R 0 (parse6 input) := by
  unfold parse6
  exact cfs_bind0 (cfs_numAccounts input) fun n => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_have (cfs_bind0 (cfs_nextCursor _) fun a1 => cfs_bind0 (cfs_nextCursor a1) fun a2 =>
    cfs_bind0 (cfs_nextCursor a2) fun a3 => cfs_bind0 (cfs_nextCursor a3) fun a4 =>
    cfs_bind0 (cfs_nextCursor a4) fun a5 => cfs_bind0 (cfs_nextCursor a5) fun after5 =>
    cfs_bind0 (cfs_skipAccounts (n - 6).toNat after5 (n - 6) rfl) fun after =>
    cfs_bind0 (cfs_rawLoadU64 after) fun _ => cfs_have (cfs_pure _))

theorem cfs_parseStrict6 {R : UInt64 → Prop} (input err : Ptr) : CpiFreeSpec R 0 (parseStrict6 input err) := by
  unfold parseStrict6
  exact cfs_bind0 (cfs_parse6 input) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_pure _

theorem cfs_parse7 {R : UInt64 → Prop} (input : Ptr) : CpiFreeSpec R 0 (parse7 input) := by
  unfold parse7
  exact cfs_bind0 (cfs_numAccounts input) fun n => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_have (cfs_bind0 (cfs_nextCursor _) fun a1 => cfs_bind0 (cfs_nextCursor a1) fun a2 =>
    cfs_bind0 (cfs_nextCursor a2) fun a3 => cfs_bind0 (cfs_nextCursor a3) fun a4 =>
    cfs_bind0 (cfs_nextCursor a4) fun a5 => cfs_bind0 (cfs_nextCursor a5) fun a6 =>
    cfs_bind0 (cfs_nextCursor a6) fun after6 =>
    cfs_bind0 (cfs_skipAccounts (n - 7).toNat after6 (n - 7) rfl) fun after =>
    cfs_bind0 (cfs_rawLoadU64 after) fun _ => cfs_have (cfs_pure _))

theorem cfs_parseStrict7 {R : UInt64 → Prop} (input err : Ptr) : CpiFreeSpec R 0 (parseStrict7 input err) := by
  unfold parseStrict7
  exact cfs_bind0 (cfs_parse7 input) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_pure _

theorem cfs_parse8 {R : UInt64 → Prop} (input : Ptr) : CpiFreeSpec R 0 (parse8 input) := by
  unfold parse8
  exact cfs_bind0 (cfs_numAccounts input) fun n => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_have (cfs_bind0 (cfs_nextCursor _) fun a1 => cfs_bind0 (cfs_nextCursor a1) fun a2 =>
    cfs_bind0 (cfs_nextCursor a2) fun a3 => cfs_bind0 (cfs_nextCursor a3) fun a4 =>
    cfs_bind0 (cfs_nextCursor a4) fun a5 => cfs_bind0 (cfs_nextCursor a5) fun a6 =>
    cfs_bind0 (cfs_nextCursor a6) fun a7 => cfs_bind0 (cfs_nextCursor a7) fun after7 =>
    cfs_bind0 (cfs_skipAccounts (n - 8).toNat after7 (n - 8) rfl) fun after =>
    cfs_bind0 (cfs_rawLoadU64 after) fun _ => cfs_have (cfs_pure _))

theorem cfs_parseStrict8 {R : UInt64 → Prop} (input err : Ptr) : CpiFreeSpec R 0 (parseStrict8 input err) := by
  unfold parseStrict8
  exact cfs_bind0 (cfs_parse8 input) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ =>
    cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_bind0 (accRequireNonDup_cfs _ err) fun _ => cfs_pure _

theorem cfs_checkFreshAccount {R : UInt64 → Prop} (acc : AccountView) (progId exactLen : Ptr) :
    CpiFreeSpec R 0 (Program.checkFreshAccount acc progId exactLen) := by
  unfold Program.checkFreshAccount
  exact cfs_bind0 (cfs_requireWritable acc) fun _ => cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ =>
    cfs_bind0 (cfs_dataLen acc) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU32 _ _) fun _ => cfs_require _ _

theorem cfs_checkSysProg {R : UInt64 → Prop} (acc : AccountView) : CpiFreeSpec R 0 (Program.checkSysProg acc) := by
  unfold Program.checkSysProg; exact cfs_bind0 (cfs_pubkeyIsZero _) fun _ => cfs_require _ _

theorem cfs_checkFundingCfg {R : UInt64 → Prop} (fc tf mm rb : UInt64) :
    CpiFreeSpec R 0 (Program.checkFundingCfg fc tf mm rb) := by
  unfold Program.checkFundingCfg
  exact cfs_ite (fun _ => cfs_have (cfs_have (cfs_have (cfs_have (cfs_have (cfs_have (cfs_have (cfs_require _ _)))))))) fun _ => cfs_pure ()

theorem cfs_loadOptRewardBps {R : UInt64 → Prop} (p len : UInt64) :
    CpiFreeSpec R 0 (Program.loadOptRewardBps p len) := by
  unfold Program.loadOptRewardBps; exact cfs_ite (fun _ => cfs_loadU64 p 100) fun _ => cfs_pure 0

theorem cfs_resolveDup {R : UInt64 → Prop} (raw : AccountView) (idx : UInt8) (prev : AccountView) (err : UInt64) :
    CpiFreeSpec R 0 (AccountView.resolveDup raw idx prev err) := by
  unfold AccountView.resolveDup
  exact cfs_bind0 (cfs_rawLoadU8 raw) fun _ =>
    cfs_ite (fun _ => cfs_pure raw) fun _ => cfs_bind0 (cfs_require _ _) fun _ => cfs_pure prev

/-- Helper: `parseStrict7_nonDup` extracts `s.mem a = ABI.nonDupMarker` for all 7 accounts. -/
private theorem parseStrict7_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict7 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker := by
  unfold parseStrict7 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [AccountView.requireNonDup_ok_iff] at h8; rcases h8 with ⟨nd6, rfl⟩
  cases k8; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩

private theorem parseStrict6_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict6 input err s = .ok (a0, a1, a2, a3, a4, a5, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker := by
  unfold parseStrict6 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  cases k7; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5⟩

private theorem parseStrict8_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict8 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker ∧ s.mem a7 = ABI.nonDupMarker := by
  unfold parseStrict8 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7, _, _⟩, s1, _, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨nd0, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨nd1, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨nd2, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨nd3, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨nd4, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨nd5, rfl⟩
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [AccountView.requireNonDup_ok_iff] at h8; rcases h8 with ⟨nd6, rfl⟩
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [AccountView.requireNonDup_ok_iff] at h9; rcases h9 with ⟨nd7, rfl⟩
  cases k9; exact ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩

private theorem perc_requireNonDup_ok {a : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup a s = .ok () s') : s.mem a = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup rawLoadU8 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.fail, SvmState.readU8] at h
  by_cases hb : (s.mem a == ABI.nonDupMarker) = true
  · simp only [hb, ↓reduceIte] at h; cases h; exact ⟨beq_iff_eq.mp hb, rfl⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem checkSysProg_ok {a : AccountView} {s s' : SvmState}
    (h : Program.checkSysProg a s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) = ⟨0, 0, 0, 0⟩ := by
  unfold Program.checkSysProg at h
  obtain ⟨b, s1, h1, k1⟩ := bind_ok_elim h
  have hs1 := UserSecurity.pubkeyIsZero_ok_pure h1; subst s1
  have ⟨hb, hs'⟩ := UserSecurity.require_ok_elim k1; subst s'
  unfold pubkeyIsZero at h1
  obtain ⟨w0, s0, h0, h1⟩ := bind_ok_elim h1; have ⟨hw0, hs0⟩ := UserSecurity.loadU64_ok_pure h0; subst s0
  obtain ⟨w1, s2, h2, h1⟩ := bind_ok_elim h1; have ⟨hw1, hs2⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
  obtain ⟨w2, s3, h3, h1⟩ := bind_ok_elim h1; have ⟨hw2, hs3⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
  obtain ⟨w3, s4, h4, h1⟩ := bind_ok_elim h1; have ⟨hw3, hs4⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  cases h1; subst hw0; subst hw1; subst hw2; subst hw3
  have hor0 : (((s.readU64 (AccountView.keyPtr a + 0) ||| s.readU64 (AccountView.keyPtr a + 8)) |||
      s.readU64 (AccountView.keyPtr a + 16)) ||| s.readU64 (AccountView.keyPtr a + 24)) = 0 := beq_iff_eq.mp hb
  have hOrZero : ∀ x y : UInt64, (x ||| y) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hbv : (x ||| y).toBitVec = 0 := by rw [hxy]; rfl
    have ⟨hx, hy⟩ := BitVec.or_eq_zero_iff.mp hbv
    exact ⟨UInt64.eq_of_toBitVec_eq hx, UInt64.eq_of_toBitVec_eq hy⟩
  have ⟨h012, hz3⟩ := hOrZero _ _ hor0
  have ⟨h01, hz2⟩ := hOrZero _ _ h012
  have ⟨hz0, hz1⟩ := hOrZero _ _ h01
  rw [u64_add_0] at hz0
  refine ⟨rfl, ?_⟩
  unfold LeanSVM.Verify.readPubkey; rw [hz0, hz1, hz2, hz3]

private theorem checkTokenProg_ok {a : AccountView} {s s' : SvmState}
    (h : Program.checkTokenProg a s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) = LeanSVM.Verify.splTokenProgId := by
  have ⟨hs', hUs⟩ := UserSecurity.percCheckTokenProg_ok_pure h
  subst hs'; refine ⟨rfl, ?_⟩
  apply toUsPubkey_inj; rw [← usReadPubkey_eq, ← usSplTokenProgId_eq]; exact hUs

private theorem requireKeyEq_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyEq a b err s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s a = LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyEq_ok_pure h
  subst hs'; refine ⟨rfl, toUsPubkey_inj ?_⟩
  rw [← usReadPubkey_eq, ← usReadPubkey_eq]; exact hUs

private theorem requireKeyNe_ok {a b err : Ptr} {s s' : SvmState}
    (h : Program.requireKeyNe a b err s = .ok () s') :
    s' = s ∧ LeanSVM.Verify.readPubkey s a ≠ LeanSVM.Verify.readPubkey s b := by
  have ⟨hs', hUs⟩ := UserSecurity.requireKeyNe_ok_pure h
  subst hs'; refine ⟨rfl, fun hEq => hUs ?_⟩
  rw [usReadPubkey_eq, usReadPubkey_eq, hEq]

private theorem checkDexVaultAndMint_ok {dData : Ptr} {mint vaultPda tokProg : AccountView} {s s' : SvmState}
    (h : Program.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s') :
    s' = s ∧
    s.mem tokProg = ABI.nonDupMarker ∧ s.mem mint = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr mint) = LeanSVM.Verify.readPubkey s (dData + DexOff.quoteMint) ∧
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr vaultPda) = LeanSVM.Verify.readPubkey s (dData + DexOff.vaultPda) := by
  unfold Program.checkDexVaultAndMint at h
  obtain ⟨v1, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hv1, hs1⟩ := UserSecurity.rawLoadU8_ok_pure h1; subst hs1; subst hv1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hb1, hs2⟩ := UserSecurity.require_ok_elim h2; subst hs2
  obtain ⟨v2, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hv2, hs3⟩ := UserSecurity.rawLoadU8_ok_pure h3; subst hs3; subst hv2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hb2, hs4⟩ := UserSecurity.require_ok_elim h4; subst hs4
  obtain ⟨v3, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hv3, hs5⟩ := UserSecurity.rawLoadU8_ok_pure h5; subst hs5; subst hv3
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hb3, hs6⟩ := UserSecurity.require_ok_elim h6; subst hs6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, hTok⟩ := checkTokenProg_ok h7; subst hs7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, hMint⟩ := requireKeyEq_ok h8; subst hs8
  have ⟨hs9, hVp⟩ := requireKeyEq_ok k8; subst hs9
  exact ⟨rfl, beq_iff_eq.mp hb1, beq_iff_eq.mp hb2, beq_iff_eq.mp hb3, hTok, hMint, hVp⟩

private theorem nonAlias_of_wf {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {a b : AccountView}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (hndA : s.mem a = ABI.nonDupMarker) (hndB : s.mem b = ABI.nonDupMarker) :
    a ≠ b →
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr b) ∧
    ((AccountView.dataPtr a).toNat + 129 ≤ (AccountView.dataPtr b).toNat + 64 ∨
     (AccountView.dataPtr b).toNat + 72 ≤ (AccountView.dataPtr a).toNat + 64) := by
  intro hne
  have ⟨hA1, hA2⟩ := (hWf n acc0 ix progId hP0).1 a ha hndA
  have ⟨hB1, hB2⟩ := (hWf n acc0 ix progId hP0).1 b hb hndB
  have ⟨hKNe, hDisj⟩ := (hWf n acc0 ix progId hP0).2 a b ha hb hndA hndB hne
  have hDA : (AccountView.dataPtr a).toNat = a.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hDB : (AccountView.dataPtr b).toNat = b.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  refine ⟨hKNe, ?_⟩
  rcases hDisj with h1 | h2
  · left; rw [hDA, hDB]; omega
  · right; rw [hDA, hDB]; omega

/-! ===========================================================================
    SECTION 2: OP 0 (`handleInitDex`) & OP 2 (`handleCreateMarket`) UNDER `defaultCpiHandler`
    =========================================================================== -/

/-- **OP 0 (`handleInitDex`) UNDER `defaultCpiHandler`**:
    Proves `dex.magic = 0`, `vaultPda.dataLen = 0`, and EVERY byte `x ≥ ACC_MEM_LO` outside
    `dex.data`, `admin.lamports`, and `vaultPda[0..253)` is 100% preserved! -/
theorem op0_defaultCpi_frame
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleInitDex input s = .ok () s') :
    ∃ (n : UInt64) (dex admin vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s admin ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem admin = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU32 (AccountView.dataPtr dex) = 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (vaultPda + ABI.accDataLenOffset) = 0 ∧
      s'.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpan (admin + ABI.accLamportsOffset) 8 x →
        ¬ inSpanNat vaultPda 253 x →
        s'.mem x = s.mem x) := by
  unfold Program.handleInitDex at hCall
  obtain ⟨⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨n, hP0, hRDex, hRAdm, _, hRVp, _, hRTok, hRSys⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨ndDex, ndAdm, _, ndVp, _, ndTok, ndSys⟩ := parseStrict7_nonDup h0
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hAdmLo, hAdmHi⟩ := (hWf n dex ix progId hP0).1 admin hRAdm ndAdm
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have ⟨hSysLo, hSysHi⟩ := (hWf n dex ix progId hP0).1 sysProg hRSys ndSys
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hs4, _, hDexLen, hDexMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hs5, hTokKey⟩ := checkTokenProg_ok h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, hSysKey⟩ := checkSysProg_ok h6; subst s6
  obtain ⟨vB, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := UserSecurity.loadU8_ok_pure h7; subst s7
  obtain ⟨dec, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := UserSecurity.loadU8_ok_pure h8; subst s8
  obtain ⟨af, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨cf, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨rl, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := UserSecurity.require_ok_elim h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨hs13, _⟩ := requireKeyEq_ok h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := UserSecurity.loadU64_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := UserSecurity.require_ok_elim h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := UserSecurity.loadU8_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, hs17⟩ := UserSecurity.require_ok_elim h17; subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := UserSecurity.loadU8_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, hs19⟩ := UserSecurity.require_ok_elim h19; subst s19
  -- After optional `allowFreeze == 0` check (pure read-only):
  have hPostAf : ∀ (sA : SvmState), sA = s →
      (do
        requireKeyEq (AccountView.ownerPtr feeVault) (AccountView.keyPtr tokProg) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen feeVault) == 165) PErr.invalidVaultState
        let fvData := AccountView.dataPtr feeVault
        SolanaM.require ((← loadU8 fvData 108) == 1) PErr.invalidVaultState
        requireKeyEq fvData (AccountView.keyPtr mint) PErr.mintMismatch
        let curLam ← AccountView.lamports vaultPda
        if curLam < rl then systemTransfer sysProg admin vaultPda (rl - curLam)
        systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vB
        systemAssignSigned sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vB
        tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
        let dData := AccountView.dataPtr dex
        zeroWordsLoop dData 0 (DexOff.size >>> 3)
        storeU32 dData DexOff.magic MAGIC_DEX
        storeU8 dData DexOff.version 2
        storeU8 dData DexOff.vaultBump vB
        storeU8 dData DexOff.decimals dec
        storeU8 dData DexOff.allowFreeze af
        pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr mint)
        pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr vaultPda)
        pubkeyCopy (dData + DexOff.feeVault) (AccountView.keyPtr feeVault)
        storeU64 dData DexOff.nextMarketId 1
        storeU64 dData DexOff.nextPortfolioId 1
        storeU64 dData DexOff.createFee cf) sA = .ok () s' →
      s.readU64 (vaultPda + ABI.accDataLenOffset) = 0 ∧
      s'.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpan (admin + ABI.accLamportsOffset) 8 x →
        ¬ inSpanNat vaultPda 253 x →
        s'.mem x = s.mem x) := by
    intro sA hsA hRest; subst sA
    obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim hRest; have ⟨hsb1, _⟩ := requireKeyEq_ok hb1; subst b1
    obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2
    obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := UserSecurity.require_ok_elim hb3; subst b3
    obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := UserSecurity.loadU8_ok_pure hb4; subst b4
    obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := UserSecurity.require_ok_elim hb5; subst b5
    obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨hsb6, _⟩ := requireKeyEq_ok hb6; subst b6
    obtain ⟨curLam, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := UserSecurity.loadU64_ok_pure hb7; subst b7
    -- Helper after optional `systemTransfer`:
    have hAfterXfer : ∀ (sT : SvmState),
        sT.cpiHandler = defaultCpiHandler →
        1800 ≤ sT.stackSp.toNat → sT.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 x →
          ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
          sT.mem x = s.mem x) →
        (do
          systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vB
          systemAssignSigned sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vB
          tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
          let dData := AccountView.dataPtr dex
          zeroWordsLoop dData 0 (DexOff.size >>> 3)
          storeU32 dData DexOff.magic MAGIC_DEX
          storeU8 dData DexOff.version 2
          storeU8 dData DexOff.vaultBump vB
          storeU8 dData DexOff.decimals dec
          storeU8 dData DexOff.allowFreeze af
          pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr mint)
          pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr vaultPda)
          pubkeyCopy (dData + DexOff.feeVault) (AccountView.keyPtr feeVault)
          storeU64 dData DexOff.nextMarketId 1
          storeU64 dData DexOff.nextPortfolioId 1
          storeU64 dData DexOff.createFee cf) sT = .ok () s' →
        s.readU64 (vaultPda + ABI.accDataLenOffset) = 0 ∧
        s'.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 x →
          ¬ inSpanNat vaultPda 253 x →
          s'.mem x = s.mem x) := by
      intro sT hCpiT hSpLoT hSpHiT hMemT hTail
      have hSysKeyP : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := by
        unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
      have hTokKeyP : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := by
        unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
      have hVpDataP : (AccountView.dataPtr vaultPda).toNat = vaultPda.toNat + 88 := by
        unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
      have hVpOwnP : (AccountView.ownerPtr vaultPda).toNat = vaultPda.toNat + 40 := by
        unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl
      have hVpLamP : (vaultPda + ABI.accLamportsOffset).toNat = vaultPda.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hVpLenP : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
      have hAdmLamP : (admin + ABI.accLamportsOffset).toNat = admin.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hSysKeyDisj : ∀ a : UInt64, inSpanNat (AccountView.keyPtr sysProg) 32 a →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 a ∧ ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 a := by
        intro a ha; unfold inSpanNat at ha; unfold inSpan
        have hAdm : ¬ ((admin + ABI.accLamportsOffset).toNat ≤ a.toNat ∧ a.toNat < (admin + ABI.accLamportsOffset).toNat + 8) := by
          by_cases hEq : sysProg = admin
          · subst hEq; rw [hSysKeyP] at ha; rw [hAdmLamP]; omega
          · have hD := ((hWf n dex ix progId hP0).2 sysProg admin hRSys hRAdm ndSys ndAdm hEq).2
            rw [hSysKeyP] at ha; rw [hAdmLamP]; rcases hD with h1 | h2 <;> omega
        have hVp : ¬ ((vaultPda + ABI.accLamportsOffset).toNat ≤ a.toNat ∧ a.toNat < (vaultPda + ABI.accLamportsOffset).toNat + 8) := by
          by_cases hEq : sysProg = vaultPda
          · subst hEq; rw [hSysKeyP] at ha; rw [hVpLamP]; omega
          · have hD := ((hWf n dex ix progId hP0).2 sysProg vaultPda hRSys hRVp ndSys ndVp hEq).2
            rw [hSysKeyP] at ha; rw [hVpLamP]; rcases hD with h1 | h2 <;> omega
        exact ⟨by have : (8 : UInt64).toNat = 8 := rfl; omega, by have : (8 : UInt64).toNat = 8 := rfl; omega⟩
      have hSysKeyT : LeanSVM.Verify.readPubkey sT (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
        rw [readPubkey_eq_of_memEqRange (by rw [hSysKeyP]; omega) fun x hx => by
          have hxN : inSpanNat (AccountView.keyPtr sysProg) 32 x := by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
          exact hMemT x (by unfold inSpanNat at hxN; rw [hSysKeyP] at hxN; omega) (hSysKeyDisj x hxN).1 (hSysKeyDisj x hxN).2]
        exact hSysKey
      obtain ⟨_, sAl, hAl, kAl⟩ := bind_ok_elim hTail
      have ⟨hAlCpi, _, hAlSp, _, hVpLenT, hAlMem⟩ := defaultCpi_systemAllocateSigned_ok sysProg vaultPda 165
        TAG_DEX_VAULT (AccountView.keyPtr dex) vB sT sAl hCpiT (by omega) hSpHiT hSysKeyT
        (by rw [hSysKeyP]; omega) (by rw [hSysKeyP]; omega) hVpLo (by have : (165 : UInt64).toNat = 165 := rfl; omega) hAl
      have hVpLen0 : s.readU64 (vaultPda + ABI.accDataLenOffset) = 0 := by
        rw [← hVpLenT]; symm
        apply readU64_eq_of_memEqRange (by rw [hVpLenP]; omega)
        intro x hx; unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
        refine hMemT x (by rw [hVpLenP] at hx; omega) ?_ ?_
        · unfold inSpan; rw [h8]
          by_cases hEq : admin = vaultPda
          · subst hEq; rw [hAdmLamP, hVpLenP] at *; omega
          · have hD := ((hWf n dex ix progId hP0).2 admin vaultPda hRAdm hRVp ndAdm ndVp hEq).2
            rw [hAdmLamP]; rw [hVpLenP] at hx; rcases hD with h1 | h2 <;> omega
        · unfold inSpan; rw [h8, hVpLamP]; rw [hVpLenP] at hx; omega
      have hNotVp253_80 : ∀ x, ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat (vaultPda + 80) (8 + (165 : UInt64).toNat) x := by
        intro x hNot hin; apply hNot; unfold inSpanNat at hin ⊢
        have h80 : (vaultPda + 80).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
        have h165 : (165 : UInt64).toNat = 165 := rfl
        rw [h80, h165] at hin; omega
      have hSysNot80 : ∀ x, inSpanNat (AccountView.keyPtr sysProg) 32 x → ¬ inSpanNat (vaultPda + 80) (8 + (165 : UInt64).toNat) x := by
        intro x hx hin; unfold inSpanNat at hx hin
        have h80 : (vaultPda + 80).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
        have h165 : (165 : UInt64).toNat = 165 := rfl; rw [h80, h165] at hin; rw [hSysKeyP] at hx
        by_cases hEq : sysProg = vaultPda
        · subst hEq; omega
        · have hD := ((hWf n dex ix progId hP0).2 sysProg vaultPda hRSys hRVp ndSys ndVp hEq).2
          rcases hD with h1 | h2 <;> omega
      have hSysKeyAl : LeanSVM.Verify.readPubkey sAl (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
        rw [readPubkey_eq_of_memEqRange (by rw [hSysKeyP]; omega) fun x hx => by
          have hxN : inSpanNat (AccountView.keyPtr sysProg) 32 x := by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
          exact hAlMem x (by unfold inSpanNat at hxN; rw [hSysKeyP] at hxN; omega) (hSysNot80 x hxN)]
        exact hSysKeyT
      have hSub200 : (sT.stackSp - 200).toNat = sT.stackSp.toNat - 200 :=
        u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
      obtain ⟨_, sAs, hAs, kAs⟩ := bind_ok_elim kAl
      have ⟨hAsCpi, _, hAsSp, hAsMem⟩ := defaultCpi_systemAssignSigned_ok sysProg vaultPda (AccountView.keyPtr tokProg)
        TAG_DEX_VAULT (AccountView.keyPtr dex) vB sAl sAs hAlCpi (by rw [hAlSp, hSub200]; omega)
        (by rw [hAlSp, hSub200]; omega) hSysKeyAl (by rw [hSysKeyP]; omega) (by rw [hSysKeyP]; omega) (by omega) hAs
      have hTokNotVp : ∀ x, inSpanNat (AccountView.keyPtr tokProg) 32 x →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∧
          ¬ inSpanNat (vaultPda + 80) (8 + (165 : UInt64).toNat) x ∧ ¬ inSpanNat (AccountView.ownerPtr vaultPda) 32 x := by
        intro x hx; unfold inSpanNat at hx; rw [hTokKeyP] at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h80 : (vaultPda + 80).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
        have h165 : (165 : UInt64).toNat = 165 := rfl
        have hAdm : ¬ inSpan (admin + ABI.accLamportsOffset) 8 x := by
          unfold inSpan; rw [hAdmLamP, h8]
          by_cases hEq : tokProg = admin
          · subst hEq; omega
          · have hD := ((hWf n dex ix progId hP0).2 tokProg admin hRTok hRAdm ndTok ndAdm hEq).2
            rcases hD with h1 | h2 <;> omega
        by_cases hEq : tokProg = vaultPda
        · subst hEq; refine ⟨hAdm, ?_, ?_, ?_⟩
          · unfold inSpan; rw [hVpLamP, h8]; omega
          · unfold inSpanNat; rw [h80, h165]; omega
          · unfold inSpanNat; rw [hVpOwnP]; omega
        · have hD := ((hWf n dex ix progId hP0).2 tokProg vaultPda hRTok hRVp ndTok ndVp hEq).2
          refine ⟨hAdm, ?_, ?_, ?_⟩
          · unfold inSpan; rw [hVpLamP, h8]; rcases hD with h1 | h2 <;> omega
          · unfold inSpanNat; rw [h80, h165]; rcases hD with h1 | h2 <;> omega
          · unfold inSpanNat; rw [hVpOwnP]; rcases hD with h1 | h2 <;> omega
      have hTokKeyAs : LeanSVM.Verify.readPubkey sAs (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [readPubkey_eq_of_memEqRange (s2 := s) (by rw [hTokKeyP]; omega) fun x hx => by
          have hxN : inSpanNat (AccountView.keyPtr tokProg) 32 x := by unfold inSpan at hx; unfold inSpanNat; have : (32 : UInt64).toNat = 32 := rfl; omega
          have hlo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hxN; rw [hTokKeyP] at hxN; omega
          have hN := hTokNotVp x hxN
          rw [hAsMem x hlo hN.2.2.2, hAlMem x hlo hN.2.2.1, hMemT x hlo hN.1 hN.2.1]]
        exact hTokKey
      have hSub224 : (sAl.stackSp - 224).toNat = sAl.stackSp.toNat - 224 :=
        u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; rw [hAlSp, hSub200]; omega)
      obtain ⟨_, sIn, hIn, kIn⟩ := bind_ok_elim kAs
      have ⟨_, _, hInSp, hVpLenAs, _, hInMem⟩ := defaultCpi_tokenInitializeAccount3_ok tokProg vaultPda mint (AccountView.keyPtr vaultPda)
        sAs sIn hAsCpi (by rw [hAsSp, hSub224, hAlSp, hSub200]; omega)
        (by rw [hAsSp, hSub224, hAlSp, hSub200]; omega) hTokKeyAs
        (by rw [hTokKeyP]; omega) (by rw [hTokKeyP]; omega) hVpLo (by omega) hIn
      have hSub224' : (sAs.stackSp - 224).toNat = sAs.stackSp.toNat - 224 :=
        u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; rw [hAsSp, hSub224, hAlSp, hSub200]; omega)
      -- Suffix writes ONLY inside `dex.data`!
      have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 := by
        have hDD : (AccountView.dataPtr dex).toNat = dex.toNat + 88 := by
          unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
        rw [hDD]; rw [hDexLen] at hDexHi; omega
      have hSubDex : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x := fun _ h => h
      have hSuf : CpiFreeSpec (inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat) 0 (do
          let dData := AccountView.dataPtr dex
          zeroWordsLoop dData 0 (DexOff.size >>> 3)
          storeU32 dData DexOff.magic MAGIC_DEX
          storeU8 dData DexOff.version 2
          storeU8 dData DexOff.vaultBump vB
          storeU8 dData DexOff.decimals dec
          storeU8 dData DexOff.allowFreeze af
          pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr mint)
          pubkeyCopy (dData + DexOff.vaultPda) (AccountView.keyPtr vaultPda)
          pubkeyCopy (dData + DexOff.feeVault) (AccountView.keyPtr feeVault)
          storeU64 dData DexOff.nextMarketId 1
          storeU64 dData DexOff.nextPortfolioId 1
          storeU64 dData DexOff.createFee cf) := by
        apply cfs_have
        apply cfs_bind0 (cfs_zeroWordsLoop_in hDNW hSubDex 26 0 (DexOff.size >>> 3) (by decide) (by decide)); intro _
        apply cfs_bind0 (cfs_storeU32_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU8_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU8_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU8_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU8_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_pubkeyCopy_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_pubkeyCopy_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_pubkeyCopy_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex); intro _
        exact cfs_storeU64_in (sz := DexOff.size.toNat) (Nat.le_of_lt hDNW) (by decide) hSubDex
      have ⟨_, _, _, _, hSufMem⟩ := hSuf.2 sIn () s' (Nat.zero_le _) (by rw [hInSp, hSub224', hAsSp, hSub224, hAlSp, hSub200]; omega) kIn
      have hVpLenPost : s'.readU64 (vaultPda + ABI.accDataLenOffset) = 165 := by
        rw [← hVpLenAs]
        apply readU64_eq_of_memEqRange (by rw [hVpLenP]; omega)
        intro x hx; unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by rw [hVpLenP] at hx; omega
        have hNotDex : ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x := by
          have hVpNeDex : vaultPda ≠ dex := fun heq => by rw [heq, hDexLen] at hVpLen0; exact absurd hVpLen0 (by decide)
          have hD := ((hWf n dex ix progId hP0).2 vaultPda dex hRVp hRDex ndVp ndDex hVpNeDex).2
          rw [hDexLen] at hD
          have hDD : (AccountView.dataPtr dex).toNat = dex.toNat + 88 := by
            unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
          intro hin; unfold inSpanNat at hin; rw [hDD] at hin; rw [hVpLenP, h8] at hx; rcases hD with h1 | h2 <;> omega
        have hNotVpData : ¬ inSpanNat (AccountView.dataPtr vaultPda) 165 x := fun hin => by
          unfold inSpanNat at hin; rw [hVpDataP] at hin; rw [hVpLenP, h8] at hx; omega
        rw [hSufMem x hxLo hNotDex, hInMem x hxLo hNotVpData]
      refine ⟨hVpLen0, hVpLenPost, fun x hxLo hNotDex hNotAdm hNotVp => ?_⟩
      have hNotVpData : ¬ inSpanNat (AccountView.dataPtr vaultPda) 165 x := fun hin => hNotVp (by unfold inSpanNat at hin ⊢; rw [hVpDataP] at hin; omega)
      have hNotVpOwn : ¬ inSpanNat (AccountView.ownerPtr vaultPda) 32 x := fun hin => hNotVp (by unfold inSpanNat at hin ⊢; rw [hVpOwnP] at hin; omega)
      have hNotVpLam : ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x := fun hin => hNotVp (by unfold inSpan at hin; unfold inSpanNat; rw [hVpLamP] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      rw [hSufMem x hxLo hNotDex, hInMem x hxLo hNotVpData, hAsMem x hxLo hNotVpOwn,
          hAlMem x hxLo (hNotVp253_80 x hNotVp), hMemT x hxLo hNotAdm hNotVpLam]
    by_cases hLt : curLam < rl
    · simp only [hLt, ↓reduceIte] at kb7
      obtain ⟨_, sT, hT, kT⟩ := bind_ok_elim kb7
      have ⟨hTCpi, _, hTSp, hTMem⟩ := defaultCpi_systemTransfer_ok sysProg admin vaultPda (rl - curLam) s sT
        hCpi (by omega) hSpHi (by omega) (by omega) hT
      have hSub200 : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 :=
        u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
      exact hAfterXfer sT hTCpi (by rw [hTSp, hSub200]; omega) (by rw [hTSp, hSub200]; omega) hTMem kT
    · simp only [hLt, ↓reduceIte] at kb7
      exact hAfterXfer s hCpi (by omega) hSpHi (fun _ _ _ _ => rfl) kb7
  by_cases haf : (af == 0) = true
  · simp only [haf, ↓reduceIte] at k19
    obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; have ⟨_, hs20⟩ := UserSecurity.loadU32_ok_pure h20; subst s20
    obtain ⟨_, s21, h21, k21⟩ := bind_ok_elim k20; have ⟨_, hs21⟩ := UserSecurity.require_ok_elim h21; subst s21
    have ⟨hVp0, hVp165, hFrame⟩ := hPostAf s rfl k21
    exact ⟨n, dex, admin, vaultPda, ix, progId, hP0, hRDex, hRAdm, hRVp, ndDex, ndAdm, ndVp, hDexMag0, hDexLen, hVp0, hVp165, hFrame⟩
  · simp only [haf, Bool.false_eq_true, ↓reduceIte] at k19
    have ⟨hVp0, hVp165, hFrame⟩ := hPostAf s rfl k19
    exact ⟨n, dex, admin, vaultPda, ix, progId, hP0, hRDex, hRAdm, hRVp, ndDex, ndAdm, ndVp, hDexMag0, hDexLen, hVp0, hVp165, hFrame⟩

/-- **OP 2 (`handleCreateMarket`) UNDER `defaultCpiHandler`**:
    Proves `mkt.magic = 0`, `mkt.dataLen = MktOff.size`, `s'.readU64 (mkt.dataPtr + rewardBps) ≤ BPS_DEN`,
    and exact frame + optional SPL transfer (`createFee > 0`). -/
theorem op2_defaultCpi_frame
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hCall : Program.handleCreateMarket input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt creator creatorTok feeVaultTok : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (createFee : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s creator ∧ UserSecurity.AccInTx n dex s creatorTok ∧
      UserSecurity.AccInTx n dex s feeVaultTok ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem creator = ABI.nonDupMarker ∧ s.mem creatorTok = ABI.nonDupMarker ∧
      s.mem feeVaultTok = ABI.nonDupMarker ∧
      s.readU32 (AccountView.dataPtr mkt) = 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dex) = LeanSVM.Verify.readPubkey s progId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr mkt) = LeanSVM.Verify.readPubkey s progId ∧
      s.mem (creator + ABI.accIsSignerOffset) ≠ 0 ∧
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
      (createFee = 0 →
        ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex + DexOff.nextMarketId) 8 x →
          ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
          s'.mem x = s.mem x) ∧
      (createFee ≠ 0 →
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr creatorTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr creatorTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr feeVaultTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr feeVaultTok) ≠ LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        (LeanSVM.Verify.readPubkey s (AccountView.dataPtr creatorTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr creator) ∨
          s.readU32 (AccountView.dataPtr creatorTok + 72) = 1) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex + DexOff.nextMarketId) 8 x →
          ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
          ¬ inSpanNat creatorTok 253 x →
          ¬ inSpanNat feeVaultTok 253 x →
          s'.mem x = s.mem x) ∧
        (s.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 →
          feeVaultTok ≠ dex → feeVaultTok ≠ mkt →
          UserSecurity.splBalance s feeVaultTok ≤ UserSecurity.splBalance s' feeVaultTok ∧
          (∀ x : UInt64, inSpanNat feeVaultTok 253 x →
            ¬ inSpan (AccountView.dataPtr feeVaultTok + 64) 8 x →
            (creatorTok = feeVaultTok ∨ ¬ inSpanNat creatorTok 253 x) →
            s'.mem x = s.mem x))) := by
  unfold Program.handleCreateMarket at hCall
  obtain ⟨⟨dex, mkt, mint, oracleAuth, creatorRaw, creatorTok, feeVaultTokRaw, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨n, hP0, _, hRDex, hRMkt, hRMint, hROr, _, hRCT, _, hRTok⟩ := UserSecurity.parse8_reach h0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨ndDex, hs1⟩ := perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨ndMkt, hs2⟩ := perc_requireNonDup_ok h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨ndMint, hs3⟩ := perc_requireNonDup_ok h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndOr, hs4⟩ := perc_requireNonDup_ok h4; subst s4
  obtain ⟨creator, s5, h5, k5⟩ := bind_ok_elim k4
  have ⟨hs5, hRCr, ndCr⟩ : s5 = s ∧ UserSecurity.AccInTx n dex s creator ∧ s.mem creator = ABI.nonDupMarker := by
    unfold AccountView.resolveDup at h5
    obtain ⟨b, b1, hb1, kb1⟩ := bind_ok_elim h5; have ⟨hb1v, hsb1⟩ := UserSecurity.rawLoadU8_ok_pure hb1; subst b1; rw [hb1v] at kb1
    by_cases hnd : (s.readU8 creatorRaw == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at kb1; cases kb1
      have ⟨n', hP0', _, _, _, _, _, hR4, _, _, _⟩ := UserSecurity.parse8_reach h0
      rw [hP0] at hP0'; cases hP0'
      exact ⟨rfl, hR4, beq_iff_eq.mp hnd⟩
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at kb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := UserSecurity.require_ok_elim hb2; subst b2
      cases kb2; exact ⟨rfl, hROr, ndOr⟩
  subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨ndCT, hs6⟩ := perc_requireNonDup_ok h6; subst s6
  obtain ⟨feeVaultTok, s7, h7, k7⟩ := bind_ok_elim k6
  have ⟨hs7, hRFV, ndFV⟩ : s7 = s ∧ UserSecurity.AccInTx n dex s feeVaultTok ∧ s.mem feeVaultTok = ABI.nonDupMarker := by
    unfold AccountView.resolveDup at h7
    obtain ⟨b, b1, hb1, kb1⟩ := bind_ok_elim h7; have ⟨hb1v, hsb1⟩ := UserSecurity.rawLoadU8_ok_pure hb1; subst b1; rw [hb1v] at kb1
    by_cases hnd : (s.readU8 feeVaultTokRaw == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at kb1; cases kb1
      have ⟨n', hP0', _, _, _, _, _, _, _, hR6, _⟩ := UserSecurity.parse8_reach h0
      rw [hP0] at hP0'; cases hP0'
      exact ⟨rfl, hR6, beq_iff_eq.mp hnd⟩
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at kb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := UserSecurity.require_ok_elim hb2; subst b2
      cases kb2; exact ⟨rfl, hRCT, ndCT⟩
  subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨ndTok, hs8⟩ := perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := UserSecurity.require_ok_elim h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, hCrSig⟩ := UserSecurity.requireSigner_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hs12, hDexOwnUs, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨hs13, hMktOwnUs, hMktLen, hMktMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h13; subst s13
  have hDexOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dex) = LeanSVM.Verify.readPubkey s progId := by
    apply toUsPubkey_inj; rw [← usReadPubkey_eq, ← usReadPubkey_eq]; exact hDexOwnUs
  have hMktOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr mkt) = LeanSVM.Verify.readPubkey s progId := by
    apply toUsPubkey_inj; rw [← usReadPubkey_eq, ← usReadPubkey_eq]; exact hMktOwnUs
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨hs14, hTokKey⟩ := checkTokenProg_ok h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨hs15, _⟩ := requireKeyEq_ok h15; subst s15
  obtain ⟨maxFrontBps, sL1, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU16_ok_pure hL; subst sL1
  obtain ⟨initPrice, sL2, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL2
  obtain ⟨exitWindow, sL3, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL3
  obtain ⟨maxStaleness, sL4, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL4
  obtain ⟨fundingCfg, sL5, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL5
  obtain ⟨imBps, sL6, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL6
  obtain ⟨mmBps, sL7, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL7
  obtain ⟨liqFeeBps, sL8, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL8
  obtain ⟨tradeFeeBps, sL9, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL9
  obtain ⟨maxMoveBps, sL10, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL10
  obtain ⟨maxInsDrawBps, sL11, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL11
  obtain ⟨maxOi, sL12, hL, k15⟩ := bind_ok_elim k15; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure hL; subst sL12
  obtain ⟨minMm, s16, h16, k16⟩ := bind_ok_elim k15
  have hs16 : s16 = s := by
    unfold Program.loadOptU64 at h16; split at h16
    · exact (UserSecurity.loadU64_ok_pure h16).2
    · cases h16; rfl
  subst s16
  obtain ⟨rewardBps, s17, h17, k17⟩ := bind_ok_elim k16
  have hs17 : s17 = s := by
    unfold Program.loadOptRewardBps at h17; split at h17
    · exact (UserSecurity.loadU64_ok_pure h17).2
    · cases h17; rfl
  subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := UserSecurity.require_ok_elim h18; subst s18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨hRewB, hs19⟩ := UserSecurity.require_ok_elim h19; subst s19
  have hRewLe : rewardBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRewB)
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hCrLo, hCrHi⟩ := (hWf n dex ix progId hP0).1 creator hRCr ndCr
  have ⟨hCTLo, hCTHi⟩ := (hWf n dex ix progId hP0).1 creatorTok hRCT ndCT
  have ⟨hFVLo, hFVHi⟩ := (hWf n dex ix progId hP0).1 feeVaultTok hRFV ndFV
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD : (AccountView.dataPtr dex).toNat = dex.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hMD : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; omega
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; omega
  let R2 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex + DexOff.nextMarketId) 8 x ∨ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x
  have hSufCfs : ∀ (sPre : SvmState),
      100 ≤ sPre.stackSp.toNat → sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        let mid ← loadU64 (AccountView.dataPtr dex) DexOff.nextMarketId
        storeU64 (AccountView.dataPtr dex) DexOff.nextMarketId (← checkedAdd64 mid 1)
        let mData := AccountView.dataPtr mkt
        zeroWordsLoop mData 0 (MktOff.size >>> 3)
        storeU32 mData MktOff.magic MAGIC_MARKET
        storeU8  mData MktOff.status STATUS_ACTIVE
        storeU16 mData MktOff.maxFrontBps maxFrontBps
        storeU64 mData MktOff.marketId mid
        pubkeyCopy (mData + MktOff.dex)        (AccountView.keyPtr dex)
        pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
        storeU64 mData MktOff.markPrice initPrice
        storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
        storeU64 mData MktOff.exitWindow exitWindow
        storeU64 mData MktOff.maxStaleness maxStaleness
        storeU64 mData MktOff.imBps imBps
        storeU64 mData MktOff.mmBps mmBps
        storeU64 mData MktOff.liqFeeBps liqFeeBps
        storeU64 mData MktOff.tradeFeeBps tradeFeeBps
        storeU64 mData MktOff.maxMoveBps maxMoveBps
        storeU64 mData MktOff.maxInsDrawBps maxInsDrawBps
        storeU64 mData MktOff.maxOi maxOi
        storeU64 mData MktOff.adlLong ADL_ONE
        storeU64 mData MktOff.adlShort ADL_ONE
        storeU64 mData MktOff.kLong K_ZERO
        storeU64 mData MktOff.kShort K_ZERO
        storeU64 mData MktOff.minMm minMm
        storeU64 mData MktOff.rewardBps rewardBps
        if rewardBps > 0 then pubkeyCopy (mData + MktOff.rewardRecipient) (ix.ptr + 108)
        storeU64 mData MktOff.fundingCfg fundingCfg
        storeU64 mData MktOff.premiumEwma PREM_ZERO) sPre = .ok () s' →
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R2 x → s'.mem x = sPre.mem x) := by
    intro sPre hLoP hHiP hTail
    have hDexNxtNW : (AccountView.dataPtr dex + DexOff.nextMarketId).toNat + 8 ≤ 2 ^ 64 := by
      have h136 : DexOff.nextMarketId.toNat = 136 := rfl
      have h208 : DexOff.size.toNat = 208 := rfl
      rw [u64_add_toNat_noWrap (by omega)]; omega
    have hMktIn : ∀ x, inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x → R2 x := fun _ h => Or.inr h
    have hCfs : CpiFreeSpec R2 40 (do
        let mid ← loadU64 (AccountView.dataPtr dex) DexOff.nextMarketId
        storeU64 (AccountView.dataPtr dex) DexOff.nextMarketId (← checkedAdd64 mid 1)
        let mData := AccountView.dataPtr mkt
        zeroWordsLoop mData 0 (MktOff.size >>> 3)
        storeU32 mData MktOff.magic MAGIC_MARKET
        storeU8  mData MktOff.status STATUS_ACTIVE
        storeU16 mData MktOff.maxFrontBps maxFrontBps
        storeU64 mData MktOff.marketId mid
        pubkeyCopy (mData + MktOff.dex)        (AccountView.keyPtr dex)
        pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
        storeU64 mData MktOff.markPrice initPrice
        storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
        storeU64 mData MktOff.exitWindow exitWindow
        storeU64 mData MktOff.maxStaleness maxStaleness
        storeU64 mData MktOff.imBps imBps
        storeU64 mData MktOff.mmBps mmBps
        storeU64 mData MktOff.liqFeeBps liqFeeBps
        storeU64 mData MktOff.tradeFeeBps tradeFeeBps
        storeU64 mData MktOff.maxMoveBps maxMoveBps
        storeU64 mData MktOff.maxInsDrawBps maxInsDrawBps
        storeU64 mData MktOff.maxOi maxOi
        storeU64 mData MktOff.adlLong ADL_ONE
        storeU64 mData MktOff.adlShort ADL_ONE
        storeU64 mData MktOff.kLong K_ZERO
        storeU64 mData MktOff.kShort K_ZERO
        storeU64 mData MktOff.minMm minMm
        storeU64 mData MktOff.rewardBps rewardBps
        if rewardBps > 0 then pubkeyCopy (mData + MktOff.rewardRecipient) (ix.ptr + 108)
        storeU64 mData MktOff.fundingCfg fundingCfg
        storeU64 mData MktOff.premiumEwma PREM_ZERO) := by
      apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
      apply cfs_bind0 (cfs_rawStoreU64 (AccountView.dataPtr dex + DexOff.nextMarketId) _ hDexNxtNW fun _ _ hx => Or.inl hx); intro _
      apply cfs_have
      apply cfs_bind0 (cfs_zeroWordsLoop_in hMNW hMktIn 52 0 (MktOff.size >>> 3) (by decide) (by decide)); intro _
      apply cfs_bind0 (cfs_storeU32_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU8_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU16_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_pubkeyCopy_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_pubkeyCopy_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind_r0 cfs_getClockSlot; intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
      apply cfs_have
      apply cfs_ite
      · intro _
        apply cfs_bind0 (cfs_pubkeyCopy_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
        exact cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn
      · intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn); intro _
        exact cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hMNW) (by decide) hMktIn
    have ⟨_, _, _, _, hMem⟩ := hCfs.2 sPre () s' (by omega) hHiP hTail
    -- Also read back `rewardBps` written right before `if rewardBps > 0 ...; storeU64 fundingCfg; storeU64 premiumEwma`!
    have hRewPost : s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = rewardBps := by
      -- Peel only the last 3 writes after `storeU64 mData MktOff.rewardBps rewardBps` (disjoint from `[352..360)`)!
      have hDisjTail : ∀ (st : SvmState),
          (do
            if rewardBps > 0 then pubkeyCopy (AccountView.dataPtr mkt + MktOff.rewardRecipient) (ix.ptr + 108)
            storeU64 (AccountView.dataPtr mkt) MktOff.fundingCfg fundingCfg
            storeU64 (AccountView.dataPtr mkt) MktOff.premiumEwma PREM_ZERO) st = .ok () s' →
          s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = st.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) := by
        intro st hT
        have hNotRew : ∀ x, inSpanNat (AccountView.dataPtr mkt + MktOff.rewardBps) 8 x →
            ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardRecipient) 32 x ∧
            ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.fundingCfg) 8 x ∧
            ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.premiumEwma) 8 x := by
          intro x hx; unfold inSpanNat at hx ⊢
          have h1 : (AccountView.dataPtr mkt + MktOff.rewardBps).toNat = (AccountView.dataPtr mkt).toNat + 352 :=
            u64_add_toNat_noWrap (by have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
          have h2 : (AccountView.dataPtr mkt + MktOff.rewardRecipient).toNat = (AccountView.dataPtr mkt).toNat + 368 :=
            u64_add_toNat_noWrap (by have : MktOff.rewardRecipient.toNat = 368 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
          have h3 : (AccountView.dataPtr mkt + MktOff.fundingCfg).toNat = (AccountView.dataPtr mkt).toNat + 400 :=
            u64_add_toNat_noWrap (by have : MktOff.fundingCfg.toNat = 400 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
          have h4 : (AccountView.dataPtr mkt + MktOff.premiumEwma).toNat = (AccountView.dataPtr mkt).toNat + 408 :=
            u64_add_toNat_noWrap (by have : MktOff.premiumEwma.toNat = 408 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
          rw [h1] at hx; rw [h2, h3, h4]; omega
        have hRewNW : (AccountView.dataPtr mkt + MktOff.rewardBps).toNat + 8 ≤ 2 ^ 64 := by
          rw [u64_add_toNat_noWrap (by have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]
          have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega
        have hEnd2 : ∀ (st1 : SvmState),
            (do storeU64 (AccountView.dataPtr mkt) MktOff.fundingCfg fundingCfg
                storeU64 (AccountView.dataPtr mkt) MktOff.premiumEwma PREM_ZERO) st1 = .ok () s' →
            s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = st1.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) := by
          intro st1 hE
          obtain ⟨_, st2, hF, hP⟩ := bind_ok_elim hE
          rw [storeU64_ok_iff] at hF hP; subst hF; subst hP
          apply readU64_eq_of_memEqRange hRewNW; intro x hx
          have hN := hNotRew x hx
          rw [writeU64_mem_out _ _ x _ (by rw [u64_add_toNat_noWrap (by have : MktOff.premiumEwma.toNat = 408 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]; have : MktOff.premiumEwma.toNat = 408 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) hN.2.2,
              writeU64_mem_out _ _ x _ (by rw [u64_add_toNat_noWrap (by have : MktOff.fundingCfg.toNat = 400 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]; have : MktOff.fundingCfg.toNat = 400 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) hN.2.1]
        by_cases hRPos : rewardBps > 0
        · simp only [hRPos, ↓reduceIte] at hT
          obtain ⟨_, st1, hCp, hE⟩ := bind_ok_elim hT
          rw [hEnd2 st1 hE]
          have hCpNW : (AccountView.dataPtr mkt + MktOff.rewardRecipient).toNat + 32 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by have : MktOff.rewardRecipient.toNat = 368 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]
            have : MktOff.rewardRecipient.toNat = 368 := rfl; have : MktOff.size.toNat = 416 := rfl; omega
          unfold pubkeyCopy at hCp
          obtain ⟨_, a0, ha0, hCp⟩ := bind_ok_elim hCp; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure ha0; subst a0
          obtain ⟨_, w0, hw0, hCp⟩ := bind_ok_elim hCp; unfold rawStoreU64 at hw0; cases hw0
          obtain ⟨_, a1, ha1, hCp⟩ := bind_ok_elim hCp; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure ha1; subst a1
          obtain ⟨_, w1, hw1, hCp⟩ := bind_ok_elim hCp; unfold rawStoreU64 at hw1; cases hw1
          obtain ⟨_, a2, ha2, hCp⟩ := bind_ok_elim hCp; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure ha2; subst a2
          obtain ⟨_, w2, hw2, hCp⟩ := bind_ok_elim hCp; unfold rawStoreU64 at hw2; cases hw2
          obtain ⟨_, a3, ha3, hCp⟩ := bind_ok_elim hCp; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure ha3; subst a3
          unfold rawStoreU64 at hCp; cases hCp
          apply readU64_eq_of_memEqRange hRewNW; intro x hx
          have hOut : ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.rewardRecipient) 32 x :=
            (hNotRew x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).1
          have hStep : ∀ (off : UInt64), off.toNat + 8 ≤ 32 →
              ((AccountView.dataPtr mkt + MktOff.rewardRecipient) + off).toNat + 8 ≤ 2 ^ 64 ∧
              ¬ inSpanNat ((AccountView.dataPtr mkt + MktOff.rewardRecipient) + off) 8 x := fun off hf => by
            have ho := u64_add_toNat_noWrap (a := AccountView.dataPtr mkt + MktOff.rewardRecipient) (b := off) (by omega)
            exact ⟨by rw [ho]; omega, fun hin => hOut (by unfold inSpanNat at hin ⊢; rw [ho] at hin; omega)⟩
          rw [writeU64_mem_out _ _ x _ (hStep 24 (by decide)).1 (hStep 24 (by decide)).2,
              writeU64_mem_out _ _ x _ (hStep 16 (by decide)).1 (hStep 16 (by decide)).2,
              writeU64_mem_out _ _ x _ (hStep 8 (by decide)).1 (hStep 8 (by decide)).2,
              writeU64_mem_out _ _ x _ (by omega) (fun hin => hOut (by unfold inSpanNat at hin ⊢; omega))]
        · simp only [hRPos, ↓reduceIte] at hT; exact hEnd2 st hT
      -- Skip 27 steps down to `storeU64 mData MktOff.rewardBps rewardBps`!
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail; obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, _, _, hTail⟩ := bind_ok_elim hTail
      obtain ⟨_, stW, hW, hTail⟩ := bind_ok_elim hTail
      rw [hDisjTail stW hTail, (storeU64_ok_iff _ _ _ _ _ _).mp hW]
      exact readU64_writeU64_same' _ _ _
    exact ⟨by rw [hRewPost]; exact hRewLe, hMem⟩
  -- Peel `if rewardBps > 0` join point cleanly without retyping the tail!
  have hPeelRew : ∀ (jp : Unit → SolanaM Unit),
      (if rewardBps > 0 then do
          SolanaM.require (ix.len >= 140) Err.invalidInstructionData
          let z ← pubkeyIsZero (ix.ptr + 108)
          let r ← SolanaM.require (!z) PErr.invalidParams
          jp r
        else jp ()) s = .ok () s' →
      jp () s = .ok () s' := by
    intro jp h
    by_cases hRPos : rewardBps > 0
    · simp only [hRPos, ↓reduceIte] at h
      obtain ⟨_, r1, hr1, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim hr1; subst r1
      obtain ⟨_, r2, hr2, h⟩ := bind_ok_elim h; have _ := UserSecurity.pubkeyIsZero_ok_pure hr2; subst r2
      obtain ⟨_, r3, hr3, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim hr3; subst r3
      exact h
    · simp only [hRPos, ↓reduceIte] at h; exact h
  have kR := hPeelRew _ k19
  obtain ⟨_, a1, ha1, hRest⟩ := bind_ok_elim kR; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
  obtain ⟨_, a2, ha2, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha2; subst a2
  obtain ⟨_, a3, ha3, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha3; subst a3
  obtain ⟨_, a4, ha4, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  obtain ⟨_, a5, ha5, hRest⟩ := bind_ok_elim hRest; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, hRest⟩ := bind_ok_elim hRest; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha7; subst a7
  obtain ⟨_, a8, ha8, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha8; subst a8
  obtain ⟨_, a9, ha9, hRest⟩ := bind_ok_elim hRest
  have ⟨hC9, _, hLe9, hDr9, hM9⟩ := (cfs_checkFundingCfg (R := fun _ => False) fundingCfg tradeFeeBps maxMoveBps rewardBps).2 s () a9 (Nat.zero_le _) hSpHi ha9
  obtain ⟨initNot, a10, ha10, hRest⟩ := bind_ok_elim hRest
  have ⟨hC10, _, hLe10, hDr10, hM10⟩ := (cfs_mulDiv64Ceil (R := fun _ => False) maxOi initPrice POS_SCALE).2 a9 initNot a10 (by omega) (Nat.le_trans hLe9 hSpHi) ha10
  obtain ⟨_, a11, ha11, hRest⟩ := bind_ok_elim hRest; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha11; subst a11
  have hCpiV : a10.cpiHandler = defaultCpiHandler := hC10.trans (hC9.trans hCpi)
  have hSpLoV : 2000 ≤ a10.stackSp.toNat := by omega
  have hSpHiV : a10.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLe10 (Nat.le_trans hLe9 hSpHi)
  have hMemV : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a10.mem x = s.mem x :=
    fun x hx => (hM10 x hx (fun h => h)).trans (hM9 x hx (fun h => h))
  obtain ⟨cf, sC, hC, kC⟩ := bind_ok_elim hRest
  have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hC; subst sC
  by_cases hPos : cf > 0
  · simp only [hPos, ↓reduceIte] at kC
    have hCfNe0 : cf ≠ 0 := fun h0 => by rw [h0] at hPos; exact absurd hPos (by decide)
    obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kC; have ⟨_, _⟩ := requireKeyEq_ok hc1; subst c1
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨_, hFVNeVp⟩ := requireKeyNe_ok hc2; subst c2
    obtain ⟨dec, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hc3; subst c3
    obtain ⟨_, sX, hXfer, kX⟩ := bind_ok_elim kc3
    have hKOf : ∀ (a : AccountView), a.toNat + 88 < 2 ^ 64 → (AccountView.keyPtr a).toNat = a.toNat + 8 := fun a h => by
      unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
    have hOOf : ∀ (a : AccountView), a.toNat + 88 < 2 ^ 64 → (AccountView.ownerPtr a).toNat = a.toNat + 40 := fun a h => by
      unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl
    have hDOf : ∀ (a : AccountView), a.toNat + 88 < 2 ^ 64 → (AccountView.dataPtr a).toNat = a.toNat + 88 := fun a h => by
      unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
    have hPkV : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
        LeanSVM.Verify.readPubkey a10 p = LeanSVM.Verify.readPubkey s p := fun p hlo hhi =>
      readPubkey_eq_of_memEqRange hhi fun x hx => hMemV x (by unfold inSpan at hx; omega)
    have hU32V : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
        a10.readU32 p = s.readU32 p := fun p hlo hhi =>
      readU32_eq_of_memEqRange hhi fun x hx => hMemV x (by unfold inSpan at hx; omega)
    have hTokKeyV : LeanSVM.Verify.readPubkey a10 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [hPkV _ (by rw [hKOf tokProg (by omega)]; omega) (by rw [hKOf tokProg (by omega)]; omega)]; exact hTokKey
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg creatorTok mint feeVaultTok creator cf dec a10 sX
      hCpiV (by omega) hSpHiV hTokLo (by omega) hCTLo (by omega) hMintLo (by omega) hFVLo (by omega) hCrLo (by omega) hTokKeyV hXfer
    have hSub376 : (a10.stackSp - 376).toNat = a10.stackSp.toNat - 376 :=
      u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    have ⟨hRew', hSufM⟩ := hSufCfs sX (by rw [hGen.2.2.1, hSub376]; omega) (by rw [hGen.2.2.1, hSub376]; omega) kX
    have hCTOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr creatorTok) = splTokenProgId := by
      rw [← hPkV _ (by rw [hOOf creatorTok (by omega)]; omega) (by rw [hOOf creatorTok (by omega)]; omega)]
      exact hGen.2.2.2.1
    have hFVOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr feeVaultTok) = splTokenProgId := by
      rw [← hPkV _ (by rw [hOOf feeVaultTok (by omega)]; omega) (by rw [hOOf feeVaultTok (by omega)]; omega)]
      exact hGen.2.2.2.2.1
    have hFVNeVpS : LeanSVM.Verify.readPubkey s (AccountView.keyPtr feeVaultTok) ≠ LeanSVM.Verify.readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) := by
      have hVp72 : DexOff.vaultPda.toNat = 72 := rfl
      have hSz208 : DexOff.size.toNat = 208 := rfl
      have hDVp : (AccountView.dataPtr dex + DexOff.vaultPda).toNat = (AccountView.dataPtr dex).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), hVp72]
      rw [← hPkV (AccountView.keyPtr feeVaultTok) (by rw [hKOf feeVaultTok (by omega)]; omega) (by rw [hKOf feeVaultTok (by omega)]; omega),
          ← hPkV (AccountView.dataPtr dex + DexOff.vaultPda) (by rw [hDVp]; omega) (by rw [hDVp]; omega)]
      exact hFVNeVp
    have hAuth : LeanSVM.Verify.readPubkey s (AccountView.dataPtr creatorTok + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr creator) ∨
        s.readU32 (AccountView.dataPtr creatorTok + 72) = 1 := by
      have hCTD := hDOf creatorTok (by omega)
      rcases hGen.2.2.2.2.2.2.1 with hEq | hDel
      · left
        have h32 : (AccountView.dataPtr creatorTok + 32).toNat = creatorTok.toNat + 120 := by
          rw [u64_add_toNat_noWrap (by rw [hCTD]; have : (32 : UInt64).toNat = 32 := rfl; omega), hCTD]; rfl
        rw [← hPkV _ (by rw [h32]; omega) (by rw [h32]; omega),
            ← hPkV _ (by rw [hKOf creator (by omega)]; omega) (by rw [hKOf creator (by omega)]; omega)]
        exact hEq
      · right
        have h72 : (AccountView.dataPtr creatorTok + 72).toNat = creatorTok.toNat + 160 := by
          rw [u64_add_toNat_noWrap (by rw [hCTD]; have : (72 : UInt64).toNat = 72 := rfl; omega), hCTD]; rfl
        rw [← hU32V _ (by rw [h72]; omega) (by rw [h72]; omega)]
        exact hDel
    have ⟨hCTOwnX, hFVOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg creatorTok mint feeVaultTok creator cf dec a10 sX
      hCpiV (by omega) hSpHiV hTokLo (by omega) hCTLo (by omega) hMintLo (by omega) hFVLo (by omega) hCrLo (by omega) hTokKeyV
      (fun hne => by
        have hCT80 : (creatorTok + ABI.accDataLenOffset).toNat = creatorTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hFV80 : (feeVaultTok + ABI.accDataLenOffset).toNat = feeVaultTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [readU64_eq_of_memEqRange (s2 := s) (by rw [hCT80]; omega) (fun x hx => hMemV x (by unfold inSpan at hx; rw [hCT80] at hx; omega)),
            readU64_eq_of_memEqRange (s2 := s) (by rw [hFV80]; omega) (fun x hx => hMemV x (by unfold inSpan at hx; rw [hFV80] at hx; omega))]
        exact (((hWf n dex ix progId hP0).2 creatorTok feeVaultTok hRCT hRFV ndCT ndFV hne).2).elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 10240) h)) (fun h => Or.inr (Nat.le_trans (Nat.le_add_right _ 10240) h))) hXfer
    have hPostOwnOf : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hAO := hOOf a (by omega)
      apply readPubkey_eq_of_memEqRange (by rw [hAO]; omega)
      intro x hx; unfold inSpan at hx; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by rw [hAO] at hx; omega
      apply hSufM x hxLo
      intro hIn; rcases hIn with hD | hM
      · unfold inSpanNat at hD
        have h136 : (AccountView.dataPtr dex + DexOff.nextMarketId).toNat = dex.toNat + 88 + 136 := by
          rw [u64_add_toNat_noWrap (by rw [hDOf dex (by omega)]; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hDOf dex (by omega)]; rfl
        rw [h136] at hD; rw [hAO, h32] at hx
        by_cases heq : a = dex
        · subst heq; omega
        · have hDisj := ((hWf n dex ix progId hP0).2 a dex ha hRDex nda ndDex heq).2; rw [hDexLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
      · unfold inSpanNat at hM; rw [hDOf mkt (by omega)] at hM; rw [hAO, h32] at hx
        by_cases heq : a = mkt
        · subst heq; omega
        · have hDisj := ((hWf n dex ix progId hP0).2 a mkt ha hRMkt nda ndMkt heq).2; rw [hMktLen] at hDisj; rcases hDisj with h1 | h2 <;> omega
    refine ⟨n, dex, mkt, creator, creatorTok, feeVaultTok, ix, progId, cf, hP0,
      hRDex, hRMkt, hRCr, hRCT, hRFV, ndDex, ndMkt, ndCr, ndCT, ndFV, hMktMag0, hDexLen, hMktLen, hDexOwn, hMktOwn, hCrSig, hRew',
      fun h0 => absurd h0 hCfNe0, fun _ => ⟨hCTOwn, hFVOwn, (hPostOwnOf creatorTok hRCT ndCT).trans hCTOwnX, (hPostOwnOf feeVaultTok hRFV ndFV).trans hFVOwnX, hFVNeVpS, hAuth, ?_, ?_⟩⟩
    · intro x hxLo h1 h2 hNotCT hNotFV
      rw [hSufM x hxLo (fun h => h.elim h1 h2), hGen.2.2.2.2.2.2.2.1 x hxLo hNotCT hNotFV, hMemV x hxLo]
    · intro hFVNat hFVNeDex hFVNeMkt
      have hFVD := hDOf feeVaultTok (by omega)
      have h109 : (AccountView.dataPtr feeVaultTok + 109).toNat = feeVaultTok.toNat + 197 := by
        rw [u64_add_toNat_noWrap (by rw [hFVD]; have : (109 : UInt64).toNat = 109 := rfl; omega), hFVD]; rfl
      have hFVNatV : a10.readU32 (AccountView.dataPtr feeVaultTok + 109) = 0 := by
        rw [hU32V _ (by rw [h109]; omega) (by rw [h109]; omega)]; exact hFVNat
      have hNonAl : creatorTok ≠ feeVaultTok → LeanSVM.Verify.readPubkey a10 (AccountView.keyPtr creatorTok) ≠ LeanSVM.Verify.readPubkey a10 (AccountView.keyPtr feeVaultTok) ∧
          ((AccountView.dataPtr creatorTok).toNat + 129 ≤ (AccountView.dataPtr feeVaultTok).toNat + 64 ∨
           (AccountView.dataPtr feeVaultTok).toNat + 72 ≤ (AccountView.dataPtr creatorTok).toNat + 64) := fun hne => by
        have ⟨hK, hSp⟩ := nonAlias_of_wf hWf hP0 hRCT hRFV ndCT ndFV hne
        rw [hPkV _ (by rw [hKOf creatorTok (by omega)]; omega) (by rw [hKOf creatorTok (by omega)]; omega),
            hPkV _ (by rw [hKOf feeVaultTok (by omega)]; omega) (by rw [hKOf feeVaultTok (by omega)]; omega)]
        exact ⟨hK, hSp⟩
      have ⟨hBalLe, hFVM⟩ := hGen.2.2.2.2.2.2.2.2.2 hFVNatV hNonAl
      have hNotR2OfFV : ∀ x, inSpanNat feeVaultTok 253 x → ¬ R2 x := by
        intro x hx hIn; unfold inSpanNat at hx
        have hDisjD := ((hWf n dex ix progId hP0).2 feeVaultTok dex hRFV hRDex ndFV ndDex hFVNeDex).2
        have hDisjM := ((hWf n dex ix progId hP0).2 feeVaultTok mkt hRFV hRMkt ndFV ndMkt hFVNeMkt).2
        rw [hDexLen] at hDisjD; rw [hMktLen] at hDisjM
        rcases hIn with hD | hM
        · unfold inSpanNat at hD
          have h136 : DexOff.nextMarketId.toNat = 136 := rfl
          have h208 : DexOff.size.toNat = 208 := rfl
          rw [u64_add_toNat_noWrap (by omega)] at hD
          rcases hDisjD with h1 | h2 <;> omega
        · unfold inSpanNat at hM
          have h416 : MktOff.size.toNat = 416 := rfl
          rcases hDisjM with h1 | h2 <;> omega
      have hAmt64 : (AccountView.dataPtr feeVaultTok + UserSecurity.SPL_TOKEN_AMOUNT_OFF).toNat = feeVaultTok.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by rw [hFVD]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega), hFVD]; rfl
      have hBalS' : UserSecurity.splBalance s' feeVaultTok = UserSecurity.splBalance sX feeVaultTok := by
        unfold UserSecurity.splBalance
        have hEq := readU64_eq_of_memEqRange (s1 := s') (s2 := sX) (by rw [hAmt64]; omega) fun x hx => by
          have hxFV : inSpanNat feeVaultTok 253 x := by
            unfold inSpan at hx; unfold inSpanNat; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [hAmt64, h8] at hx; omega
          exact hSufM x (by unfold inSpanNat at hxFV; omega) (hNotR2OfFV x hxFV)
        exact congrArg UInt64.toNat hEq
      have hBalS : UserSecurity.splBalance a10 feeVaultTok = UserSecurity.splBalance s feeVaultTok := by
        unfold UserSecurity.splBalance
        exact congrArg UInt64.toNat (readU64_eq_of_memEqRange (by rw [hAmt64]; omega) fun x hx =>
          hMemV x (by unfold inSpan at hx; rw [hAmt64] at hx; omega))
      refine ⟨by rw [hBalS', ← hBalS]; exact hBalLe, fun x hxFV hNotAmt hDisjCT => ?_⟩
      rw [hSufM x (by unfold inSpanNat at hxFV; omega) (hNotR2OfFV x hxFV),
          hFVM x hxFV hNotAmt hDisjCT, hMemV x (by unfold inSpanNat at hxFV; omega)]
  · have hCf0 : cf = 0 := by
      have : ¬ (0 < cf.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      have h0 : (0 : UInt64).toNat = 0 := rfl
      exact UInt64.toNat_inj.mp (by omega)
    simp only [hPos, ↓reduceIte] at kC
    have ⟨hRew', hSufM⟩ := hSufCfs a10 (by omega) hSpHiV kC
    exact ⟨n, dex, mkt, creator, creatorTok, feeVaultTok, ix, progId, cf, hP0,
      hRDex, hRMkt, hRCr, hRCT, hRFV, ndDex, ndMkt, ndCr, ndCT, ndFV, hMktMag0, hDexLen, hMktLen, hDexOwn, hMktOwn, hCrSig, hRew',
      fun _ x hxLo h1 h2 => (hSufM x hxLo (fun h => h.elim h1 h2)).trans (hMemV x hxLo),
      fun hne => absurd hCf0 hne⟩

/-! ===========================================================================
    SECTION 3: OP 23 (`handleTradeWithMatcher`) REJECTION UNDER `defaultCpiHandler`
    =========================================================================== -/

/-- Helper: `prepMatcherOffersLoop` only writes `mktArr[0..64)` and `reqBuf[32..416)`, so
    `cpiHandler`, `stackSp`, `reqBuf[0]`, and `reqBuf[1]` are 100% preserved! -/
private theorem prepMatcherOffersLoop_hdr_preserved
    (ctxBuf mktArr reqBuf : Ptr)
    (hCtxNW : ctxBuf.toNat + 56 ≤ 2 ^ 64)
    (hArrNW : mktArr.toNat + 64 ≤ 2 ^ 64)
    (hReqNW : reqBuf.toNat + 416 ≤ 2 ^ 64)
    (hDisj1 : mktArr.toNat + 64 ≤ reqBuf.toNat ∨ reqBuf.toNat + 4 ≤ mktArr.toNat)
    (hDisj2 : mktArr.toNat + 64 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 56 ≤ mktArr.toNat)
    (hDisj3 : reqBuf.toNat + 416 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 56 ≤ reqBuf.toNat) :
    ∀ (steps : Nat) (curMkt i : UInt64) (st st' : SvmState) (res : Ptr),
      MAX_LEGS.toNat - i.toNat = steps →
      st.readU64 (ctxBuf + 24) = mktArr →
      st.readU64 (ctxBuf + 32) = reqBuf →
      Program.prepMatcherOffersLoop curMkt ctxBuf i st = .ok res st' →
      st'.cpiHandler = st.cpiHandler ∧
      st'.stackSp = st.stackSp ∧
      st'.mem reqBuf = st.mem reqBuf ∧
      st'.mem (reqBuf + 1) = st.mem (reqBuf + 1) := by
  intro steps
  induction steps with
  | zero =>
    intro curMkt i st st' res hSt _ _ hCall
    unfold Program.prepMatcherOffersLoop at hCall
    by_cases hlt : i < MAX_LEGS
    · exfalso; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · simp only [hlt, ↓reduceDIte] at hCall; cases hCall; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro curMkt i st st' res hSt hArrEq hReqEq hCall
    unfold Program.prepMatcherOffersLoop at hCall
    by_cases hlt : i < MAX_LEGS
    · simp only [hlt, ↓reduceDIte] at hCall
      have hiLt : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨k, s1, h1, k1⟩ := bind_ok_elim hCall; have ⟨_, hs1⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte] at k1
        obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
        obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, hs3⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
        obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, hs4⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
        obtain ⟨mA, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hmA, hs5⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
        obtain ⟨rB, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hrB, hs6⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
        have hmA' : mA = mktArr := by rw [hmA, hArrEq]
        have hrB' : rB = reqBuf := by rw [hrB, hReqEq]
        subst mA; subst rB
        obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := UserSecurity.rawLoadU8_ok_pure h7; subst s7
        obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := UserSecurity.require_ok_elim h8; subst s8
        obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := UserSecurity.requireWritable_ok_pure h9; subst s9
        obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
        obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨hs11, _⟩ := requireKeyEq_ok h11; subst s11
        obtain ⟨mid, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := UserSecurity.loadU64_ok_pure h12; subst s12
        obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12
        rw [hArrEq] at h13
        have hs13 : s13 = st := by
          have hPure : ∀ (m : Nat) (j : UInt64) (u : Unit) (st2 : SvmState),
              i.toNat - j.toNat = m → Program.checkDistinctMarketIdLoop mktArr mid j i st = .ok u st2 → st2 = st := by
            intro m; induction m with
            | zero =>
              intro j u st2 hm hc; unfold Program.checkDistinctMarketIdLoop at hc
              by_cases hji : j < i
              · exfalso; have := UInt64.lt_iff_toNat_lt.mp hji; omega
              · simp only [hji, ↓reduceDIte] at hc; cases hc; rfl
            | succ m' ihm =>
              intro j u st2 hm hc; unfold Program.checkDistinctMarketIdLoop at hc
              by_cases hji : j < i
              · simp only [hji, ↓reduceDIte] at hc
                have hjLt := UInt64.lt_iff_toNat_lt.mp hji
                obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim hc; have ⟨_, hsa1⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
                obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
                obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := UserSecurity.require_ok_elim ha3; subst a3
                have hj1 : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
                exact ihm (j + 1) u st2 (by rw [hj1]; omega) ka3
              · simp only [hji, ↓reduceDIte] at hc; cases hc; rfl
          exact hPure (i.toNat - 0) 0 _ s13 rfl h13
        subst s13
        rw [hArrEq, hReqEq] at k13
        obtain ⟨_, w0, hw0, k14⟩ := bind_ok_elim k13; rw [storeU64_ok_iff] at hw0; subst w0
        obtain ⟨vSt, a1, ha1, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU8_ok_pure ha1; subst a1
        obtain ⟨vDef, a2, ha2, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU8_ok_pure ha2; subst a2
        obtain ⟨vMk, a3, ha3, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
        obtain ⟨vStal, a4, ha4, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha4; subst a4
        obtain ⟨_, a5, ha5, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha5; subst a5
        obtain ⟨vRamp, a6, ha6, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha6; subst a6
        obtain ⟨vSlot, a7, ha7, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha7; subst a7
        obtain ⟨vAdlL, a8, ha8, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha8; subst a8
        obtain ⟨vAdlS, a9, ha9, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha9; subst a9
        obtain ⟨_, w1, hw1, k14⟩ := bind_ok_elim k14; rw [storeU8_ok_iff] at hw1; subst w1
        obtain ⟨_, w2, hw2, k14⟩ := bind_ok_elim k14; rw [storeU8_ok_iff] at hw2; subst w2
        obtain ⟨_, w3, hw3, k14⟩ := bind_ok_elim k14; rw [storeU8_ok_iff] at hw3; subst w3
        obtain ⟨_, w4, hw4, k14⟩ := bind_ok_elim k14; rw [storeU64_ok_iff] at hw4; subst w4
        obtain ⟨_, w5, hw5, k14⟩ := bind_ok_elim k14; rw [storeU64_ok_iff] at hw5; subst w5
        obtain ⟨_, w6, hw6, k14⟩ := bind_ok_elim k14; rw [storeU64_ok_iff] at hw6; subst w6
        obtain ⟨vFee, a10, ha10, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha10; subst a10
        obtain ⟨_, w7, hw7, k14⟩ := bind_ok_elim k14; rw [storeU64_ok_iff] at hw7; subst w7
        obtain ⟨vMax, a11, ha11, k14⟩ := bind_ok_elim k14; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha11; subst a11
        obtain ⟨_, w8, hw8, k14⟩ := bind_ok_elim k14; rw [storeU64_ok_iff] at hw8; subst w8
        obtain ⟨nxt, sNxt, hNxt, kRec⟩ := bind_ok_elim k14
        have hsNxt := UserSecurity.nextCursor_ok_pure hNxt; subst sNxt
        -- Every single write `w0..w8` is inside `mktArr[0..64)` or `reqBuf[32..416)`, so disjoint from `reqBuf[0..4)` and `ctxBuf[0..56)`!
        have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hArrI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
        have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hR32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
          rw [u64_add_toNat_noWrap (by rw [hR32, hi48]; omega), hR32, hi48]
        have hWriteOutAll : ∀ (u0 u1 u2 : UInt8) (u3 u4 u5 u6 u7 : UInt64) (x : UInt64),
            ¬ inSpanNat mktArr 64 x → ¬ inSpanNat (reqBuf + 32) 384 x →
            (((((((((st.writeU64 (mktArr + i * 8) curMkt).writeU8 (reqBuf + 32 + i * 48 + 0) u0).writeU8
              (reqBuf + 32 + i * 48 + 1) u1).writeU8 (reqBuf + 32 + i * 48 + 2) u2).writeU64
              (reqBuf + 32 + i * 48 + 8) u3).writeU64 (reqBuf + 32 + i * 48 + 16) u4).writeU64
              (reqBuf + 32 + i * 48 + 24) u5).writeU64 (reqBuf + 32 + i * 48 + 32) u6).writeU64
              (reqBuf + 32 + i * 48 + 40) u7).mem x = st.mem x := by
          intro u0 u1 u2 u3 u4 u5 u6 u7 x hNA hNR
          have hOutR : ∀ (off sz : UInt64), 0 < sz.toNat → off.toNat + sz.toNat ≤ 48 →
              (reqBuf + 32 + i * 48 + off).toNat + sz.toNat ≤ 2 ^ 64 ∧ ¬ inSpanNat (reqBuf + 32 + i * 48 + off) sz.toNat x := by
            intro off sz hszPos hfit
            have ho := u64_add_toNat_noWrap (a := reqBuf + 32 + i * 48) (b := off) (by rw [hROff]; omega)
            refine ⟨by rw [ho, hROff]; omega, fun hin => hNR ?_⟩
            unfold inSpanNat at hin ⊢; rw [ho, hROff] at hin; rw [hR32]; omega
          have hW64 := fun (s0 : SvmState) (off v : UInt64) (hf : off.toNat + 8 ≤ 48) =>
            let ⟨h1, h2⟩ := hOutR off 8 (by decide) hf; writeU64_mem_out s0 (reqBuf + 32 + i * 48 + off) x v h1 h2
          have hW8 := fun (s0 : SvmState) (off : UInt64) (v : UInt8) (hf : off.toNat + 1 ≤ 48) =>
            let ⟨_, h2⟩ := hOutR off 1 (by decide) hf
            writeU8_mem_ne s0 (reqBuf + 32 + i * 48 + off) x v (fun heq => h2 (by unfold inSpanNat; rw [heq]; have : (1 : UInt64).toNat = 1 := rfl; omega))
          rw [hW64 _ 40 _ (by decide), hW64 _ 32 _ (by decide), hW64 _ 24 _ (by decide),
              hW64 _ 16 _ (by decide), hW64 _ 8 _ (by decide),
              hW8 _ 2 _ (by decide), hW8 _ 1 _ (by decide), hW8 _ 0 _ (by decide)]
          exact writeU64_mem_out st (mktArr + i * 8) x curMkt (by rw [hArrI]; omega)
            (fun hin => hNA (by unfold inSpanNat at hin ⊢; rw [hArrI] at hin; omega))
        have hCtxPres : ∀ off : UInt64, off.toNat + 8 ≤ 56 →
            ∀ x, inSpanNat (ctxBuf + off) 8 x → ¬ inSpanNat mktArr 64 x ∧ ¬ inSpanNat (reqBuf + 32) 384 x := by
          intro off hoff x hx; unfold inSpanNat at hx ⊢
          have ho := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
          rw [ho] at hx; rw [hR32]
          exact ⟨by rcases hDisj2 with h1 | h2 <;> omega, by rcases hDisj3 with h1 | h2 <;> omega⟩
        have hReq0Out : ¬ inSpanNat mktArr 64 reqBuf ∧ ¬ inSpanNat (reqBuf + 32) 384 reqBuf := by
          unfold inSpanNat; rw [hR32]; exact ⟨by rcases hDisj1 with h1 | h2 <;> omega, by omega⟩
        have hReq1Out : ¬ inSpanNat mktArr 64 (reqBuf + 1) ∧ ¬ inSpanNat (reqBuf + 32) 384 (reqBuf + 1) := by
          have h1 := u64_add_toNat_noWrap (a := reqBuf) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
          unfold inSpanNat; rw [h1, hR32]; have : (1 : UInt64).toNat = 1 := rfl
          exact ⟨by rcases hDisj1 with ha | hb <;> omega, by omega⟩
        have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have hRec := ih nxt (i + 1) _ st' res (by have : MAX_LEGS.toNat = 8 := rfl; rw [hi1]; omega)
          (by rw [readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
                fun x hx => hWriteOutAll _ _ _ _ _ _ _ _ x (hCtxPres 24 (by decide) x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).1 (hCtxPres 24 (by decide) x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).2]; exact hArrEq)
          (by rw [readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
                fun x hx => hWriteOutAll _ _ _ _ _ _ _ _ x (hCtxPres 32 (by decide) x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).1 (hCtxPres 32 (by decide) x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)).2]; exact hReqEq)
          kRec
        refine ⟨hRec.1, hRec.2.1, ?_, ?_⟩
        · rw [hRec.2.2.1]; exact hWriteOutAll _ _ _ _ _ _ _ _ reqBuf hReq0Out.1 hReq0Out.2
        · rw [hRec.2.2.2]; exact hWriteOutAll _ _ _ _ _ _ _ _ (reqBuf + 1) hReq1Out.1 hReq1Out.2
      · simp only [hik, ↓reduceIte] at k1; cases k1; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [hlt, ↓reduceDIte] at hCall; cases hCall; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **OP 23 (`handleTradeWithMatcher`) REJECTION UNDER `defaultCpiHandler`**:
    Because `handleTradeWithMatcher` writes `reqBuf[0] = 2` and `reqBuf[1] = k8 ≥ 1`,
    `defaultCpiHandler` rejects `cpiCallMatcher` unconditionally (`defaultCpi_cpiCallMatcher_fails_of_op23`)! -/
theorem op23_defaultCpi_fails
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.handleTradeWithMatcher input s = .ok () s') : False := by
  unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨k8, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hkB, hs3⟩ := UserSecurity.require_ok_elim h3; subst s3
  have hk8Ne0 : k8 ≠ 0 := by
    have ⟨hkGe1, _⟩ := Bool.and_eq_true _ _ |>.mp hkB
    have hGe1 : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hkGe1)
    intro hz; subst hz; exact absurd hGe1 (by decide)
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.nextCursor_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := perc_requireNonDup_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := UserSecurity.requireSigner_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.requireWritable_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.requireWritable_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.requireWritable_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.requireWritable_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyNe_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyEq_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyEq_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyEq_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have hs := UserSecurity.pubkeyIsZero_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyEq_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3
  have hsEx : a = s := by unfold AccountView.isExecutable at ha; obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ha; have ⟨_, hsb1⟩ := UserSecurity.loadU8_ok_pure hb1; subst b1; cases kb1; rfl
  subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyNe_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨hs, _⟩ := requireKeyEq_ok ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha; subst a
  obtain ⟨curSlot, sClk, hClk, k3⟩ := bind_ok_elim k3
  have ⟨hClkCpi, _, hClkLe, hClkDr, _⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  have hAl64 : ((64 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 64 := by decide
  have hAl416 : ((416 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 416 := by decide
  have hAl56 : ((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  obtain ⟨mktArr, sM, hM, k3⟩ := bind_ok_elim k3; unfold stackAlloc rawStackAlloc at hM; rw [hAl64] at hM; cases hM
  obtain ⟨reqBuf, sR, hR, k3⟩ := bind_ok_elim k3; unfold stackAlloc rawStackAlloc at hR; rw [hAl416] at hR; cases hR
  obtain ⟨ctxBuf, sC, hC, k3⟩ := bind_ok_elim k3; unfold stackAlloc rawStackAlloc at hC; rw [hAl56] at hC; cases hC
  have hSpClkLo : 2000 ≤ sClk.stackSp.toNat := by omega
  have hSpClkHi : sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hClkLe hSpHi
  have hSub64 : (sClk.stackSp - 64).toNat = sClk.stackSp.toNat - 64 := u64_sub_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hSub416 : (sClk.stackSp - 64 - 416).toNat = sClk.stackSp.toNat - 480 := by
    rw [u64_sub_toNat_noWrap (by rw [hSub64]; have : (416 : UInt64).toNat = 416 := rfl; omega), hSub64]; have : (416 : UInt64).toNat = 416 := rfl; omega
  have hSub56 : (sClk.stackSp - 64 - 416 - 56).toNat = sClk.stackSp.toNat - 536 := by
    rw [u64_sub_toNat_noWrap (by rw [hSub416]; have : (56 : UInt64).toNat = 56 := rfl; omega), hSub416]; have : (56 : UInt64).toNat = 56 := rfl; omega
  have hSM : STACK_MEM_HI.toNat + 1024 < 2 ^ 64 := by decide
  obtain ⟨_, w0, hw0, k3⟩ := bind_ok_elim k3; rw [storeU8_ok_iff] at hw0; subst w0
  obtain ⟨_, w1, hw1, k3⟩ := bind_ok_elim k3; rw [storeU8_ok_iff] at hw1; subst w1
  obtain ⟨_, a, ha, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.loadU64_ok_pure ha; subst a
  obtain ⟨_, w2, hw2, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw2; subst w2
  obtain ⟨_, w3, hw3, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw3; subst w3
  obtain ⟨_, w4, hw4, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw4; subst w4
  obtain ⟨_, w5, hw5, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw5; subst w5
  obtain ⟨_, w6, hw6, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw6; subst w6
  obtain ⟨_, w7, hw7, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw7; subst w7
  obtain ⟨_, w8, hw8, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw8
  obtain ⟨_, w9, hw9, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw9
  obtain ⟨_, w10, hw10, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw10
  obtain ⟨_, w11, hw11, k3⟩ := bind_ok_elim k3; rw [storeU64_ok_iff] at hw11
  obtain ⟨afterMkts, sLoop, hLoop, k3⟩ := bind_ok_elim k3
  let rB := sClk.stackSp - 64 - 416
  let cB := sClk.stackSp - 64 - 416 - 56
  let mA := sClk.stackSp - 64
  have hrB : rB.toNat = sClk.stackSp.toNat - 480 := hSub416
  have hcB : cB.toNat = sClk.stackSp.toNat - 536 := hSub56
  have hmA : mA.toNat = sClk.stackSp.toNat - 64 := hSub64
  have hWO : ∀ (st0 : SvmState) (b off v x : UInt64),
      b.toNat + off.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat < b.toNat + off.toNat ∨ b.toNat + off.toNat + 8 ≤ x.toNat) →
      (st0.writeU64 (b + off) v).mem x = st0.mem x := by
    intro st0 b off v x hnw hout
    have hbo := u64_add_toNat_noWrap (a := b) (b := off) (by omega)
    exact writeU64_mem_out st0 (b + off) x v (by rw [hbo]; omega) (fun hin => by unfold inSpanNat at hin; rw [hbo] at hin; omega)
  have hC24 : w11.readU64 (cB + 24) = mA := by
    have h24 : (cB + 24).toNat = cB.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
    rw [readU64_eq_of_memEqRange (s2 := w8) (by rw [h24]; omega) fun x hx => by
      unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h24, h8] at hx
      rw [hw11, hw10, hw9]
      rw [hWO _ cB 48 _ x (by have : (48 : UInt64).toNat = 48 := rfl; omega) (by have : (48 : UInt64).toNat = 48 := rfl; omega),
          hWO _ cB 40 _ x (by have : (40 : UInt64).toNat = 40 := rfl; omega) (by have : (40 : UInt64).toNat = 40 := rfl; omega),
          hWO _ cB 32 _ x (by have : (32 : UInt64).toNat = 32 := rfl; omega) (by have : (32 : UInt64).toNat = 32 := rfl; omega)]]
    rw [hw8]; exact readU64_writeU64_same' _ _ _
  have hC32 : w11.readU64 (cB + 32) = rB := by
    have h32 : (cB + 32).toNat = cB.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
    rw [readU64_eq_of_memEqRange (s2 := w9) (by rw [h32]; omega) fun x hx => by
      unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h32, h8] at hx
      rw [hw11, hw10]
      rw [hWO _ cB 48 _ x (by have : (48 : UInt64).toNat = 48 := rfl; omega) (by have : (48 : UInt64).toNat = 48 := rfl; omega),
          hWO _ cB 40 _ x (by have : (40 : UInt64).toNat = 40 := rfl; omega) (by have : (40 : UInt64).toNat = 40 := rfl; omega)]]
    rw [hw9]; exact readU64_writeU64_same' _ _ _
  have hLoopPres := prepMatcherOffersLoop_hdr_preserved cB mA rB (by omega) (by omega) (by omega)
    (by right; omega) (by right; omega) (by right; omega) 8 _ 0 w11 sLoop afterMkts (by decide) hC24 hC32 hLoop
  have hB0 : sLoop.mem rB = 2 := by
    rw [hLoopPres.2.2.1, hw11, hw10, hw9, hw8]
    rw [hWO _ cB 48 _ rB (by have : (48 : UInt64).toNat = 48 := rfl; omega) (by have : (48 : UInt64).toNat = 48 := rfl; omega),
        hWO _ cB 40 _ rB (by have : (40 : UInt64).toNat = 40 := rfl; omega) (by have : (40 : UInt64).toNat = 40 := rfl; omega),
        hWO _ cB 32 _ rB (by have : (32 : UInt64).toNat = 32 := rfl; omega) (by have : (32 : UInt64).toNat = 32 := rfl; omega),
        hWO _ cB 24 _ rB (by have : (24 : UInt64).toNat = 24 := rfl; omega) (by have : (24 : UInt64).toNat = 24 := rfl; omega),
        hWO _ cB 16 _ rB (by have : (16 : UInt64).toNat = 16 := rfl; omega) (by have : (16 : UInt64).toNat = 16 := rfl; omega),
        hWO _ cB 8 _ rB (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega),
        hWO _ cB 0 _ rB (by have : (0 : UInt64).toNat = 0 := rfl; omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega),
        hWO _ rB 24 _ rB (by have : (24 : UInt64).toNat = 24 := rfl; omega) (by have : (24 : UInt64).toNat = 24 := rfl; omega),
        hWO _ rB 16 _ rB (by have : (16 : UInt64).toNat = 16 := rfl; omega) (by have : (16 : UInt64).toNat = 16 := rfl; omega),
        hWO _ rB 8 _ rB (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
    have hNe1 : rB ≠ rB + 1 := fun heq => by
      have h1 := u64_add_toNat_noWrap (a := rB) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
      have := congrArg UInt64.toNat heq; rw [h1] at this; have : (1 : UInt64).toNat = 1 := rfl; omega
    rw [writeU8_mem_ne _ (rB + 1) rB k8 hNe1, u64_add_0]
    unfold SvmState.writeU8; dsimp only [rB]; simp only [beq_self_eq_true, ↓reduceIte]
  have hB1 : sLoop.mem (rB + 1) ≠ 0 := by
    have h1 := u64_add_toNat_noWrap (a := rB) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    have hEqK : sLoop.mem (rB + 1) = k8 := by
      rw [hLoopPres.2.2.2, hw11, hw10, hw9, hw8]
      rw [hWO _ cB 48 _ (rB + 1) (by have : (48 : UInt64).toNat = 48 := rfl; omega) (by rw [h1]; have : (48 : UInt64).toNat = 48 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 40 _ (rB + 1) (by have : (40 : UInt64).toNat = 40 := rfl; omega) (by rw [h1]; have : (40 : UInt64).toNat = 40 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 32 _ (rB + 1) (by have : (32 : UInt64).toNat = 32 := rfl; omega) (by rw [h1]; have : (32 : UInt64).toNat = 32 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 24 _ (rB + 1) (by have : (24 : UInt64).toNat = 24 := rfl; omega) (by rw [h1]; have : (24 : UInt64).toNat = 24 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 16 _ (rB + 1) (by have : (16 : UInt64).toNat = 16 := rfl; omega) (by rw [h1]; have : (16 : UInt64).toNat = 16 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 8 _ (rB + 1) (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ cB 0 _ (rB + 1) (by have : (0 : UInt64).toNat = 0 := rfl; omega) (by rw [h1]; have : (0 : UInt64).toNat = 0 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ rB 24 _ (rB + 1) (by have : (24 : UInt64).toNat = 24 := rfl; omega) (by rw [h1]; have : (24 : UInt64).toNat = 24 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ rB 16 _ (rB + 1) (by have : (16 : UInt64).toNat = 16 := rfl; omega) (by rw [h1]; have : (16 : UInt64).toNat = 16 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega),
          hWO _ rB 8 _ (rB + 1) (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)]
      unfold SvmState.writeU8; dsimp only [rB]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [hEqK]; exact hk8Ne0
  have hCpiLoop : sLoop.cpiHandler = defaultCpiHandler := by
    rw [hLoopPres.1, hw11, hw10, hw9, hw8]; exact hClkCpi.trans hCpi
  have hSpLoop : sLoop.stackSp = cB := by
    rw [hLoopPres.2.1, hw11, hw10, hw9, hw8]; rfl
  have hReqDisj : ∀ x, inSpanNat (sLoop.stackSp - 256) 256 x → ¬ inSpanNat rB 4 x := by
    intro x h1 h2; unfold inSpanNat at h1 h2
    have hS256 : (sLoop.stackSp - 256).toNat = sLoop.stackSp.toNat - 256 :=
      u64_sub_toNat_noWrap (by rw [hSpLoop]; have : (256 : UInt64).toNat = 256 := rfl; omega)
    rw [hS256, hSpLoop] at h1; omega
  by_cases hn7 : n >= 7 + k8.toUInt64
  · simp only [hn7, ↓reduceIte] at k3
    obtain ⟨_, a1, ha1, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.rawLoadU8_ok_pure ha1; subst a1
    obtain ⟨_, a2, ha2, k3⟩ := bind_ok_elim k3; have ⟨_, hs⟩ := UserSecurity.require_ok_elim ha2; subst a2
    obtain ⟨_, sAfter, hMatcher, _⟩ := bind_ok_elim k3
    exact defaultCpi_cpiCallMatcher_fails_of_op23 _ _ _ _ rB _ sLoop sAfter
      hCpiLoop (by rw [hSpLoop]; omega) (by rw [hSpLoop]; omega) hReqDisj (by omega) hB0 hB1 hMatcher
  · simp only [hn7, ↓reduceIte] at k3
    obtain ⟨_, sAfter, hMatcher, _⟩ := bind_ok_elim k3
    exact defaultCpi_cpiCallMatcher_fails_of_op23 _ _ _ _ rB _ sLoop sAfter
      hCpiLoop (by rw [hSpLoop]; omega) (by rw [hSpLoop]; omega) hReqDisj (by omega) hB0 hB1 hMatcher

end Percolator.Verify.ChainOpFrames

