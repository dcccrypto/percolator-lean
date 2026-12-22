/-
  Percolator.Insurance.Proofs.InsuranceFrameKit
  Reusable `ReadOnly` & `MemOnlyIn` combinators for peeling `InsuranceModule` handlers and
  lifting `SlotFrameInv` / `SlotPostInv` over non-`{pool, receipt}` accounts into `commitTx`.
-/
import Percolator.Insurance.Proofs.InsuranceOpFrames

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### Section 0: Shared Byte-Level `memReadPubkey` Equality Helper -/

theorem memReadPubkey_eq_of_mem_bytes {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 32 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    memReadPubkey s1.mem p = memReadPubkey s2.mem p := by
  have hW (o : Nat) (ho : o + 8 ≤ 32) :
      memReadU64 s1.mem (p + UInt64.ofNat o) = memReadU64 s2.mem (p + UInt64.ofNat o) := by
    rw [memReadU64_eq_readU64 (s := s1), memReadU64_eq_readU64 (s := s2)]
    refine readU64_eq_of_mem_eq fun j hj => ?_
    have hA : p + UInt64.ofNat o + UInt64.ofNat j = p + UInt64.ofNat (o + j) := by
      rw [UInt64.add_assoc, UInt64.ofNat_add]
    rw [hA]
    exact h (o + j) (by omega)
  have h0 : memReadU64 s1.mem p = memReadU64 s2.mem p := by
    have h' := hW 0 (by omega)
    change memReadU64 s1.mem (p + 0) = memReadU64 s2.mem (p + 0) at h'
    rwa [UInt64.add_zero] at h'
  have h8 : memReadU64 s1.mem (p + 8) = memReadU64 s2.mem (p + 8) := hW 8 (by omega)
  have h16 : memReadU64 s1.mem (p + 16) = memReadU64 s2.mem (p + 16) := hW 16 (by omega)
  have h24 : memReadU64 s1.mem (p + 24) = memReadU64 s2.mem (p + 24) := hW 24 (by omega)
  unfold memReadPubkey
  simp only [h0, h8, h16, h24]

/-! ### Section 1: Generic `ReadOnly` Combinators -/

def ReadOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t = s

theorem ro_peel {α β : Type} {f : SolanaM α} {g : α → SolanaM β} {s t : SvmState} {b : β}
    (hRO : ReadOnly f) (h : (f >>= g) s = .ok b t) :
    ∃ a, f s = .ok a s ∧ g a s = .ok b t := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have hs1 := hRO s a s1 h1
  subst hs1
  exact ⟨a, h1, h2⟩

theorem ro_pure {α : Type} (a : α) : ReadOnly (Pure.pure a : SolanaM α) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ReadOnly m) (hf : ∀ a, ReadOnly (f a)) : ReadOnly (m >>= f) := by
  intro s b t h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have hs1 := hm s a s1 h1
  rw [hs1] at h2
  exact hf a s b t h2

theorem ro_require (cond : Bool) (e : UInt64) : ReadOnly (SolanaM.require cond e) := by
  intro s _ t h
  cases cond
  · cases h
  · exact (SvmStep.ok.inj h).2.symm

theorem ro_cond {α : Type} (b : Bool) {m1 m2 : SolanaM α}
    (h1 : b = true → ReadOnly m1) (h2 : b = false → ReadOnly m2) :
    ReadOnly (if b then m1 else m2) := by
  cases b
  · exact h2 rfl
  · exact h1 rfl

theorem ro_ite {α : Type} (p : Prop) [Decidable p] {m1 m2 : SolanaM α}
    (h1 : p → ReadOnly m1) (h2 : ¬ p → ReadOnly m2) :
    ReadOnly (if p then m1 else m2) := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact h1 hp
  · rw [ite_eq_right hp]
    exact h2 hp

theorem ro_rawLoadU8 (p : Ptr) : ReadOnly (rawLoadU8 p) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_rawLoadU64 (p : Ptr) : ReadOnly (rawLoadU64 p) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_loadU8 (p o : Ptr) : ReadOnly (loadU8 p o) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_loadU32 (p o : Ptr) : ReadOnly (loadU32 p o) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_loadU64 (p o : Ptr) : ReadOnly (loadU64 p o) := by
  intro s _ t h
  exact (SvmStep.ok.inj h).2.symm

theorem ro_isSigner (a : AccountView) : ReadOnly (AccountView.isSigner a) :=
  ro_bind (ro_rawLoadU8 _) fun _ => ro_pure _

theorem ro_isWritable (a : AccountView) : ReadOnly (AccountView.isWritable a) :=
  ro_bind (ro_rawLoadU8 _) fun _ => ro_pure _

theorem ro_dataLen (a : AccountView) : ReadOnly (AccountView.dataLen a) :=
  ro_rawLoadU64 _

theorem ro_lamports (a : AccountView) : ReadOnly (AccountView.lamports a) :=
  ro_rawLoadU64 _

theorem ro_requireNonDup (a : AccountView) (e : UInt64) :
    ReadOnly (AccountView.requireNonDup a e) :=
  ro_bind (ro_rawLoadU8 _) fun _ => ro_require _ _

theorem ro_nextCursor (a : AccountView) : ReadOnly (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  exact ro_bind (ro_rawLoadU8 _) fun _ =>
    ro_cond _ (fun _ => ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _) (fun _ => ro_pure _)

theorem ro_skipAccounts (p : Ptr) (n : UInt64) : ReadOnly (Input.skipAccounts p n) := by
  suffices ∀ k : Nat, ∀ (r : UInt64) (q : Ptr), r.toNat = k →
      ReadOnly (Input.skipAccounts q r) from
    this n.toNat n p rfl
  intro k
  induction k with
  | zero =>
    intro r q hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact ro_pure _
  | succ k ih =>
    intro r q hr
    have hrNe : r ≠ 0 := fun h0 => by
      subst h0
      cases hr
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    rw [Input.skipAccounts.eq_def]
    simp only [hrNe, ↓reduceDIte]
    exact ro_bind (ro_nextCursor q) fun nxt => ih (r - 1) nxt hSub

theorem ro_parseIxOnly (input : Ptr) : ReadOnly (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly Input.numAccounts
  exact ro_bind (ro_rawLoadU64 _) fun _ =>
    ro_bind (ro_skipAccounts _ _) fun _ =>
    ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _

theorem ro_parse7 (input : Ptr) : ReadOnly (Input.parse7 input) := by
  unfold Input.parse7 Input.numAccounts
  exact ro_bind (ro_rawLoadU64 _) fun _ =>
    ro_bind (ro_require _ _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_nextCursor _) fun _ =>
    ro_bind (ro_skipAccounts _ _) fun _ =>
    ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _

theorem ro_parseStrict7 (input err : UInt64) : ReadOnly (Input.parseStrict7 input err) := by
  unfold Input.parseStrict7
  exact ro_bind (ro_parse7 input) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ =>
    ro_bind (ro_requireNonDup _ _) fun _ => ro_pure _

theorem ro_pubkeyEq (a b : Ptr) : ReadOnly (pubkeyEq a b) := by
  unfold pubkeyEq
  exact ro_bind (ro_rawLoadU64 _) fun _ => ro_bind (ro_rawLoadU64 _) fun _ =>
    ro_cond _ (fun _ => ro_pure _) fun _ =>
    ro_bind (ro_rawLoadU64 _) fun _ => ro_bind (ro_rawLoadU64 _) fun _ =>
    ro_cond _ (fun _ => ro_pure _) fun _ =>
    ro_bind (ro_rawLoadU64 _) fun _ => ro_bind (ro_rawLoadU64 _) fun _ =>
    ro_cond _ (fun _ => ro_pure _) fun _ =>
    ro_bind (ro_rawLoadU64 _) fun _ => ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _

theorem ro_checkedAdd64 (a b : UInt64) : ReadOnly (checkedAdd64 a b) :=
  ro_bind (ro_require _ _) fun _ => ro_pure _

theorem ro_mulDiv64 (a b d : UInt64) : ReadOnly (LeanSVM.Math.mulDiv64 a b d) := by
  intro s r t h
  rw [LeanSVM.Math.mulDiv64_eval] at h
  split at h
  · exact (SvmStep.ok.inj h).2.symm
  · cases h

theorem ro_checkSystemProg (a : AccountView) : ReadOnly (checkSystemProg a) := by
  unfold checkSystemProg
  exact ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ =>
    ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ => ro_require _ _

theorem ro_checkInsPool (p : AccountView) (pid : Ptr) : ReadOnly (checkInsPool p pid) := by
  unfold checkInsPool
  exact ro_bind (ro_pubkeyEq _ _) fun _ => ro_bind (ro_require _ _) fun _ =>
    ro_bind (ro_dataLen _) fun _ => ro_bind (ro_require _ _) fun _ =>
    ro_bind (ro_loadU32 _ _) fun _ => ro_require _ _

theorem ro_keyIsSplToken (k : Ptr) : ReadOnly (LeanSVM.Token2022.keyIsSplToken k) := by
  unfold LeanSVM.Token2022.keyIsSplToken
  exact ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ =>
    ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ => ro_pure _

theorem ro_keyIsToken2022 (k : Ptr) : ReadOnly (LeanSVM.Token2022.keyIsToken2022 k) := by
  unfold LeanSVM.Token2022.keyIsToken2022
  exact ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ =>
    ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ => ro_pure _

theorem ro_checkTokenOr2022 (a : AccountView) (e : UInt64) :
    ReadOnly (LeanSVM.Token2022.checkTokenOr2022ProgWithErr a e) := by
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  exact ro_bind (ro_keyIsSplToken _) fun _ =>
    ro_bind (ro_keyIsToken2022 _) fun _ => ro_require _ _

theorem ro_requireMarketId (pData mData : Ptr) : ReadOnly (requireMarketId pData mData) := by
  unfold requireMarketId
  exact ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ => ro_require _ _

theorem ro_depositNav (kind : UInt8) (mData : Ptr) : ReadOnly (depositNav kind mData) := by
  unfold depositNav
  exact ro_cond _
    (fun _ => ro_bind (ro_loadU64 _ _) fun _ => ro_bind (ro_loadU64 _ _) fun _ =>
      ro_bind (ro_require _ _) fun _ => ro_pure _)
    (fun _ => ro_loadU64 _ _)

theorem ro_depositMintShares (kind : UInt8) (mData a t n : UInt64) :
    ReadOnly (depositMintShares kind mData a t n) :=
  ro_mulDiv64 a t n

theorem ro_peekPoolKind (input : Ptr) : ReadOnly (peekPoolKind input) := by
  unfold peekPoolKind
  exact ro_bind (ro_parseIxOnly _) fun _ =>
    ro_bind (ro_dataLen _) fun _ =>
    ro_cond _ (fun _ => ro_loadU8 _ _) (fun _ => ro_pure _)

theorem ro_scalar {β : Type} (sc : Query.Scalar β) : ReadOnly sc.run := by
  intro s a t h
  rw [sc.valid] at h
  cases hEv : sc.eval with
  | error e =>
    rw [hEv] at h
    cases h
  | ok b =>
    rw [hEv] at h
    exact (SvmStep.ok.inj h).2.symm

theorem ro_qBind {ι : Type} {l : Nat} {α β : Type}
    {q : Query ι l α} {f : α → Query ι l β} {cur : Query.Cursor ι}
    (hq : ReadOnly (q.run cur)) (hf : ∀ a, ReadOnly ((f a).run cur)) :
    ReadOnly ((Query.bind q f).run cur) :=
  ro_bind hq hf

theorem ro_withdrawQuery (kind : UInt8) (cur : Query.Cursor WithdrawPos) :
    ReadOnly ((withdrawQuery kind).run cur) := by
  unfold withdrawQuery
  refine ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_isSigner _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_checkInsPool _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_dataLen _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_loadU32 _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_pure _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_cond _ (fun _ => ro_loadU64 _ _) (fun _ => ro_pure _)) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_require _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU64 _ _) fun _ =>
    ro_qBind (ro_loadU8 _ _) fun _ =>
    ro_qBind (ro_pubkeyEq _ _) fun _ =>
    ro_qBind (ro_dataLen _) fun _ =>
    ro_qBind (ro_cond _
      (fun _ => ro_qBind (ro_loadU32 _ _) fun _ =>
        ro_qBind (ro_loadU64 _ _) fun _ =>
        ro_qBind (ro_loadU64 _ _) fun _ =>
        ro_cond _ (fun _ => ro_loadU64 _ _) (fun _ => ro_pure _))
      (fun _ => ro_pure _)) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_isWritable _) fun _ =>
    ro_qBind (ro_bind (ro_keyIsSplToken _) fun _ =>
      ro_bind (ro_keyIsToken2022 _) fun _ => ro_pure _) fun _ =>
    ro_pure _

/-! ### Section 2: `MemOnlyIn` Combinators -/

/-- `MemOnlyIn P s t`: `t` keeps `s`'s CPI metadata and modifies memory ONLY inside `P`. -/
structure MemOnlyIn (P : Ptr → Prop) (s t : SvmState) : Prop where
  direct : t.linkedCalleeProgs = s.linkedCalleeProgs
  cpi : t.cpiHandler = s.cpiHandler
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  memOut : ∀ x, ¬ P x → t.mem x = s.mem x

theorem moi_refl {P : Ptr → Prop} (s : SvmState) : MemOnlyIn P s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem moi_trans {P : Ptr → Prop} {s1 s2 s3 : SvmState}
    (h12 : MemOnlyIn P s1 s2) (h23 : MemOnlyIn P s2 s3) : MemOnlyIn P s1 s3 :=
  ⟨h23.direct.trans h12.direct, h23.cpi.trans h12.cpi, h23.priv.trans h12.priv,
    fun x hx => (h23.memOut x hx).trans (h12.memOut x hx)⟩

theorem moi_mono {P Q : Ptr → Prop} {s t : SvmState}
    (h : MemOnlyIn P s t) (hSub : ∀ x, P x → Q x) : MemOnlyIn Q s t :=
  ⟨h.direct, h.cpi, h.priv, fun x hx => h.memOut x (fun hp => hx (hSub x hp))⟩

theorem moi_storeU8 {P : Ptr → Prop} {p off : Ptr} {v : UInt8} {s t : SvmState}
    (hRun : storeU8 p off v s = .ok () t) (hIn : P (p + off)) : MemOnlyIn P s t := by
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
  change (if x == p + off then v else s.mem x) = s.mem x
  have hNe : x ≠ p + off := fun hEq => hx (hEq ▸ hIn)
  simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]

private theorem moi_storeU32 {P : Ptr → Prop} {p off : Ptr} {v : UInt32} {s t : SvmState}
    (hRun : storeU32 p off v s = .ok () t)
    (hIn : ∀ k : Nat, k < 4 → P (p + off + UInt64.ofNat k)) : MemOnlyIn P s t := by
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
  have hNe (k : Nat) (hk : k < 4) : x ≠ p + off + UInt64.ofNat k :=
    fun hEq => hx (hEq ▸ hIn k hk)
  have h0 : x ≠ p + off := by
    have h' := hNe 0 (by omega)
    change x ≠ p + off + 0 at h'
    rwa [UInt64.add_zero] at h'
  have h1 : x ≠ p + off + 1 := hNe 1 (by omega)
  have h2 : x ≠ p + off + 2 := hNe 2 (by omega)
  have h3 : x ≠ p + off + 3 := hNe 3 (by omega)
  have h21 : p + off + 2 + 1 = p + off + 3 := by
    rw [UInt64.add_assoc]
    rfl
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  simp only [h21, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    Bool.false_eq_true, ↓reduceIte]

private theorem moi_storeU64 {P : Ptr → Prop} {p off : Ptr} {v : UInt64} {s t : SvmState}
    (hRun : storeU64 p off v s = .ok () t)
    (hIn : ∀ k : Nat, k < 8 → P (p + off + UInt64.ofNat k)) : MemOnlyIn P s t := by
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
  have hNe (k : Nat) (hk : k < 8) : x ≠ p + off + UInt64.ofNat k :=
    fun hEq => hx (hEq ▸ hIn k hk)
  have h0 : x ≠ p + off := by
    have h' := hNe 0 (by omega)
    change x ≠ p + off + 0 at h'
    rwa [UInt64.add_zero] at h'
  have h1 : x ≠ p + off + 1 := hNe 1 (by omega)
  have h2 : x ≠ p + off + 2 := hNe 2 (by omega)
  have h3 : x ≠ p + off + 3 := hNe 3 (by omega)
  have h4 : x ≠ p + off + 4 := hNe 4 (by omega)
  have h5 : x ≠ p + off + 5 := hNe 5 (by omega)
  have h6 : x ≠ p + off + 6 := hNe 6 (by omega)
  have h7 : x ≠ p + off + 7 := hNe 7 (by omega)
  have h21 : p + off + 2 + 1 = p + off + 3 := by
    rw [UInt64.add_assoc]
    rfl
  have h41 : p + off + 4 + 1 = p + off + 5 := by
    rw [UInt64.add_assoc]
    rfl
  have h42 : p + off + 4 + 2 = p + off + 6 := by
    rw [UInt64.add_assoc]
    rfl
  have h61 : p + off + 6 + 1 = p + off + 7 := by
    rw [UInt64.add_assoc]
    rfl
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  simp only [h42, h61, h41, h21,
    beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
    Bool.false_eq_true, ↓reduceIte]

theorem moi_storeU64_span {P : Ptr → Prop} {p off : Ptr} {v : UInt64} {s t : SvmState}
    (hRun : storeU64 p off v s = .ok () t)
    (hNW : (p + off).toNat + 8 ≤ 2 ^ 64)
    (hIn : ∀ x : Ptr, (p + off).toNat ≤ x.toNat → x.toNat < (p + off).toNat + 8 → P x) :
    MemOnlyIn P s t := by
  refine moi_storeU64 hRun fun k hk => ?_
  have hKNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAdd := u64_add_toNat_noWrap (a := p + off) (b := UInt64.ofNat k) (by omega)
  exact hIn _ (by omega) (by omega)

theorem moi_storeU32_span {P : Ptr → Prop} {p off : Ptr} {v : UInt32} {s t : SvmState}
    (hRun : storeU32 p off v s = .ok () t)
    (hNW : (p + off).toNat + 4 ≤ 2 ^ 64)
    (hIn : ∀ x : Ptr, (p + off).toNat ≤ x.toNat → x.toNat < (p + off).toNat + 4 → P x) :
    MemOnlyIn P s t := by
  refine moi_storeU32 hRun fun k hk => ?_
  have hKNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAdd := u64_add_toNat_noWrap (a := p + off) (b := UInt64.ofNat k) (by omega)
  exact hIn _ (by omega) (by omega)

theorem moi_pubkeyCopy {P : Ptr → Prop} {dst src : Ptr} {s t : SvmState}
    (hRun : pubkeyCopy dst src s = .ok () t)
    (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (hIn : ∀ x : Ptr, dst.toNat ≤ x.toNat → x.toNat < dst.toNat + 32 → P x) :
    MemOnlyIn P s t := by
  unfold pubkeyCopy at hRun
  obtain ⟨w0, s1, hL0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hL0
  obtain ⟨_, s2, hS0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨w1, s3, hL1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hL1
  obtain ⟨_, s4, hS1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨w2, s5, hL2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hL2
  obtain ⟨_, s6, hS2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨w3, s7, hL3, hS3⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hL3
  have hW (o : UInt64) (ho : o.toNat + 8 ≤ 32) {u v : SvmState} (w : UInt64)
      (h : rawStoreU64 (dst + o) w u = .ok () v) : MemOnlyIn P u v := by
    have h0 : storeU64 (dst + o) 0 w u = .ok () v := by
      simpa only [storeU64, rawStoreU64, UInt64.add_zero] using h
    have hO : (dst + o).toNat = dst.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    refine moi_storeU64_span h0 (by
      rw [UInt64.add_zero]
      omega) fun x hx1 hx2 => ?_
    rw [UInt64.add_zero] at hx1 hx2
    exact hIn x (by omega) (by omega)
  have hS0' : rawStoreU64 (dst + 0) w0 s = .ok () s2 := by
    simpa only [UInt64.add_zero] using hS0
  exact moi_trans (hW 0 (by decide) w0 hS0')
    (moi_trans (hW 8 (by decide) w1 hS1) (moi_trans (hW 16 (by decide) w2 hS2) (hW 24 (by decide) w3 hS3)))

theorem moi_zeroWords {P : Ptr → Prop} {base : Ptr} :
    ∀ (k : Nat) (o w : UInt64) {s t : SvmState},
      w.toNat = k →
      zeroWords base o w s = .ok () t →
      base.toNat + o.toNat + 8 * k < 2 ^ 64 →
      (∀ x : Ptr, base.toNat + o.toNat ≤ x.toNat →
        x.toNat < base.toNat + o.toNat + 8 * k → P x) →
      MemOnlyIn P s t := by
  intro k
  induction k with
  | zero =>
    intro o w s t hw hRun _ _
    have hw0 : w = 0 := UInt64.toNat_inj.mp hw
    subst hw0
    unfold zeroWords at hRun
    simp only [beq_self_eq_true, ↓reduceDIte] at hRun
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
    exact moi_refl s
  | succ k ih =>
    intro o w s t hw hRun hNW hIn
    have hNe : ¬ (w == 0) = true := fun h0 => by
      have hw0 := beq_iff_eq.mp h0
      subst hw0
      cases hw
    rw [zeroWords.eq_def] at hRun
    simp only [hNe] at hRun
    obtain ⟨_, s1, hSt, hRest⟩ := (bind_ok_iff ..).mp hRun
    have hAdd : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hM1 : MemOnlyIn P s s1 :=
      moi_storeU64_span hSt (by omega) fun x hx1 hx2 => hIn x (by omega) (by omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (w - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    have hONext : (o + 8).toNat = o.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hM2 : MemOnlyIn P s1 t := ih (o + 8) (w - 1) hSub hRest (by omega) fun x hx1 hx2 =>
      hIn x (by omega) (by omega)
    exact moi_trans hM1 hM2

theorem moi_wordStores {P : Ptr → Prop} {base : Ptr} {done : SolanaM Unit}
    (ws : List (UInt64 × UInt64)) {s t : SvmState}
    (hRun : wordStores base ws done s = .ok () t)
    (hWs : ∀ w ∈ ws, (base + w.1).toNat + 8 ≤ 2 ^ 64 ∧
      ∀ x : Ptr, (base + w.1).toNat ≤ x.toNat → x.toNat < (base + w.1).toNat + 8 → P x)
    (hDone : ∀ u v, done u = .ok () v → MemOnlyIn P u v) :
    MemOnlyIn P s t := by
  induction ws generalizing s with
  | nil => exact hDone s t hRun
  | cons w rest ih =>
    unfold wordStores at hRun
    obtain ⟨_, s1, hSt, hRest⟩ := (bind_ok_iff ..).mp hRun
    have hw := hWs w (by simp)
    have hM1 : MemOnlyIn P s s1 := moi_storeU64_span hSt hw.1 hw.2
    have hM2 : MemOnlyIn P s1 t := ih hRest (fun w' hw' => hWs w' (by simp [hw']))
    exact moi_trans hM1 hM2

theorem moi_getClockSlot {s t : SvmState} {slot : UInt64}
    (hSp : s.stackSp = STACK_MEM_HI)
    (hRun : InsuranceModule.getClockSlot s = .ok slot t) :
    MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s t ∧
    t.stackSp = STACK_MEM_HI - 40 := by
  unfold InsuranceModule.getClockSlot at hRun
  obtain ⟨p, s1, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  have hAl40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  rw [hAl40] at hRun
  obtain ⟨rc, s2, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, hReq, hLd⟩ := (bind_ok_iff ..).mp hRun
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  have hS3 := ro_require _ _ _ _ _ hReq
  rw [hS3] at hLd
  have hT := ro_loadU64 _ _ _ _ _ hLd
  rw [hT]
  have hP : (s.stackSp - 40).toNat = STACK_MEM_HI.toNat - 40 := by
    rw [hSp]
    decide
  have hSpGe40 : 40 ≤ STACK_MEM_HI.toNat := by decide
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  unfold sysGetClock at hClk
  split at hClk
  · cases hClk
  · split at hClk
    · cases hClk
    · obtain ⟨_, rfl⟩ := SvmStep.ok.inj hClk
      have hStk : ∀ (q : Ptr) (v : UInt64) (u : SvmState),
          q.toNat + 8 ≤ STACK_MEM_HI.toNat →
          MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u (u.writeU64 q v) := by
        intro q v u hq
        have hSt : storeU64 q 0 v u = .ok () (u.writeU64 q v) := by
          unfold storeU64 rawStoreU64
          simp only [UInt64.add_zero]
        exact moi_storeU64_span hSt (by
          rw [UInt64.add_zero]
          omega) (fun x _ hx2 => by
            rw [UInt64.add_zero] at hx2
            omega)
      have hStk0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s
          { s with stackSp := s.stackSp - 40 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      have hA8 : (s.stackSp - 40 + 8).toNat = (s.stackSp - 40).toNat + 8 :=
        u64_add_toNat_noWrap (by omega)
      have hA16 : (s.stackSp - 40 + 16).toNat = (s.stackSp - 40).toNat + 16 :=
        u64_add_toNat_noWrap (by omega)
      have hA24 : (s.stackSp - 40 + 24).toNat = (s.stackSp - 40).toNat + 24 :=
        u64_add_toNat_noWrap (by omega)
      have hA32 : (s.stackSp - 40 + 32).toNat = (s.stackSp - 40).toNat + 32 :=
        u64_add_toNat_noWrap (by omega)
      refine ⟨moi_trans hStk0
        (moi_trans (hStk (s.stackSp - 40) _ _ (by omega))
          (moi_trans (hStk (s.stackSp - 40 + 8) _ _ (by omega))
            (moi_trans (hStk (s.stackSp - 40 + 16) _ _ (by omega))
              (moi_trans (hStk (s.stackSp - 40 + 24) _ _ (by omega))
                (hStk (s.stackSp - 40 + 32) _ _ (by omega)))))), ?_⟩
      change s.stackSp - 40 = STACK_MEM_HI - 40
      rw [hSp]

theorem moi_stackWrite {p : Ptr} {len : Nat} {s t : SvmState}
    (hIn : p.toNat + len ≤ STACK_MEM_HI.toNat)
    (hM : MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + len) s t) :
    MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s t :=
  moi_mono hM fun _ hx => by omega

theorem moi_writeMeta {p : Ptr} {a : AccountView} {w sg : UInt8} {s t : SvmState}
    (hRun : writeMeta p a w sg s = .ok () t) (hHi : p.toNat + 16 ≤ STACK_MEM_HI.toNat) :
    MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 16) s t := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h9n : (9 : UInt64).toNat = 9 := rfl
  unfold writeMeta at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, h3⟩ := (bind_ok_iff ..).mp hRun
  have hA8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hA9 : (p + 9).toNat = p.toNat + 9 := u64_add_toNat_noWrap (by omega)
  exact moi_trans (moi_storeU64_span h1 (by
      rw [UInt64.add_zero]
      omega)
      (fun x hx1 hx2 => by
        rw [UInt64.add_zero] at hx1 hx2
        omega))
    (moi_trans (moi_storeU8 h2 (by omega)) (moi_storeU8 h3 (by omega)))

theorem moi_writeAccountInfo {p : Ptr} {a : AccountView} {s t : SvmState}
    (hRun : writeAccountInfo p a s = .ok () t) (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat) :
    MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 56) s t := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold writeAccountInfo at hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_dataLen _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, s5, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s7, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s8, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s9, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s10, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s11, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s12, h8, h9⟩ := (bind_ok_iff ..).mp hRun
  have hU64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) {u v : SvmState} {w : UInt64}
      (h : storeU64 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 56) u v := by
    have hA : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hU8 (o : UInt64) (ho : o.toNat < 56) {u v : SvmState} {w : UInt8}
      (h : storeU8 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 56) u v := by
    have hA : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU8 h (by omega)
  exact moi_trans (hU64 0 (by decide) h1)
    (moi_trans (hU64 8 (by decide) h2)
      (moi_trans (hU64 16 (by decide) h3)
        (moi_trans (hU64 24 (by decide) h4)
          (moi_trans (hU64 32 (by decide) h5)
            (moi_trans (hU64 40 (by decide) h6)
              (moi_trans (hU8 48 (by decide) h7)
                (moi_trans (hU8 49 (by decide) h8) (hU8 50 (by decide) h9))))))))

theorem moi_writeInstruction {p pk mp nm dp dl : Ptr} {s t : SvmState}
    (hRun : writeInstruction p pk mp nm dp dl s = .ok () t)
    (hHi : p.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 40) s t ∧
    memReadU64 t.mem p = pk := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold writeInstruction at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff ..).mp hRun
  have hU64 (o : UInt64) (ho : o.toNat + 8 ≤ 40) {u v : SvmState} {w : UInt64}
      (h : storeU64 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 40) u v := by
    have hA : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hU64Hi (o : UInt64) (ho1 : 8 ≤ o.toNat) (ho2 : o.toNat + 8 ≤ 40)
      {u v : SvmState} {w : UInt64} (h : storeU64 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat + 8 ≤ x.toNat ∧ x.toNat < p.toNat + 40) u v := by
    have hA : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hM1 := hU64 0 (by decide) h1
  have hM25 := moi_trans (hU64Hi 8 (by decide) (by decide) h2)
    (moi_trans (hU64Hi 16 (by decide) (by decide) h3)
      (moi_trans (hU64Hi 24 (by decide) (by decide) h4) (hU64Hi 32 (by decide) (by decide) h5)))
  have hPk1 : s1.readU64 p = pk := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
    simp only [UInt64.add_zero]
    exact readU64_writeU64_same' s p pk
  have hPkT : t.readU64 p = s1.readU64 p := by
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA := u64_add_toNat_noWrap (a := p) (b := UInt64.ofNat k) (by omega)
    exact hM25.memOut _ (by omega)
  refine ⟨moi_trans hM1 (moi_mono hM25 fun _ hx => by omega), ?_⟩
  rw [memReadU64_eq_readU64, hPkT, hPk1]

theorem moi_writeInstruction_dp_dl {p pk mp nm dp dl : Ptr} {s t : SvmState}
    (hRun : writeInstruction p pk mp nm dp dl s = .ok () t)
    (hHi : p.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    memReadU64 t.mem (p + 24) = dp ∧ memReadU64 t.mem (p + 32) = dl := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold writeInstruction at hRun
  obtain ⟨_, _, _, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff ..).mp hRun
  have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by
    have : (24 : UInt64).toNat = 24 := rfl
    omega)
  have h32 : (p + 32).toNat = p.toNat + 32 := u64_add_toNat_noWrap (by
    have : (32 : UInt64).toNat = 32 := rfl
    omega)
  have hDl : t.readU64 (p + 32) = dl := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
    exact readU64_writeU64_same' s4 (p + 32) dl
  have hDp4 : s4.readU64 (p + 24) = dp := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
    exact readU64_writeU64_same' _ (p + 24) dp
  have hM5 : MemOnlyIn (fun x => p.toNat + 32 ≤ x.toNat ∧ x.toNat < p.toNat + 40) s4 t :=
    moi_storeU64_span h5 (by omega) (fun x hx1 hx2 => by omega)
  have hDpT : t.readU64 (p + 24) = s4.readU64 (p + 24) := by
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA := u64_add_toNat_noWrap (a := p + 24) (b := UInt64.ofNat k) (by omega)
    exact hM5.memOut _ (by omega)
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, hDpT, hDp4, hDl]
  exact ⟨rfl, rfl⟩

theorem moi_writeInsPoolPdaSeedsD {sbuf mk cd dl tag : Ptr} {bump : UInt8} {s t : SvmState}
    (hRun : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () t)
    (hHi : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) :
    MemOnlyIn (fun x => sbuf.toNat ≤ x.toNat ∧ x.toNat < sbuf.toNat + 176) s t := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hU64 (q o : UInt64) (h1 : sbuf.toNat ≤ q.toNat)
      (h2 : q.toNat + o.toNat + 8 ≤ sbuf.toNat + 176)
      {u v : SvmState} {w : UInt64} (h : storeU64 q o w u = .ok () v) :
      MemOnlyIn (fun x => sbuf.toNat ≤ x.toNat ∧ x.toNat < sbuf.toNat + 176) u v := by
    have hA : (q + o).toNat = q.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hU8 (q o : UInt64) (h1 : sbuf.toNat ≤ q.toNat)
      (h2 : q.toNat + o.toNat < sbuf.toNat + 176)
      {u v : SvmState} {w : UInt8} (h : storeU8 q o w u = .ok () v) :
      MemOnlyIn (fun x => sbuf.toNat ≤ x.toNat ∧ x.toNat < sbuf.toNat + 176) u v := by
    have hA : (q + o).toNat = q.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU8 h (by omega)
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h48n : (48 : UInt64).toNat = 48 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h72n : (72 : UInt64).toNat = 72 := rfl
  have h80n : (80 : UInt64).toNat = 80 := rfl
  have h96n : (96 : UInt64).toNat = 96 := rfl
  have hA16 : (sbuf + 16).toNat = sbuf.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hA80 : (sbuf + 80).toNat = sbuf.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hA96 : (sbuf + 96).toNat = sbuf.toNat + 96 := u64_add_toNat_noWrap (by omega)
  unfold writeInsPoolPdaSeedsD at hRun
  obtain ⟨dv, _, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  by_cases h0 : (dv == 0) = true
  · rw [ite_eq_left h0] at hRun
    obtain ⟨_, s1, hS, hP⟩ := (bind_ok_iff ..).mp hRun
    have ht := ro_pure () _ _ _ hP
    rw [ht]
    unfold writeInsPoolPdaSeeds at hS
    obtain ⟨_, s2, ha1, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s3, ha2, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s4, ha3, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s5, ha4, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s6, ha5, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s7, ha6, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s8, ha7, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s9, ha8, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s10, ha9, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s11, ha10, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s12, ha11, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s13, ha12, hP2⟩ := (bind_ok_iff ..).mp hS
    have hs1 := ro_pure _ _ _ _ hP2
    rw [hs1]
    exact moi_trans (hU64 sbuf 0 (by omega) (by omega) ha1)
      (moi_trans (hU8 sbuf 8 (by omega) (by omega) ha2)
        (moi_trans (hU64 (sbuf + 16) 0 (by omega) (by omega) ha3)
          (moi_trans (hU64 (sbuf + 16) 8 (by omega) (by omega) ha4)
            (moi_trans (hU64 (sbuf + 16) 16 (by omega) (by omega) ha5)
              (moi_trans (hU64 (sbuf + 16) 24 (by omega) (by omega) ha6)
                (moi_trans (hU64 (sbuf + 16) 32 (by omega) (by omega) ha7)
                  (moi_trans (hU64 (sbuf + 16) 40 (by omega) (by omega) ha8)
                    (moi_trans (hU64 (sbuf + 16) 48 (by omega) (by omega) ha9)
                      (moi_trans (hU64 (sbuf + 16) 56 (by omega) (by omega) ha10)
                        (moi_trans (hU64 (sbuf + 80) 0 (by omega) (by omega) ha11)
                          (hU64 (sbuf + 80) 8 (by omega) (by omega) ha12)))))))))))
  · rw [ite_eq_right h0] at hRun
    unfold writeInsPoolPdaSeeds5 at hRun
    obtain ⟨_, s2, ha1, hS⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, s3, ha2, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s4, ha3, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s5, ha4, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s6, ha5, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s7, ha6, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s8, ha7, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s9, ha8, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s10, ha9, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s11, ha10, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s12, ha11, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s13, ha12, hS⟩ := (bind_ok_iff ..).mp hS
    obtain ⟨_, s14, ha13, ha14⟩ := (bind_ok_iff ..).mp hS
    exact moi_trans (hU64 sbuf 0 (by omega) (by omega) ha1)
      (moi_trans (hU8 sbuf 8 (by omega) (by omega) ha2)
        (moi_trans (hU64 (sbuf + 96) 0 (by omega) (by omega) ha3)
          (moi_trans (hU64 (sbuf + 96) 8 (by omega) (by omega) ha4)
            (moi_trans (hU64 (sbuf + 96) 16 (by omega) (by omega) ha5)
              (moi_trans (hU64 (sbuf + 96) 24 (by omega) (by omega) ha6)
                (moi_trans (hU64 (sbuf + 96) 32 (by omega) (by omega) ha7)
                  (moi_trans (hU64 (sbuf + 96) 40 (by omega) (by omega) ha8)
                    (moi_trans (hU64 (sbuf + 96) 48 (by omega) (by omega) ha9)
                      (moi_trans (hU64 (sbuf + 96) 56 (by omega) (by omega) ha10)
                        (moi_trans (hU64 (sbuf + 96) 64 (by omega) (by omega) ha11)
                          (moi_trans (hU64 (sbuf + 96) 72 (by omega) (by omega) ha12)
                            (moi_trans (hU64 (sbuf + 80) 0 (by omega) (by omega) ha13)
                              (hU64 (sbuf + 80) 8 (by omega) (by omega) ha14)))))))))))))

/-! ### Section 3: Lifting `StkOr01` & `SlotPostInv` into `commitTx` -/

def StkOr01 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h2 : 2 ≤ ms.length)
    (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨
  ((S.slots.dataPtr 0).toNat ≤ x.toNat ∧
    x.toNat < (S.slots.dataPtr 0).toNat + (S.slots.acct ⟨0, by omega⟩).data.size) ∨
  ((S.slots.dataPtr 1).toNat ≤ x.toNat ∧
    x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size)

theorem slotFrameInv_of_stkOr01 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} (h2 : 2 ≤ ms.length) {calleeKey : Pubkey}
    {i : Fin ms.length} (hi2 : 2 ≤ i.val) {s t : SvmState}
    (hInv : SlotFrameInv (cpi := cpi) S calleeKey i s)
    (hM : MemOnlyIn (StkOr01 S h2) s t) :
    SlotFrameInv (cpi := cpi) S calleeKey i t := by
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDatNW : ∀ j : Fin ms.length,
      (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 := by
    intro j
    have hInf := (S.slots.slot_info (S.nonDup j)).2.1
    exact u64_add_toNat_noWrap (by omega)
  refine slotFrameInv_of_memDisj hInv hM.direct hM.cpi hM.priv ?_ ?_
  · intro j x hx1 hx2
    refine hM.memOut x ?_
    have hLoJ := (S.slots.slot_info (S.nonDup j)).1
    rintro (hStk | ⟨h01, h02⟩ | ⟨h11, h12⟩)
    · omega
    · have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := hDatNW ⟨0, by omega⟩
      by_cases hj0 : j = ⟨0, by omega⟩
      · rw [hj0] at hx1 hx2
        dsimp only at hx1 hx2
        omega
      · rcases TxCommitFrame.slotDisjoint hj0 (S.nonDup j) (S.nonDup ⟨0, by omega⟩) with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
    · have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := hDatNW ⟨1, by omega⟩
      by_cases hj1 : j = ⟨1, by omega⟩
      · rw [hj1] at hx1 hx2
        dsimp only at hx1 hx2
        omega
      · rcases TxCommitFrame.slotDisjoint hj1 (S.nonDup j) (S.nonDup ⟨1, by omega⟩) with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
  · intro x hx1 hx2
    refine hM.memOut x ?_
    have hLoI := (S.slots.slot_info (S.nonDup i)).1
    have hDI := hDatNW i
    rintro (hStk | ⟨h01, h02⟩ | ⟨h11, h12⟩)
    · omega
    · have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := hDatNW ⟨0, by omega⟩
      have hNe0 : i ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      rcases TxCommitFrame.slotDisjoint hNe0 (S.nonDup i) (S.nonDup ⟨0, by omega⟩) with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega
    · have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := hDatNW ⟨1, by omega⟩
      have hNe1 : i ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      rcases TxCommitFrame.slotDisjoint hNe1 (S.nonDup i) (S.nonDup ⟨1, by omega⟩) with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega

theorem lift_non01_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h2 : 2 ≤ ms.length)
    {calleeKey : Pubkey} {sPost : SvmState}
    (hAll : ∀ i : Fin ms.length, 2 ≤ i.val → SlotPostInv (cpi := cpi) S calleeKey i sPost)
    {k : Pubkey} (hk0 : k ≠ (ms[0]'(by omega)).key) (hk1 : k ≠ (ms[1]'(by omega)).key) :
    (∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 → pid ≠ calleeKey →
      ∃ a', (commitTx c ms sg sPost).accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data) ∧
    (CpiNoForgePid pid cpi → pid ≠ Pubkey.zero →
      (∀ a, c.accts k = some a → a.owner ≠ pid) →
      ∀ a', (commitTx c ms sg sPost).accts k = some a' → a'.owner ≠ pid) := by
  by_cases hMem : k ∈ ms.map TxAccMeta.key
  · rw [List.mem_map] at hMem
    obtain ⟨m, hmIn, rfl⟩ := hMem
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.getElem_of_mem hmIn
    let i : Fin ms.length := ⟨idx, hIdxLt⟩
    have hKeq : (ms[i.val]'i.isLt).key = m.key := congrArg TxAccMeta.key hIdxEq
    have hi2 : 2 ≤ i.val := Classical.byContradiction fun hLt => by
      have h01 : i.val = 0 ∨ i.val = 1 := by omega
      rcases h01 with h0 | h1
      · exact hk0 (by
          have : (ms[i.val]'i.isLt).key = (ms[0]'(by omega)).key := by simp [h0]
          exact hKeq.symm.trans this)
      · exact hk1 (by
          have : (ms[i.val]'i.isLt).key = (ms[1]'(by omega)).key := by simp [h1]
          exact hKeq.symm.trans this)
    refine ⟨fun a hLk hOwn hLive hNe => ?_, fun hNF hNz hPre => ?_⟩
    · rw [← hKeq] at hLk ⊢
      exact slotPostInv_commit_live (hAll i hi2) hLk hOwn hLive hNe
    · rw [← hKeq] at hPre ⊢
      exact slotPostInv_commit_non_pid (hAll i hi2) hNF hNz hPre
  · have hRO : metaIsWritable ms k = false := by
      unfold metaIsWritable
      cases hAny : ms.any (fun m => m.key == k && m.isWritable) with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hAny
        obtain ⟨m, hmIn, hmP⟩ := hAny
        simp only [Bool.and_eq_true, beq_iff_eq] at hmP
        exact absurd (List.mem_map.mpr ⟨m, hmIn, hmP.1⟩) hMem
    have hEq : (commitTx c ms sg sPost).accts k = c.accts k :=
      commitTx_readOnly_eq c ms sg sPost hRO
    refine ⟨fun a hLk hOwn _ _ => ⟨a, hEq.trans hLk, hOwn, rfl⟩,
      fun _ _ hPre a' hLk' => hPre a' (hEq.symm.trans hLk')⟩

theorem stackSub_toNat (n : UInt64) (h : n.toNat ≤ 0x300000000) :
    (STACK_MEM_HI - n).toNat = 0x300000000 - n.toNat := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hHi]

theorem stackHi_le_accLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by
  have h1 : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h2 : ACC_MEM_LO.toNat = 0x400000000 := rfl
  omega

theorem accs7_stage_reads {s0 s1 s2 s3 s4 s5 s6 s7 : SvmState}
    {v0 v1 v2 v3 v4 v5 v6 : UInt64}
    (h1 : storeU64 (STACK_MEM_HI - 96) 0 v0 s0 = .ok () s1)
    (h2 : storeU64 (STACK_MEM_HI - 96) 8 v1 s1 = .ok () s2)
    (h3 : storeU64 (STACK_MEM_HI - 96) 16 v2 s2 = .ok () s3)
    (h4 : storeU64 (STACK_MEM_HI - 96) 24 v3 s3 = .ok () s4)
    (h5 : storeU64 (STACK_MEM_HI - 96) 32 v4 s4 = .ok () s5)
    (h6 : storeU64 (STACK_MEM_HI - 96) 40 v5 s5 = .ok () s6)
    (h7 : storeU64 (STACK_MEM_HI - 96) 48 v6 s6 = .ok () s7) :
    s7.readU64 (STACK_MEM_HI - 96 + 0) = v0 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 8) = v1 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 16) = v2 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 24) = v3 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 32) = v4 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 40) = v5 ∧
    s7.readU64 (STACK_MEM_HI - 96 + 48) = v6 := by
  have hLo : (STACK_MEM_HI - 96).toNat = 0x300000000 - 96 := stackSub_toNat 96 (by decide)
  have hRd (o : UInt64) (ho : o.toNat + 8 ≤ 56) (val : UInt64) {u v : SvmState}
      (hSt : storeU64 (STACK_MEM_HI - 96) o val u = .ok () v) (w : SvmState)
      (hMW : MemOnlyIn (fun x => (STACK_MEM_HI - 96).toNat + o.toNat + 8 ≤ x.toNat) v w) :
      w.readU64 (STACK_MEM_HI - 96 + o) = val := by
    have hV : v.readU64 (STACK_MEM_HI - 96 + o) = val := by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt
      exact readU64_writeU64_same' u (STACK_MEM_HI - 96 + o) val
    rw [← hV]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAo : (STACK_MEM_HI - 96 + o).toNat = (STACK_MEM_HI - 96).toNat + o.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := STACK_MEM_HI - 96 + o) (b := UInt64.ofNat k) (by omega)
    exact hMW.memOut _ (by omega)
  have hGe (o1 o2 : UInt64) (h12 : o1.toNat ≤ o2.toNat) (ho2 : o2.toNat + 8 ≤ 56)
      {u v : SvmState} {val : UInt64}
      (hSt : storeU64 (STACK_MEM_HI - 96) o2 val u = .ok () v) :
      MemOnlyIn (fun x => (STACK_MEM_HI - 96).toNat + o1.toNat ≤ x.toNat) u v := by
    have hA2 : (STACK_MEM_HI - 96 + o2).toNat = (STACK_MEM_HI - 96).toNat + o2.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span hSt (by omega) fun x hx1 _ => by omega
  refine ⟨hRd 0 (by decide) v0 h1 s7 (moi_trans (hGe 8 8 (by decide) (by decide) h2)
      (moi_trans (hGe 8 16 (by decide) (by decide) h3) (moi_trans (hGe 8 24 (by decide) (by decide) h4)
      (moi_trans (hGe 8 32 (by decide) (by decide) h5) (moi_trans (hGe 8 40 (by decide) (by decide) h6)
      (hGe 8 48 (by decide) (by decide) h7)))))),
    hRd 8 (by decide) v1 h2 s7 (moi_trans (hGe 16 16 (by decide) (by decide) h3)
      (moi_trans (hGe 16 24 (by decide) (by decide) h4) (moi_trans (hGe 16 32 (by decide) (by decide) h5)
      (moi_trans (hGe 16 40 (by decide) (by decide) h6) (hGe 16 48 (by decide) (by decide) h7))))),
    hRd 16 (by decide) v2 h3 s7 (moi_trans (hGe 24 24 (by decide) (by decide) h4)
      (moi_trans (hGe 24 32 (by decide) (by decide) h5) (moi_trans (hGe 24 40 (by decide) (by decide) h6)
      (hGe 24 48 (by decide) (by decide) h7)))),
    hRd 24 (by decide) v3 h4 s7 (moi_trans (hGe 32 32 (by decide) (by decide) h5)
      (moi_trans (hGe 32 40 (by decide) (by decide) h6) (hGe 32 48 (by decide) (by decide) h7))),
    hRd 32 (by decide) v4 h5 s7 (moi_trans (hGe 40 40 (by decide) (by decide) h6)
      (hGe 40 48 (by decide) (by decide) h7)),
    hRd 40 (by decide) v5 h6 s7 (hGe 48 48 (by decide) (by decide) h7),
    hRd 48 (by decide) v6 h7 s7 (moi_refl s7)⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
