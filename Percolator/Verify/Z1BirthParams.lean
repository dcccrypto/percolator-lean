/-
  Percolator.Verify.Z1BirthParams
  Unconditional 24-Opcode Discharge of:
    1. **Z1 Birth-Parameter Immutability** (`MktBirthParamOff` across ALL 24 opcodes of compiled
       `Program.dispatch`, including arbitrary external Op 23 matchers under `CpiPolicy`,
       and permanent `MAGIC_CLOSED` anti-revival after Op 19 `CloseAccount` on tombstoned markets)
       lifted to `PercolatorBoundedTrace` with **ZERO `hHandlerFrozen` hypothesis**.
    2. **U2 Part 2 Owner-Gated Field Preservation** (`PflOff.owner`, `PflOff.matcherCtx`,
       `InsOff.owner`, `InsOff.shares`) directly on compiled `Program.dispatch` across all 24
       opcodes and instantiated over `PercolatorBoundedTrace` and
       `LeanSVM.Verify.signerGatedField_preserved_over_extendedChainTrace` with **ZERO assumed
       handler hypotheses**.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainBridge

namespace Percolator.Verify.Z1BirthParams

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator
open Percolator.Program
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainCommit
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps hiding dataPtr_toNat readPubkey_eq_of_mem_agree keyPtr_toNat ownerPtr_toNat
open Percolator.Verify.ChainOpInsSwaps
open Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainLift hiding bind_ok_elim
open Percolator.Verify.ChainBridge

/-! ===========================================================================
    SECTION 1: PROTECTED BYTE SETS, ACCOUNT PREDICATES & MUTABLE SPANS
    =========================================================================== -/

/-- Closed `Market` account on `Chain` (stamped permanently with `MAGIC_CLOSED` by Op 19). -/
def ChainIsClosedMarket (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED

/-- Immutable + owner-gated header bytes inside a `Portfolio` account (976 B):
    `magic` (0..4), `dex` (24..56), `owner` (56..88), and `matcherCtx` (112..144). -/
def PflFrozenOff (i : Nat) : Prop :=
  (0 ≤ i ∧ i < 4) ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144)

/-- Immutable header bytes inside an `InsReceipt` account (88 B):
    `magic` (0..4), `marketId` (8..16), `owner` (16..48), and `market` (48..80). -/
def InsFrozenOff (i : Nat) : Prop :=
  (0 ≤ i ∧ i < 4) ∨ (8 ≤ i ∧ i < 80)

/-- Predicate: `a` is an initialized `Portfolio` owned by `u` on `Chain`. -/
def ChainIsInitPortfolio (progId u : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧
  byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO ∧
  byteArrayReadPubkey a.data PflOff.owner.toNat = u

/-- Predicate: `a` is an initialized `InsReceipt` owned by `u` on `Chain`. -/
def ChainIsInitInsReceipt (progId u : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = InsOff.size.toNat ∧
  byteArrayReadU32 a.data 0 = MAGIC_INSURANCE ∧
  byteArrayReadPubkey a.data InsOff.owner.toNat = u

/-- Mutable byte addresses inside a `Market` account's 416-byte data buffer (strictly outside `MktBirthParamOff`). -/
def MktMutSpan (mData : Ptr) (x : UInt64) : Prop :=
  inSpanNat mData MktOff.size.toNat x ∧ ¬ MktBirthParamOff (x.toNat - mData.toNat)

/-- Mutable byte addresses inside a `Portfolio` account's 976-byte data buffer (strictly outside `PflFrozenOff`). -/
def PflMutSpan (pData : Ptr) (x : UInt64) : Prop :=
  inSpanNat pData PflOff.size.toNat x ∧ ¬ PflFrozenOff (x.toNat - pData.toNat)

/-- Boolean decision helpers for 1-line `by decide` mutable-offset checks. -/
private def isMktMutSpan (off w : Nat) : Bool :=
  (List.range w).all fun k =>
    let i := off + k
    i < 416 && !((i < 4) || (6 ≤ i && i < 112) || (136 ≤ i && i < 152) ||
      (160 ≤ i && i < 216) || (344 ≤ i && i < 360) || (368 ≤ i && i < 408))

private def isPflMutSpan (off w : Nat) : Bool :=
  (List.range w).all fun k =>
    let i := off + k
    i < 976 && !((i < 4) || (24 ≤ i && i < 88) || (112 ≤ i && i < 144))

private theorem isMktMutSpan_sound {off w : Nat} (h : isMktMutSpan off w = true) :
    ∀ k, k < w → off + k < MktOff.size.toNat ∧ ¬ MktBirthParamOff (off + k) := by
  intro k hk
  have hAll := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hAll
  refine ⟨hAll.1, fun hb => ?_⟩
  unfold MktBirthParamOff at hb
  rcases hb with h1 | h2 | h3 | h4 | h5 | h6 <;> omega

private theorem isPflMutSpan_sound {off w : Nat} (h : isPflMutSpan off w = true) :
    ∀ k, k < w → off + k < PflOff.size.toNat ∧ ¬ PflFrozenOff (off + k) := by
  intro k hk
  have hAll := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hAll
  refine ⟨hAll.1, fun hb => ?_⟩
  unfold PflFrozenOff at hb
  rcases hb with h1 | h2 | h3 <;> omega

/-- Unified per-transaction slot preservation property for compiled `Program.dispatch`:
    simultaneously covers Z1 (`MktBirthParamOff` + permanent `MAGIC_CLOSED` absorption)
    and U2 (`PflFrozenOff` = `owner`/`matcherCtx`/`dex`/`magic`, and `InsReceipt` full data). -/
structure DispatchSlotPres (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) : Prop where
  mktBirthOrClose : ∀ (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      let acct := c.acctOrEmpty (metas[j]'hj).key
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      acct.owner = progId → acct.data.size = MktOff.size.toNat → byteArrayReadU32 acct.data 0 = MAGIC_MARKET →
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      ((∀ i, i < MktOff.size.toNat → MktBirthParamOff i →
          sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) =
            (serializeTx c metas signers ix progId).mem (AccountView.dataPtr p + UInt64.ofNat i)) ∨
       (byteArrayRead acct.data MktOff.status.toNat = STATUS_TOMBSTONED ∧
        sPost.readU32 (AccountView.dataPtr p) = MAGIC_CLOSED))
  mktClosedAbsorb : ∀ (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      let acct := c.acctOrEmpty (metas[j]'hj).key
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      acct.owner = progId → acct.data.size = MktOff.size.toNat → byteArrayReadU32 acct.data 0 = MAGIC_CLOSED →
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) MktOff.size.toNat x →
          sPost.mem x = (serializeTx c metas signers ix progId).mem x)
  pflFrozen : ∀ (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      let acct := c.acctOrEmpty (metas[j]'hj).key
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      acct.owner = progId → acct.data.size = PflOff.size.toNat → byteArrayReadU32 acct.data 0 = MAGIC_PORTFOLIO →
      byteArrayReadPubkey acct.data PflOff.owner.toNat ∉ signers →
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ i, i < PflOff.size.toNat → PflFrozenOff i →
          sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) =
            (serializeTx c metas signers ix progId).mem (AccountView.dataPtr p + UInt64.ofNat i))
  insFrozen : ∀ (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      let acct := c.acctOrEmpty (metas[j]'hj).key
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      acct.owner = progId → acct.data.size = InsOff.size.toNat → byteArrayReadU32 acct.data 0 = MAGIC_INSURANCE →
      byteArrayReadPubkey acct.data InsOff.owner.toNat ∉ signers →
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) InsOff.size.toNat x →
          sPost.mem x = (serializeTx c metas signers ix progId).mem x)

/-! ===========================================================================
    SECTION 2: LIGHTWEIGHT `MemSpec` COMBINATORS & FINE-GRAINED STORES
    =========================================================================== -/

private def MemSpec (R : UInt64 → Prop) (d : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x)

private theorem ms_of_cfs {R : UInt64 → Prop} {d : Nat} {α : Type} {m : SolanaM α}
    (h : CpiFreeSpec R d m) : MemSpec R d m :=
  fun s a s' hLo hHi hOk =>
    let ⟨hC, _, hLe, hDr, hM⟩ := h.2 s a s' hLo hHi hOk
    ⟨hC, hLe, hDr, hM⟩

private theorem ms_le {R : UInt64 → Prop} {d1 d2 : Nat} {α : Type} {m : SolanaM α}
    (hd : d1 ≤ d2) (hm : MemSpec R d1 m) : MemSpec R d2 m :=
  fun s a s' hLo hHi hOk =>
    let ⟨hC, hLe, hDr, hM⟩ := hm s a s' (Nat.le_trans hd hLo) hHi hOk
    ⟨hC, hLe, by omega, hM⟩

private theorem ms_pure {R : UInt64 → Prop} {α : Type} (v : α) : MemSpec R 0 (pure v) :=
  ms_of_cfs (cfs_pure v)

private theorem ms_fail {R : UInt64 → Prop} {α : Type} (e : UInt64) : MemSpec R 0 (SolanaM.fail e : SolanaM α) :=
  ms_of_cfs (cfs_fail e)

private theorem ms_have {R : UInt64 → Prop} {d : Nat} {α β : Type} {v : α} {f : α → SolanaM β}
    (h : MemSpec R d (f v)) : MemSpec R d (have x := v; f x) := h

private theorem ms_jp1 {R : UInt64 → Prop} {d d2 : Nat} {α β : Type}
    {jp : α → SolanaM β} {body : (α → SolanaM β) → SolanaM β}
    (hjp : ∀ x, MemSpec R d2 (jp x)) (hb : ∀ f : α → SolanaM β, (∀ x, MemSpec R d2 (f x)) → MemSpec R d (body f)) :
    MemSpec R d (have f := jp; body f) := hb jp hjp

private theorem ms_bind {R : UInt64 → Prop} {d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : MemSpec R d1 m) (hf : ∀ a, MemSpec R d2 (f a)) : MemSpec R (d1 + d2) (m >>= f) :=
  fun s b s'' hLo hHi hOk => by
    obtain ⟨a, s', h1, h2⟩ := bind_ok_elim hOk
    have ⟨hC1, hLe1, hDr1, hM1⟩ := hm s a s' (by omega) hHi h1
    have ⟨hC2, hLe2, hDr2, hM2⟩ := hf a s' b s'' (by omega) (Nat.le_trans hLe1 hHi) h2
    exact ⟨hC2.trans hC1, Nat.le_trans hLe2 hLe1, by omega, fun x hx hN => (hM2 x hx hN).trans (hM1 x hx hN)⟩

private theorem ms_bind0 {R : UInt64 → Prop} {d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : MemSpec R 0 m) (hf : ∀ a, MemSpec R d (f a)) : MemSpec R d (m >>= f) := by
  simpa using ms_bind hm hf

private theorem ms_bind_r0 {R : UInt64 → Prop} {d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : MemSpec R d m) (hf : ∀ a, MemSpec R 0 (f a)) : MemSpec R d (m >>= f) := by
  simpa using ms_bind hm hf

private theorem ms_bind_le {R : UInt64 → Prop} {d d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hsum : d1 + d2 ≤ d) (hm : MemSpec R d1 m) (hf : ∀ a, MemSpec R d2 (f a)) : MemSpec R d (m >>= f) :=
  ms_le hsum (ms_bind hm hf)

private theorem ms_req_bind {R : UInt64 → Prop} {d : Nat} {α : Type} (c : Bool) (e : UInt64)
    {k : SolanaM α} (hk : c = true → MemSpec R d k) : MemSpec R d (SolanaM.require c e >>= fun _ => k) :=
  fun s a s' hLo hHi hOk => by
    obtain ⟨_, s1, h1, h2⟩ := bind_ok_elim hOk
    unfold SolanaM.require at h1
    cases hc : c
    · simp [hc] at h1
    · simp [hc] at h1; cases h1; exact hk hc s a s' hLo hHi h2

private theorem ms_ite {R : UInt64 → Prop} {d : Nat} {α : Type} {c : Prop} [Decidable c]
    {m1 m2 : SolanaM α} (h1 : c → MemSpec R d m1) (h2 : ¬ c → MemSpec R d m2) :
    MemSpec R d (if c then m1 else m2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

private theorem ms_stackAlloc_bind {R : UInt64 → Prop} {d : Nat} {α : Type} (n : UInt64)
    {f : Ptr → SolanaM α}
    (hf : ∀ p : Ptr, p.toNat + ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ STACK_MEM_HI.toNat → MemSpec R d (f p)) :
    MemSpec R (((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat + d) (stackAlloc n >>= f) :=
  fun s v s'' hLo hHi hOk => by
    obtain ⟨p, s1, h1, h2⟩ := bind_ok_elim hOk
    unfold stackAlloc rawStackAlloc at h1; cases h1
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := (n + 7) &&& 0xFFFFFFFFFFFFFFF8) (by omega)
    have hpB : (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat + ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ STACK_MEM_HI.toNat := by
      rw [hSub]; omega
    have ⟨hC, hLe, hDr, hM⟩ := hf _ hpB { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } v s''
      (by dsimp only; rw [hSub]; omega) (by dsimp only; rw [hSub]; omega) h2
    exact ⟨hC, by dsimp only at hLe; rw [hSub] at hLe; omega, by dsimp only at hDr; rw [hSub] at hDr; omega, hM⟩

private theorem ms_storeU8_mkt {R : UInt64 → Prop} {mData : Ptr} (off : Ptr) {v : UInt8}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMut : isMktMutSpan off.toNat 1 = true := by decide)
    (hSub : ∀ x, MktMutSpan mData x → R x) : MemSpec R 0 (storeU8 mData off v) := by
  have ⟨hFit, hNotB⟩ := isMktMutSpan_sound hMut 0 (by decide)
  rw [Nat.add_zero] at hFit hNotB
  have hbo := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
  exact ms_of_cfs <| cfs_rawStoreU8 (mData + off) v fun _ => hSub (mData + off)
    ⟨⟨by rw [hbo]; omega, by rw [hbo]; omega⟩, by rw [hbo, Nat.add_sub_cancel_left]; exact hNotB⟩

private theorem ms_storeU64_mkt {R : UInt64 → Prop} {mData : Ptr} (off : Ptr) {v : Ptr}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMut : isMktMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, MktMutSpan mData x → R x) : MemSpec R 0 (storeU64 mData off v) := by
  have hS := isMktMutSpan_sound hMut
  have hFit : off.toNat + 8 ≤ MktOff.size.toNat := by have := (hS 7 (by decide)).1; omega
  have hbo := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
  exact ms_of_cfs <| cfs_rawStoreU64 (mData + off) v (by rw [hbo]; omega) fun x _ hx => by
    unfold inSpanNat at hx; rw [hbo] at hx
    have hK := hS (x.toNat - (mData.toNat + off.toNat)) (by omega)
    have hEq : x.toNat - mData.toNat = off.toNat + (x.toNat - (mData.toNat + off.toNat)) := by omega
    exact hSub x ⟨⟨by omega, by omega⟩, by rw [hEq]; exact hK.2⟩

private theorem ms_addU64At_mkt {R : UInt64 → Prop} {mData : Ptr} (off : Ptr) {delta : Ptr}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMut : isMktMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, MktMutSpan mData x → R x) : MemSpec R 0 (addU64At mData off delta) := by
  unfold addU64At
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ =>
    ms_storeU64_mkt off hNW hMut hSub

private theorem ms_subU64At_mkt {R : UInt64 → Prop} {mData : Ptr} (off : Ptr) {delta : Ptr}
    (hNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMut : isMktMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, MktMutSpan mData x → R x) : MemSpec R 0 (subU64At mData off delta) := by
  unfold subU64At
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)) fun _ =>
    ms_storeU64_mkt off hNW hMut hSub

private theorem ms_storeU8_pfl {R : UInt64 → Prop} {pData : Ptr} (off : Ptr) {v : UInt8}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hMut : isPflMutSpan off.toNat 1 = true := by decide)
    (hSub : ∀ x, PflMutSpan pData x → R x) : MemSpec R 0 (storeU8 pData off v) := by
  have ⟨hFit, hNotF⟩ := isPflMutSpan_sound hMut 0 (by decide)
  rw [Nat.add_zero] at hFit hNotF
  have hbo := u64_add_toNat_noWrap (a := pData) (b := off) (by omega)
  exact ms_of_cfs <| cfs_rawStoreU8 (pData + off) v fun _ => hSub (pData + off)
    ⟨⟨by rw [hbo]; omega, by rw [hbo]; omega⟩, by rw [hbo, Nat.add_sub_cancel_left]; exact hNotF⟩

private theorem ms_storeU64_pfl {R : UInt64 → Prop} {pData : Ptr} (off : Ptr) {v : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hMut : isPflMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, PflMutSpan pData x → R x) : MemSpec R 0 (storeU64 pData off v) := by
  have hS := isPflMutSpan_sound hMut
  have hFit : off.toNat + 8 ≤ PflOff.size.toNat := by have := (hS 7 (by decide)).1; omega
  have hbo := u64_add_toNat_noWrap (a := pData) (b := off) (by omega)
  exact ms_of_cfs <| cfs_rawStoreU64 (pData + off) v (by rw [hbo]; omega) fun x _ hx => by
    unfold inSpanNat at hx; rw [hbo] at hx
    have hK := hS (x.toNat - (pData.toNat + off.toNat)) (by omega)
    have hEq : x.toNat - pData.toNat = off.toNat + (x.toNat - (pData.toNat + off.toNat)) := by omega
    exact hSub x ⟨⟨by omega, by omega⟩, by rw [hEq]; exact hK.2⟩

private theorem ms_addU64At_pfl {R : UInt64 → Prop} {pData : Ptr} (off : Ptr) {delta : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hMut : isPflMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, PflMutSpan pData x → R x) : MemSpec R 0 (addU64At pData off delta) := by
  unfold addU64At
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ =>
    ms_storeU64_pfl off hNW hMut hSub

private theorem ms_subU64At_pfl {R : UInt64 → Prop} {pData : Ptr} (off : Ptr) {delta : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hMut : isPflMutSpan off.toNat 8 = true := by decide)
    (hSub : ∀ x, PflMutSpan pData x → R x) : MemSpec R 0 (subU64At pData off delta) := by
  unfold subU64At
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)) fun _ =>
    ms_storeU64_pfl off hNW hMut hSub

private theorem legPtrAt_in_pflMut {pData idx : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : idx.toNat < 8) :
    (legPtrAt pData idx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 ∧
    (∀ x, inSpanNat (legPtrAt pData idx) PflOff.legStride.toNat x → PflMutSpan pData x) := by
  have h144 : PflOff.headerSize.toNat = 144 := rfl
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl
  have hMul : (idx * PflOff.legStride).toNat = idx.toNat * 104 := by
    rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
  have h1 := u64_add_toNat_noWrap (a := pData) (b := PflOff.headerSize) (by omega)
  have h2 := u64_add_toNat_noWrap (a := pData + PflOff.headerSize) (b := idx * PflOff.legStride) (by rw [h1, hMul]; omega)
  have hLP : (legPtrAt pData idx).toNat = pData.toNat + 144 + idx.toNat * 104 := by
    unfold legPtrAt; rw [h2, h1, h144, hMul]
  refine ⟨by omega, fun x hx => ?_⟩
  unfold inSpanNat at hx
  exact ⟨⟨by omega, by omega⟩, by unfold PflFrozenOff; omega⟩

private theorem ms_leg_storeU8 {R : UInt64 → Prop} {pData idx : Ptr} (off : Ptr) {v : UInt8}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : idx.toNat < 8)
    (hFit : off.toNat + 1 ≤ PflOff.legStride.toNat := by decide) (hSub : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (storeU8 (legPtrAt pData idx) off v) :=
  let ⟨hLNW, hIn⟩ := legPtrAt_in_pflMut hNW hIdx
  ms_of_cfs <| cfs_storeU8_in (sz := PflOff.legStride.toNat) hLNW hFit fun x hx => hSub x (hIn x hx)

private theorem ms_leg_storeU64 {R : UInt64 → Prop} {pData idx : Ptr} (off : Ptr) {v : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : idx.toNat < 8)
    (hFit : off.toNat + 8 ≤ PflOff.legStride.toNat := by decide) (hSub : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (storeU64 (legPtrAt pData idx) off v) :=
  let ⟨hLNW, hIn⟩ := legPtrAt_in_pflMut hNW hIdx
  ms_of_cfs <| cfs_storeU64_in (sz := PflOff.legStride.toNat) hLNW hFit fun x hx => hSub x (hIn x hx)

private theorem ms_leg_addU64At {R : UInt64 → Prop} {pData idx : Ptr} (off : Ptr) {delta : Ptr}
    (hNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : idx.toNat < 8)
    (hFit : off.toNat + 8 ≤ PflOff.legStride.toNat := by decide) (hSub : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (addU64At (legPtrAt pData idx) off delta) :=
  let ⟨hLNW, hIn⟩ := legPtrAt_in_pflMut hNW hIdx
  ms_of_cfs <| cfs_addU64At_in (sz := PflOff.legStride.toNat) hLNW hFit fun x hx => hSub x (hIn x hx)

/-! ===========================================================================
    SECTION 3: FINE-GRAINED `MemSpec` FOR ALL SHARED `Percolator.Program` KERNELS
    =========================================================================== -/

private theorem ms_proportionalRawRedU64 {R : UInt64 → Prop} (q rl rs oi : UInt64) :
    MemSpec R 8 (Program.proportionalRawRedU64 q rl rs oi) := by
  unfold Program.proportionalRawRedU64
  exact ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
    ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
      ms_bind_r0 (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_have (ms_pure _)

private theorem ms_postAdlRawAddU64 {R : UInt64 → Prop} (q oi rs : UInt64) :
    MemSpec R 8 (Program.postAdlRawAddU64 q oi rs) := by
  unfold Program.postAdlRawAddU64
  exact ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
    ms_req_bind _ _ fun _ => ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
      ms_bind_r0 (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_pure _

private theorem ms_computeBuiltInFunding {R : UInt64 → Prop} (fc pb op rb dt : UInt64) :
    MemSpec R 16 (Program.computeBuiltInFunding fc pb op rb dt) := by
  unfold Program.computeBuiltInFunding
  let baseIntE6  := fc &&& 0xFFFF
  let deadbandE6 := (fc >>> 16) &&& 0xFFFF
  let maxFundE6  := ((fc >>> 32) &&& 0xFFFF) * 100
  let decaySlots := (fc >>> 48) &&& 0xFFFF
  let cur := if pb == 0 then PREM_ZERO else pb
  let baseBiased := PREM_ZERO + baseIntE6
  let rateBiased :=
    if baseBiased >= cur then
      let d := baseBiased - cur; cur + (if d < deadbandE6 then d else deadbandE6)
    else
      let d := cur - baseBiased; cur - (if d < deadbandE6 then d else deadbandE6)
  let rawSign : UInt8 := if rateBiased >= PREM_ZERO then 0 else 1
  let rateMagRaw := if rateBiased >= PREM_ZERO then rateBiased - PREM_ZERO else PREM_ZERO - rateBiased
  let rateMagE6 := if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6
  let premDt := if decaySlots == 0 || dt < decaySlots then dt else decaySlots
  let tailDt := dt - premDt
  let baseDb := if baseIntE6 < deadbandE6 then baseIntE6 else deadbandE6
  let zeroPremRateE6 := if baseDb < maxFundE6 then baseDb else maxFundE6
  let premAcc := rateMagE6 * premDt
  let baseAcc := zeroPremRateE6 * tailDt
  let fSign : UInt8 := if rawSign == 0 || baseAcc > premAcc then 0 else 1
  let totalRateDt :=
    if rawSign == 0 then premAcc + baseAcc
    else if premAcc >= baseAcc then premAcc - baseAcc else baseAcc - premAcc
  change MemSpec R 16 (do
    let rawFundE6 ←
      if totalRateDt == 0 || dt == 0 || rb == 0 then pure 0
      else mulDiv64 op totalRateDt (POS_SCALE * SLOTS_PER_8H)
    let fundE6 := if rawFundE6 < rb then rawFundE6 else rb
    let nextPrem ←
      if decaySlots == 0 || dt >= decaySlots then pure PREM_ZERO
      else do
        let keep := decaySlots - dt
        if cur >= PREM_ZERO then do
          let dec ← mulDiv64 (cur - PREM_ZERO) keep decaySlots; pure (PREM_ZERO + dec)
        else do
          let dec ← mulDiv64 (PREM_ZERO - cur) keep decaySlots; pure (PREM_ZERO - dec)
    return (fSign, fundE6, nextPrem))
  have hAfterRaw : ∀ rawFundE6 : UInt64, MemSpec R 8 (do
      let fundE6 := if rawFundE6 < rb then rawFundE6 else rb
      let nextPrem ←
        if decaySlots == 0 || dt >= decaySlots then pure PREM_ZERO
        else do
          let keep := decaySlots - dt
          if cur >= PREM_ZERO then do
            let dec ← mulDiv64 (cur - PREM_ZERO) keep decaySlots; pure (PREM_ZERO + dec)
          else do
            let dec ← mulDiv64 (PREM_ZERO - cur) keep decaySlots; pure (PREM_ZERO - dec)
      return (fSign, fundE6, nextPrem)) := fun rawFundE6 => by
    let fundE6 := if rawFundE6 < rb then rawFundE6 else rb
    change MemSpec R 8 (do
      let nextPrem ←
        if decaySlots == 0 || dt >= decaySlots then pure PREM_ZERO
        else do
          let keep := decaySlots - dt
          if cur >= PREM_ZERO then do
            let dec ← mulDiv64 (cur - PREM_ZERO) keep decaySlots; pure (PREM_ZERO + dec)
          else do
            let dec ← mulDiv64 (PREM_ZERO - cur) keep decaySlots; pure (PREM_ZERO - dec)
      return (fSign, fundE6, nextPrem))
    apply ms_ite
    · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) fun _ => ms_pure _)
    · intro _
      let keep := decaySlots - dt
      change MemSpec R 8 (if cur >= PREM_ZERO then
          (mulDiv64 (cur - PREM_ZERO) keep decaySlots >>= fun dec => pure (PREM_ZERO + dec) >>= fun nextPrem => pure (fSign, fundE6, nextPrem))
        else
          (mulDiv64 (PREM_ZERO - cur) keep decaySlots >>= fun dec => pure (PREM_ZERO - dec) >>= fun nextPrem => pure (fSign, fundE6, nextPrem)))
      apply ms_ite
      · intro _; exact ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ => ms_bind0 (ms_pure _) fun _ => ms_pure _
      · intro _; exact ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ => ms_bind0 (ms_pure _) fun _ => ms_pure _
  apply ms_ite
  · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure 0) hAfterRaw)
  · intro _; exact ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)) hAfterRaw

private theorem ms_legCloseCapU64 {R : UInt64 → Prop} (mData pData mid : Ptr) (ts : UInt8) :
    MemSpec R 8 (Program.legCloseCapU64 mData pData mid ts) := by
  unfold Program.legCloseCapU64
  exact ms_bind0 (ms_of_cfs (cfs_findLegLoop pData mid 8 0 (by decide))) fun _ =>
    ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ => ms_have <|
      ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ =>
        ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
            ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
              ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
                ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
                  ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
                    ms_ite (fun _ => ms_le (by omega) (ms_pure _)) fun _ =>
                      ms_bind_r0 (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_pure _

private theorem ms_sweepResolvedDust {R : UInt64 → Prop} {dData mData : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 0 (Program.sweepResolvedDust dData mData) := by
  unfold Program.sweepResolvedDust
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
  apply ms_ite _ (fun _ => ms_pure ()); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro dust
  dsimp only
  have hTail : MemSpec R 0 (do
      if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
        storeU64 mData MktOff.insFronted 0
        if (← loadU64 mData MktOff.totalInsShares) == 0 then
          let orphanIns ← loadU64 mData MktOff.insurance
          if orphanIns > 0 then
            storeU64 mData MktOff.insurance 0
            subU64At dData DexOff.totalInsurance orphanIns
            addU64At dData DexOff.totalSurplus orphanIns) := by
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    apply ms_ite _ (fun _ => ms_pure ()); intro _
    apply ms_bind0 (ms_storeU64_mkt MktOff.insFronted hMNW (by decide) hM); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_ite _ (fun _ => ms_pure ()); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_ite _ (fun _ => ms_pure ()); intro _
    apply ms_bind0 (ms_storeU64_mkt MktOff.insurance hMNW (by decide) hM); intro _
    apply ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)); intro _
    exact ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)
  apply ms_ite _ (fun _ => hTail); intro _
  apply ms_bind0 (ms_storeU64_mkt MktOff.realizedPool hMNW (by decide) hM); intro _
  apply ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
  apply ms_ite
  · intro _
    apply ms_bind0 (ms_addU64At_mkt MktOff.insurance hMNW (by decide) hM); intro _
    exact ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ => hTail
  · intro _
    exact ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ => hTail

private theorem ms_findOrAllocLegSlot {R : UInt64 → Prop} {pData mktKey mid : Ptr}
    (hPNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hP : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (Program.findOrAllocLegSlot pData mktKey mid) := by
  unfold Program.findOrAllocLegSlot
  refine ms_bind0 (ms_of_cfs (cfs_findLegLoop pData mid 8 0 (by decide))) fun existing =>
    ms_ite (fun _ => ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)) fun _ => ms_pure existing) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_findEmptySlotLoop pData 8 0 (by decide))) fun empty =>
      ms_req_bind _ _ fun hLtB => ?_
  have hLt : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
  have ⟨hLNW, hIn⟩ := legPtrAt_in_pflMut hPNW hLt
  exact ms_have <|
    ms_bind0 (ms_leg_storeU8 LegOff.active hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU8 LegOff.side hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.marketId hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_pubkeyCopy_in (base := legPtrAt pData empty) (off := LegOff.market) (sz := PflOff.legStride.toNat) hLNW (by decide) fun x hx => hP x (hIn x hx))) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.rawBasis hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.entryK hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.posPnl hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.cachedMm hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.cachedIm hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.lastRefreshSlot hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.lockedMm hPNW hLt (by decide) hP) fun _ =>
    ms_bind0 (ms_storeU8_pfl PflOff.legCount hPNW (by decide) hP) fun _ => ms_pure empty

private theorem ms_freeLegIfEmpty {R : UInt64 → Prop} {pData slotIdx : Ptr}
    (hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : slotIdx.toNat < 8)
    (hP : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (Program.freeLegIfEmpty pData slotIdx) := by
  have ⟨hLNW, hIn⟩ := legPtrAt_in_pflMut (Nat.le_of_lt hPNW) hIdx
  have hLegR : ∀ x, inSpanNat (legPtrAt pData slotIdx) PflOff.legStride.toNat x → R x := fun x hx => hP x (hIn x hx)
  have hLNW' : (legPtrAt pData slotIdx).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
    have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    have h1 := u64_add_toNat_noWrap (a := pData) (b := PflOff.headerSize) (by omega)
    have h2 := u64_add_toNat_noWrap (a := pData + PflOff.headerSize) (b := slotIdx * PflOff.legStride) (by rw [h1, hMul]; omega)
    unfold legPtrAt; rw [h2, h1, h144, hMul]; omega
  unfold Program.freeLegIfEmpty
  exact ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ =>
    ms_ite (fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_ite (fun _ =>
        ms_bind0 (ms_of_cfs (cfs_zeroWordsLoop_in hLNW' hLegR 13 0 (PflOff.legStride >>> 3) (by decide) (by decide))) fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ =>
        ms_have (ms_storeU8_pfl PflOff.legCount (Nat.le_of_lt hPNW) (by decide) hP)) fun _ => ms_pure ())
      fun _ => ms_pure ()

private theorem ms_syncLegMargins {R : UInt64 → Prop} {mData pData slotIdx curSlot : Ptr}
    (hPNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : slotIdx.toNat < 8)
    (hP : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 40 (Program.syncLegMargins mData pData slotIdx curSlot) := by
  unfold Program.syncLegMargins
  exact ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
    ms_bind_le (d1 := 8) (d2 := 32) (by omega) (ms_of_cfs (cfs_legEffectiveQty mData _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_bind_le (d1 := 16) (d2 := 16) (by omega) (ms_of_cfs (cfs_computeMarginWithFloor _ _ _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_bind_r0 (ms_of_cfs (cfs_computeMarginWithFloor _ _ _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 pData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 pData _)) fun _ =>
    ms_have <| ms_have <| ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ =>
    ms_bind0 (ms_storeU64_pfl PflOff.totalMm hPNW (by decide) hP) fun _ =>
    ms_bind0 (ms_storeU64_pfl PflOff.totalIm hPNW (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.cachedMm hPNW hIdx (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.cachedIm hPNW hIdx (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.lastRefreshSlot hPNW hIdx (by decide) hP) fun _ =>
    ms_bind0 (ms_leg_storeU8 LegOff.bankruptMark hPNW hIdx (by decide) hP) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_have <| ms_bind0 (ms_leg_storeU8 LegOff.postOracle hPNW hIdx (by decide) hP) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
    ms_ite (fun _ =>
      ms_have <| ms_bind0 (ms_leg_storeU64 LegOff.lockedMm hPNW hIdx (by decide) hP) fun _ =>
      ms_bind0 (ms_subU64At_pfl PflOff.totalLockedMm hPNW (by decide) hP) fun _ =>
      ms_addU64At_pfl PflOff.capital hPNW (by decide) hP)
      fun _ => ms_ite (fun _ =>
        ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU64 pData _)) fun _ =>
        ms_have <| ms_ite (fun _ =>
          ms_bind0 (ms_storeU64_pfl PflOff.capital hPNW (by decide) hP) fun _ =>
          ms_bind0 (ms_addU64At_pfl PflOff.totalLockedMm hPNW (by decide) hP) fun _ =>
          ms_leg_storeU64 LegOff.lockedMm hPNW hIdx (by decide) hP)
          fun _ => ms_pure ())
        fun _ => ms_pure ()

private theorem ms_creditMarketFromLoser {R : UInt64 → Prop} {dData mData capDeb : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 0 (Program.creditMarketFromLoser dData mData capDeb) := by
  unfold Program.creditMarketFromLoser
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_have <| ms_jp1 (d2 := 0) (fun _ => ms_have <| ms_ite (fun _ =>
      ms_bind0 (ms_addU64At_mkt MktOff.realizedPool hMNW (by decide) hM) fun _ =>
      ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ => ms_pure ()) fun _ hjp =>
    ms_ite (fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.insFronted hMNW (by decide) hM) fun _ =>
      ms_bind0 (ms_addU64At_mkt MktOff.insurance hMNW (by decide) hM) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) hjp)
      fun _ => hjp ()

private theorem ms_realizeFrontedPnl {R : UInt64 → Prop} {dData mData fData posPnl rPool totPnl availIns : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hP : ∀ x, PflMutSpan fData x → R x) :
    MemSpec R 0 (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  unfold Program.realizeFrontedPnl
  refine ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ => ms_ite (fun _ => ?_) (fun _ => ms_pure posPnl)
  exact ms_have <| ms_have <| ms_jp1 (d2 := 0) (fun _ =>
    ms_jp1 (d2 := 0) (fun _ =>
      ms_bind0 (ms_addU64At_pfl PflOff.capital hPNW (by decide) hP) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.totalPosPnl hMNW (by decide) hM) fun _ => ms_pure 0) fun _ hjp2 =>
    ms_ite (fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.insurance hMNW (by decide) hM) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ =>
      ms_bind0 (ms_addU64At_mkt MktOff.insFronted hMNW (by decide) hM) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    ms_ite (fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.realizedPool hMNW (by decide) hM) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) hjp1) fun _ => hjp1 ()

private theorem ms_realizeWinnerPnl {R : UInt64 → Prop} {dData mData fData posPnl curSlot : Ptr} (fh : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hP : ∀ x, PflMutSpan fData x → R x) :
    MemSpec R 8 (Program.realizeWinnerPnl dData mData fData posPnl curSlot fh) := by
  unfold Program.realizeWinnerPnl
  refine ms_ite (fun _ => ms_le (by omega) (ms_pure 0)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU8 mData _)) fun _ => ms_ite (fun _ => ?_) (fun _ => ?_)
  · exact ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ => ms_have <|
      ms_ite (fun _ => ms_le (by omega) (ms_pure posPnl)) fun _ =>
        ms_bind_r0 (ms_of_cfs (cfs_haircutPayoutU64 _ _ _)) fun _ =>
        ms_jp1 (d2 := 0) (fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.totalPosPnl hMNW (by decide) hM) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
          ms_jp1 (d2 := 0) (fun _ => ms_pure 0) fun _ hjp2 =>
            ms_ite (fun _ => ms_bind0 (ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) hM) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
        ms_ite (fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.realizedPool hMNW (by decide) hM) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ =>
          ms_bind0 (ms_addU64At_pfl PflOff.capital hPNW (by decide) hP) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) hjp1) fun _ => hjp1 ()
  · refine ms_ite (fun _ => ?_) (fun _ => ?_)
    · exact ms_bind_r0 (ms_of_cfs (cfs_haircutPayoutU64 _ _ _)) fun _ =>
        ms_jp1 (d2 := 0) (fun _ => ms_bind0 (ms_subU64At_mkt MktOff.totalPosPnl hMNW (by decide) hM) fun _ => ms_pure 0) fun _ hjp1 =>
        ms_ite (fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.realizedPool hMNW (by decide) hM) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ =>
          ms_bind0 (ms_addU64At_pfl PflOff.capital hPNW (by decide) hP) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) hjp1) fun _ => hjp1 ()
    · exact ms_bind0 (ms_of_cfs (cfs_loadU16 mData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
        ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU8 mData _)) fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
        ms_ite (fun _ =>
          ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ =>
          ms_jp1 (d2 := 0) (fun _ => ms_have (ms_realizeFrontedPnl hDNW hMNW hPNW hD hM hP)) fun _ hjp =>
          ms_ite (fun _ => ms_le (by omega) (ms_bind0 (ms_pure _) hjp)) fun _ =>
            ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) hjp)
          fun _ => ms_le (by omega) (ms_pure posPnl)

private theorem ms_writeOffShortfall {R : UInt64 → Prop} {mData sf : Ptr} (ab : Bool)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 0 (Program.writeOffShortfall mData sf ab) := by
  unfold Program.writeOffShortfall
  exact ms_ite (fun _ => ms_pure 0) fun _ =>
    ms_jp1 (d2 := 0) (fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
      ms_have <| ms_jp1 (d2 := 0) (fun _ =>
        ms_have <| ms_jp1 (d2 := 0) (fun _ => ms_pure _) fun _ hjp3 =>
          ms_ite (fun _ => ms_bind0 (ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) hM) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
        ms_ite (fun _ => ms_bind0 (ms_subU64At_mkt MktOff.insFronted hMNW (by decide) hM) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    ms_ite (fun _ => ms_bind0 (ms_fail _) hjp1) fun _ => hjp1 ()

private theorem ms_creditSatGain {R : UInt64 → Prop} {mData posPnl rawGain : Ptr}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 0 (Program.creditSatGain mData posPnl rawGain) := by
  unfold Program.creditSatGain
  exact ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)) fun _ =>
    ms_have <| ms_bind0 (ms_storeU64_mkt MktOff.totalPosPnl hMNW (by decide) hM) fun _ => ms_pure _

private theorem ms_settleFirewallLoss {R : UInt64 → Prop} {dData mData pData slotIdx posPnl loss : Ptr} (ab : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : slotIdx.toNat < 8)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hP : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 0 (Program.settleFirewallLoss dData mData pData (legPtrAt pData slotIdx) posPnl loss ab) := by
  unfold Program.settleFirewallLoss
  exact ms_have <| ms_have <| ms_jp1 (d2 := 0) (fun _ =>
    ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU64 pData _)) fun _ =>
    ms_have <| ms_jp1 (d2 := 0) (fun _ =>
      ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_have <| ms_jp1 (d2 := 0) (fun _ =>
        ms_bind0 (ms_writeOffShortfall ab hMNW hM) fun _ =>
        ms_have <| ms_jp1 (d2 := 0) (fun _ => ms_pure _) fun _ hjp4 =>
          ms_ite (fun _ =>
            ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ =>
            ms_bind0 (ms_creditMarketFromLoser hDNW hMNW hD hM) hjp4) fun _ => hjp4 ()) fun _ hjp3 =>
        ms_ite (fun _ =>
          ms_bind0 (ms_leg_storeU64 LegOff.lockedMm hPNW hIdx (by decide) hP) fun _ =>
          ms_bind0 (ms_subU64At_pfl PflOff.totalLockedMm hPNW (by decide) hP) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
      ms_ite (fun _ =>
        ms_bind0 (ms_storeU64_pfl PflOff.capital hPNW (by decide) hP) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    ms_ite (fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.totalPosPnl hMNW (by decide) hM) hjp1) fun _ => hjp1 ()

private theorem ms_settleAndRefreshLeg {R : UInt64 → Prop} {dData mData pData slotIdx curSlot : Ptr} (fh ab : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hIdx : slotIdx.toNat < 8)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hP : ∀ x, PflMutSpan pData x → R x) :
    MemSpec R 56 (Program.settleAndRefreshLeg dData mData pData slotIdx curSlot fh ab) := by
  unfold Program.settleAndRefreshLeg
  apply ms_have
  apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro posPnl0
  have hTail : ∀ (p sf : UInt64), MemSpec R 48 (do
      let __x ← Program.realizeWinnerPnl dData mData pData p curSlot fh
      have posPnl : UInt64 := __x
      storeU64 (legPtrAt pData slotIdx) LegOff.posPnl posPnl
      Program.syncLegMargins mData pData slotIdx curSlot
      pure sf) := by
    intro p sf
    apply ms_bind_le (d1 := 8) (d2 := 40) (by omega) (ms_realizeWinnerPnl fh hDNW hMNW hPNW hD hM hP); intro _
    apply ms_have
    apply ms_bind0 (ms_leg_storeU64 LegOff.posPnl hPNW hIdx (by decide) hP); intro _
    apply ms_bind_r0 (ms_syncLegMargins hPNW hIdx hP); intro _
    exact ms_pure sf
  apply ms_have
  apply ms_ite
  · intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)); intro kSide
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    have hInner : ∀ (p sf : UInt64), MemSpec R 48 (do
        let __r ← storeU64 (legPtrAt pData slotIdx) LegOff.entryK kSide
        (fun __r posPnl shortfall => do
          let __x ← Program.realizeWinnerPnl dData mData pData posPnl curSlot fh
          have posPnl : UInt64 := __x
          storeU64 (legPtrAt pData slotIdx) LegOff.posPnl posPnl
          Program.syncLegMargins mData pData slotIdx curSlot
          pure shortfall) __r p sf) := by
      intro p sf
      apply ms_bind0 (ms_leg_storeU64 LegOff.entryK hPNW hIdx (by decide) hP); intro _
      exact hTail p sf
    apply ms_have
    apply ms_ite
    · intro _
      apply ms_bind_le (d1 := 8) (d2 := 48) (by omega) (ms_of_cfs (cfs_mulDiv64Sat _ _ _)); intro _
      apply ms_bind0 (ms_creditSatGain hMNW hM); intro p'
      apply ms_have; exact hInner p' 0
    · intro _
      apply ms_ite
      · intro _
        apply ms_bind_le (d1 := 8) (d2 := 48) (by omega) (ms_of_cfs (cfs_mulDiv64CeilSat _ _ _)); intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)); intro _
        apply ms_bind0 (ms_settleFirewallLoss ab hDNW hMNW hPNW hIdx hD hM hP); intro pr
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 mData _)); intro _
        apply ms_have; apply ms_ite
        · intro _
          apply ms_bind0 (ms_storeU64_mkt MktOff.lastRampSlot hMNW (by decide) hM); intro _
          apply ms_have; apply ms_have; exact hInner pr.1 pr.2
        · intro _
          apply ms_have; apply ms_have; exact hInner pr.1 pr.2
      · intro _; exact ms_le (by omega) (hInner posPnl0 0)
  · intro _; exact ms_le (by omega) (hTail posPnl0 0)

private theorem ms_applyExecSpread {R : UInt64 → Prop} {mData fLData fSData qty execPrice : Ptr} (cl : Bool)
    (hLNW : fLData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hSNW : fSData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hPL : ∀ x, PflMutSpan fLData x → R x)
    (hPS : ∀ x, PflMutSpan fSData x → R x) :
    MemSpec R 16 (Program.applyExecSpread mData fLData fSData qty execPrice cl) := by
  unfold Program.applyExecSpread
  apply ms_ite (fun _ => ms_le (by omega) (ms_pure ())); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro markP
  apply ms_ite (fun _ => ms_le (by omega) (ms_pure ())); intro _
  dsimp only
  have hTail : MemSpec R 8 (do
      let spread ← mulDiv64Ceil qty (if execPrice > markP then execPrice - markP else markP - execPrice) POS_SCALE
      if spread > 0 then
        if execPrice > markP then do
          let cL ← loadU64 fLData PflOff.capital
          SolanaM.require (decide (cL ≥ spread)) PErr.insufficientFunds
          storeU64 fLData PflOff.capital (cL - spread)
          addU64At fSData PflOff.capital spread
        else do
          let cS ← loadU64 fSData PflOff.capital
          SolanaM.require (decide (cS ≥ spread)) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cS - spread)
          addU64At fLData PflOff.capital spread
      else pure ()) := by
    apply ms_bind_r0 (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)); intro _
    apply ms_ite _ (fun _ => ms_pure ()); intro _
    apply ms_ite
    · intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
      apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_storeU64_pfl PflOff.capital hLNW (by decide) hPL); intro _
      exact ms_addU64At_pfl PflOff.capital hSNW (by decide) hPS
    · intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
      apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_storeU64_pfl PflOff.capital hSNW (by decide) hPS); intro _
      exact ms_addU64At_pfl PflOff.capital hLNW (by decide) hPL
  apply ms_ite _ (fun _ => ms_le (by omega) hTail); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
  apply ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)); intro _
  apply ms_req_bind _ _; intro _
  exact hTail

private theorem ms_creditTradeFee {R : UInt64 → Prop} {dData mData totalFee : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 8 (Program.creditTradeFee dData mData totalFee) := by
  unfold Program.creditTradeFee
  apply ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rewBps
  dsimp only
  have hAfterRew : ∀ rewFee : UInt64, MemSpec R 0 (do
      let remFee := totalFee - rewFee
      if remFee > 0 then do
        if (← loadU64 mData MktOff.fundingCfg) != 0 then
          addU64At dData DexOff.totalSurplus remFee
        else do
          addU64At mData MktOff.insurance remFee
          addU64At dData DexOff.totalInsurance remFee
      if rewFee > 0 then do
        addU64At mData MktOff.rewardAccrued rewFee
        addU64At dData DexOff.totalRewards rewFee) := by
    intro rewFee
    dsimp only
    have hRew : MemSpec R 0 (if rewFee > 0 then do
        addU64At mData MktOff.rewardAccrued rewFee
        addU64At dData DexOff.totalRewards rewFee else pure ()) := by
      apply ms_ite _ (fun _ => ms_pure ()); intro _
      apply ms_bind0 (ms_addU64At_mkt MktOff.rewardAccrued hMNW (by decide) hM); intro _
      exact ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)
    apply ms_ite _ (fun _ => hRew); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_ite
    · intro _; exact ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ => hRew
    · intro _
      apply ms_bind0 (ms_addU64At_mkt MktOff.insurance hMNW (by decide) hM); intro _
      exact ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD)) fun _ => hRew
  apply ms_ite
  · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure 0) hAfterRew)
  · intro _; exact ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) hAfterRew

private theorem ms_updatePremiumEwma {R : UInt64 → Prop} {mData qty ep mp oiRef fee : Ptr}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hM : ∀ x, MktMutSpan mData x → R x) :
    MemSpec R 24 (Program.updatePremiumEwma mData qty ep mp oiRef fee) := by
  unfold Program.updatePremiumEwma
  apply ms_ite (fun _ => ms_le (by omega) (ms_pure ())); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
  apply ms_ite (fun _ => ms_le (by omega) (ms_pure ())); intro _
  let isPos := ep >= mp
  let pDiff := if isPos then ep - mp else mp - ep
  change MemSpec R 24 (do
    let rawSample ← mulDiv64 pDiff POS_SCALE mp
    let maxPremE6 := (← loadU64 mData MktOff.maxMoveBps) * 100
    let sampleMag := if rawSample < maxPremE6 then rawSample else maxPremE6
    let sampleBiased := if isPos then PREM_ZERO + sampleMag else PREM_ZERO - sampleMag
    let rawW ← mulDiv64 qty POS_SCALE oiRef
    let wE6 := if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6
    if wE6 == 0 then return ()
    let curBiased ← loadU64 mData MktOff.premiumEwma
    let cur := if curBiased == 0 then PREM_ZERO else curBiased
    let nextBiased ←
      if sampleBiased >= cur then do
        let step ← mulDiv64 (sampleBiased - cur) wE6 POS_SCALE; pure (cur + step)
      else do
        let step ← mulDiv64 (cur - sampleBiased) wE6 POS_SCALE; pure (cur - step)
    storeU64 mData MktOff.premiumEwma nextBiased)
  apply ms_bind_le (d1 := 8) (d2 := 16) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)); intro rawSample
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mmBps
  let sampleMag := if rawSample < mmBps * 100 then rawSample else mmBps * 100
  let sampleBiased := if isPos then PREM_ZERO + sampleMag else PREM_ZERO - sampleMag
  apply ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)); intro rawW
  let wE6 := if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6
  apply ms_ite (fun _ => ms_le (by omega) (ms_pure ())); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro curBiased
  let cur := if curBiased == 0 then PREM_ZERO else curBiased
  change MemSpec R 8 (if sampleBiased >= cur then
      (mulDiv64 (sampleBiased - cur) wE6 POS_SCALE >>= fun step => pure (cur + step) >>= fun nb => storeU64 mData MktOff.premiumEwma nb)
    else
      (mulDiv64 (cur - sampleBiased) wE6 POS_SCALE >>= fun step => pure (cur - step) >>= fun nb => storeU64 mData MktOff.premiumEwma nb))
  apply ms_ite
  · intro _; exact ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ => ms_bind0 (ms_pure _) fun _ => ms_storeU64_mkt MktOff.premiumEwma hMNW (by decide) hM
  · intro _; exact ms_bind_r0 (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ => ms_bind0 (ms_pure _) fun _ => ms_storeU64_mkt MktOff.premiumEwma hMNW (by decide) hM

private theorem ms_validateMatcherHeader {R : UInt64 → Prop} (mcData reqSeq : Ptr) :
    MemSpec R 0 (Program.validateMatcherHeader mcData reqSeq) := by
  unfold Program.validateMatcherHeader
  exact ms_bind0 (ms_of_cfs (cfs_loadU32 _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU32 _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_of_cfs (cfs_require _ _)

private theorem ms_validateMatcherLeg {R : UInt64 → Prop} (legRetPtr maxQty limitPrice : Ptr) (tib : UInt8) :
    MemSpec R 0 (Program.validateMatcherLeg legRetPtr maxQty limitPrice tib) := by
  intro s a s' _ _ hOk
  have hEq := (T3.validateMatcherLeg_enforces_limit hOk).1
  subst hEq; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem findOrAllocLegSlot_lt8 {pData mktKey mid : Ptr} {s s' : SvmState} {idx : UInt64}
    (h : Program.findOrAllocLegSlot pData mktKey mid s = .ok idx s') : idx.toNat < 8 := by
  unfold Program.findOrAllocLegSlot at h
  obtain ⟨ex, s1, _, h⟩ := bind_ok_elim h
  by_cases hlt : ex < MAX_LEGS
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, s2, _, h⟩ := bind_ok_elim h; cases h; exact UInt64.lt_iff_toNat_lt.mp hlt
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨emp, _, _, h⟩ := bind_ok_elim h
    obtain ⟨_, _, hReq, h⟩ := bind_ok_elim h; have ⟨hb, _⟩ := UserSecurity.require_ok_elim hReq
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
    cases h; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)

private theorem ms_findAllocBind {R : UInt64 → Prop} {pData mktKey mid : Ptr} {d : Nat} {α : Type}
    {f : UInt64 → SolanaM α} (hPNW : pData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hP : ∀ x, PflMutSpan pData x → R x) (hf : ∀ idx, idx.toNat < 8 → MemSpec R d (f idx)) :
    MemSpec R d (Program.findOrAllocLegSlot pData mktKey mid >>= f) :=
  fun s v s'' hLo hHi hOk => by
    obtain ⟨idx, s1, h1, h2⟩ := bind_ok_elim hOk
    have ⟨hC1, hLe1, hDr1, hM1⟩ := ms_findOrAllocLegSlot hPNW hP s idx s1 (Nat.zero_le _) hHi h1
    have ⟨hC2, hLe2, hDr2, hM2⟩ := hf idx (findOrAllocLegSlot_lt8 h1) s1 v s'' (by omega) (Nat.le_trans hLe1 hHi) h2
    exact ⟨hC2.trans hC1, Nat.le_trans hLe2 hLe1, by omega, fun x hx hN => (hM2 x hx hN).trans (hM1 x hx hN)⟩

private theorem ms_tradeCore {R : UInt64 → Prop} {dData mData fLData fSData argsPtr : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hPL : ∀ x, PflMutSpan fLData x → R x)
    (hPS : ∀ x, PflMutSpan fSData x → R x) :
    MemSpec R 1024 (Program.tradeCore dData mData fLData fSData argsPtr) := by
  have hLNW' := Nat.le_of_lt hLNW
  have hSNW' := Nat.le_of_lt hSNW
  unfold Program.tradeCore
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mktKeyPtr
  apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro mode
  apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro allowWideClose
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro qty
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro execPrice
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro freshCtx
  apply ms_req_bind _ _; intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro st
  apply ms_bind_le (d1 := 40) (d2 := 984) (by omega) (ms_of_cfs cfs_getClockSlot); intro curSlot
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
  have hLog : MemSpec R 0 (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _)
  dsimp only
  apply ms_ite
  · -- mode == 0
    intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_checkOracleFresh _ _)); intro _
    apply ms_findAllocBind hLNW' hPL; intro slotL hLtL
    apply ms_findAllocBind hSNW' hPS; intro slotS hLtS
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro sL
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro sS
    apply ms_req_bind _ _; intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 56) (d2 := 928) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hLNW' hLtL hD hM hPL); intro _
    apply ms_bind_le (d1 := 56) (d2 := 872) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hSNW' hLtS hD hM hPS); intro _
    apply ms_bind_le (d1 := 16) (d2 := 856) (by omega) (ms_applyExecSpread true hLNW' hSNW' hPL hPS); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro oiL'
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro oiS'
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro markP
    apply ms_bind_le (d1 := 8) (d2 := 848) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)); intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 8) (d2 := 840) (by omega) (ms_postAdlRawAddU64 _ _ _); intro rawAddL
    apply ms_bind_le (d1 := 8) (d2 := 832) (by omega) (ms_postAdlRawAddU64 _ _ _); intro rawAddS
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro rL'
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro rS'
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind_le (d1 := 16) (d2 := 816) (by omega) (ms_of_cfs (cfs_computeMarginReq _ _ _)); intro fee
    have hAfterFee : MemSpec R 784 (do
        if sL == SIDE_FLAT then
          storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_LONG
          storeU64 (legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong)
          addU64At mData MktOff.activeLegs 1
        if sS == SIDE_FLAT then
          storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_SHORT
          storeU64 (legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
          addU64At mData MktOff.activeLegs 1
        addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL
        addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL')
        storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
        syncLegMargins mData fLData slotL curSlot
        syncLegMargins mData fSData slotS curSlot
        requirePortfolioIm fLData freshCtx curSlot
        requirePortfolioIm fSData freshCtx curSlot
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      have hRest : MemSpec R 784 (do
          addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL')
          storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          syncLegMargins mData fLData slotL curSlot
          syncLegMargins mData fSData slotS curSlot
          requirePortfolioIm fLData freshCtx curSlot
          requirePortfolioIm fSData freshCtx curSlot
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        apply ms_bind0 (ms_leg_addU64At LegOff.rawBasis hLNW' hLtL (by decide) hPL); intro _
        apply ms_bind0 (ms_leg_addU64At LegOff.rawBasis hSNW' hLtS (by decide) hPS); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.oiLong hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.oiShort hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisLong hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisShort hMNW (by decide) hM); intro _
        apply ms_bind_le (d1 := 8) (d2 := 776) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.adlLong hMNW (by decide) hM); intro _
        apply ms_bind_le (d1 := 8) (d2 := 768) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.adlShort hMNW (by decide) hM); intro _
        apply ms_bind_le (d1 := 40) (d2 := 728) (by omega) (ms_syncLegMargins hLNW' hLtL hPL); intro _
        apply ms_bind_le (d1 := 40) (d2 := 688) (by omega) (ms_syncLegMargins hSNW' hLtS hPS); intro _
        apply ms_bind_le (d1 := 192) (d2 := 496) (by omega) (ms_of_cfs (cfs_requirePortfolioIm _ _ _)); intro _
        apply ms_bind_le (d1 := 192) (d2 := 304) (by omega) (ms_of_cfs (cfs_requirePortfolioIm _ _ _)); intro _
        exact ms_le (by omega) hLog
      have hAfterL : MemSpec R 784 (do
          if sS == SIDE_FLAT then
            storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            storeU64 (legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
            addU64At mData MktOff.activeLegs 1
          addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL')
          storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          syncLegMargins mData fLData slotL curSlot
          syncLegMargins mData fSData slotS curSlot
          requirePortfolioIm fLData freshCtx curSlot
          requirePortfolioIm fSData freshCtx curSlot
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        dsimp only; apply ms_ite _ (fun _ => hRest); intro _
        apply ms_bind0 (ms_leg_storeU8 LegOff.side hSNW' hLtS (by decide) hPS); intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
        apply ms_bind0 (ms_leg_storeU64 LegOff.entryK hSNW' hLtS (by decide) hPS); intro _
        exact ms_bind0 (ms_addU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hRest
      dsimp only; apply ms_ite _ (fun _ => hAfterL); intro _
      apply ms_bind0 (ms_leg_storeU8 LegOff.side hLNW' hLtL (by decide) hPL); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
      apply ms_bind0 (ms_leg_storeU64 LegOff.entryK hLNW' hLtL (by decide) hPL); intro _
      exact ms_bind0 (ms_addU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hAfterL
    apply ms_ite _ (fun _ => ms_le (by omega) hAfterFee); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_storeU64_pfl PflOff.capital hLNW' (by decide) hPL); intro _
    apply ms_bind0 (ms_storeU64_pfl PflOff.capital hSNW' (by decide) hPS); intro _
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro _
    apply ms_bind_le (d1 := 8) (d2 := 808) (by omega) (ms_creditTradeFee hDNW hMNW hD hM); intro _
    exact ms_bind_le (d1 := 24) (d2 := 784) (by omega) (ms_updatePremiumEwma hMNW hM) fun _ => hAfterFee
  · intro _
    apply ms_ite
    · -- mode == 1
      intro _
      apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fLData mid 8 0 (by decide))); intro slotL
      apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fSData mid 8 0 (by decide))); intro slotS
      apply ms_req_bind _ _; intro hLS
      have hLtL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hLS).1)
      have hLtS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hLS).2)
      apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
      apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
      apply ms_req_bind _ _; intro _
      apply ms_bind_le (d1 := 56) (d2 := 928) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hLNW' hLtL hD hM hPL); intro _
      apply ms_bind_le (d1 := 56) (d2 := 872) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hSNW' hLtS hD hM hPS); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiL
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiS
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rLegL
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rLegS
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rMktL
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rMktS
      apply ms_req_bind _ _; intro _
      have hAfterCaps : ∀ (capL capS : UInt64), MemSpec R 856 (do
          SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
          let redL ← proportionalRawRedU64 qty rLegL rMktL oiL
          let redS ← proportionalRawRedU64 qty rLegS rMktS oiS
          SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
          let oiL' := oiL - qty; let oiS' := oiS - qty
          let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
          SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL')
          storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
          let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
          storeU64 (legPtrAt fLData slotL) LegOff.rawBasis rLegL'
          storeU64 (legPtrAt fSData slotS) LegOff.rawBasis rLegS'
          if rLegL' == 0 then storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          if rLegS' == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotL curSlot
          syncLegMargins mData fSData slotS curSlot
          applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot
            else requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotL
          freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capL capS => by
        apply ms_req_bind _ _; intro _
        apply ms_bind_le (d1 := 8) (d2 := 848) (by omega) (ms_proportionalRawRedU64 _ _ _ _); intro redL
        apply ms_bind_le (d1 := 8) (d2 := 840) (by omega) (ms_proportionalRawRedU64 _ _ _ _); intro redS
        apply ms_req_bind _ _; intro _
        apply ms_req_bind _ _; intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.oiLong hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.oiShort hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisLong hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisShort hMNW (by decide) hM); intro _
        apply ms_bind_le (d1 := 8) (d2 := 832) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.adlLong hMNW (by decide) hM); intro _
        apply ms_bind_le (d1 := 8) (d2 := 824) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
        apply ms_bind0 (ms_storeU64_mkt MktOff.adlShort hMNW (by decide) hM); intro _
        apply ms_bind0 (ms_leg_storeU64 LegOff.rawBasis hLNW' hLtL (by decide) hPL); intro _
        apply ms_bind0 (ms_leg_storeU64 LegOff.rawBasis hSNW' hLtS (by decide) hPS); intro _
        have hEnd1 : MemSpec R 824 (do
            syncLegMargins mData fLData slotL curSlot
            syncLegMargins mData fSData slotS curSlot
            applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
            let markP ← loadU64 mData MktOff.markPrice
            if execPrice != 0 && execPrice != markP then
              if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot
              else requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotL
            freeLegIfEmpty fSData slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
          apply ms_bind_le (d1 := 40) (d2 := 784) (by omega) (ms_syncLegMargins hLNW' hLtL hPL); intro _
          apply ms_bind_le (d1 := 40) (d2 := 744) (by omega) (ms_syncLegMargins hSNW' hLtS hPS); intro _
          apply ms_bind_le (d1 := 16) (d2 := 728) (by omega) (ms_applyExecSpread _ hSNW' hLNW' hPS hPL); intro _
          apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
          have hFree : MemSpec R 0 (do
              freeLegIfEmpty fLData slotL
              freeLegIfEmpty fSData slotS
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
            ms_bind0 (ms_freeLegIfEmpty hLNW hLtL hPL) fun _ => ms_bind0 (ms_freeLegIfEmpty hSNW hLtS hPS) fun _ => hLog
          dsimp only
          apply ms_ite _ (fun _ => ms_le (by omega) hFree); intro _
          apply ms_ite
          · intro _; exact ms_le (by omega) (ms_bind_r0 (ms_of_cfs (cfs_requirePortfolioIm _ _ _)) fun _ => hFree)
          · intro _; exact ms_le (by omega) (ms_bind_r0 (ms_of_cfs (cfs_requirePortfolioIm _ _ _)) fun _ => hFree)
        have hAfterRL : MemSpec R 824 (do
            if rLegS - redS == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fLData slotL curSlot
            syncLegMargins mData fSData slotS curSlot
            applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
            let markP ← loadU64 mData MktOff.markPrice
            if execPrice != 0 && execPrice != markP then
              if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot
              else requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotL
            freeLegIfEmpty fSData slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
          dsimp only; apply ms_ite _ (fun _ => hEnd1); intro _
          apply ms_bind0 (ms_leg_storeU8 LegOff.side hSNW' hLtS (by decide) hPS); intro _
          exact ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hEnd1
        dsimp only; apply ms_ite _ (fun _ => hAfterRL); intro _
        apply ms_bind0 (ms_leg_storeU8 LegOff.side hLNW' hLtL (by decide) hPL); intro _
        exact ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hAfterRL
      have hAfterCapL : ∀ capL : UInt64, MemSpec R 864 (do
          let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
            else do let q ← mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
          SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
          let redL ← proportionalRawRedU64 qty rLegL rMktL oiL
          let redS ← proportionalRawRedU64 qty rLegS rMktS oiS
          SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
          let oiL' := oiL - qty; let oiS' := oiS - qty
          let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
          SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL')
          storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
          let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
          storeU64 (legPtrAt fLData slotL) LegOff.rawBasis rLegL'
          storeU64 (legPtrAt fSData slotS) LegOff.rawBasis rLegS'
          if rLegL' == 0 then storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          if rLegS' == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotL curSlot
          syncLegMargins mData fSData slotS curSlot
          applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot
            else requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotL
          freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capL => by
        dsimp only; apply ms_ite
        · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) (hAfterCaps capL))
        · intro _; exact ms_bind_le (d1 := 8) (d2 := 856) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_bind0 (ms_pure _) (hAfterCaps capL)
      apply ms_ite
      · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hAfterCapL)
      · intro _; exact ms_bind_le (d1 := 8) (d2 := 864) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_bind0 (ms_pure _) hAfterCapL
    · intro _
      apply ms_ite _ (fun _ => ms_le (by omega) (ms_bind0 (ms_fail _) fun _ => hLog))
      -- mode == 2 || mode == 3
      intro _
      apply ms_req_bind _ _; intro _
      have hAfterOrac : MemSpec R 984 (do
          let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
          let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
          let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
          SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
          let slotSell ← findLegLoop fLData mid 0
          SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
          let lpSell := legPtrAt fLData slotSell
          requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
          SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
          let slotBuy ← findOrAllocLegSlot fSData mktKeyPtr mid
          let lpBuy := legPtrAt fSData slotBuy
          let sBuy ← loadU8 lpBuy LegOff.side
          SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
          let _ ← settleAndRefreshLeg dData mData fLData slotSell curSlot false false
          let _ ← settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
          let rSell ← loadU64 lpSell LegOff.rawBasis
          SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
          let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide)
            else do let q ← mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
          SolanaM.require (qty <= capSell) PErr.invalidParams
          let rawXfer ← proportionalRawRedU64 qty rSell rMktSide oiSide
          SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
          let rSell' := rSell - rawXfer
          storeU64 lpSell LegOff.rawBasis rSell'
          if rSell' == 0 then storeU8 lpSell LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotSell curSlot
          if mode == 2 then applyExecSpread mData fSData fLData qty execPrice
          else applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice
          let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            creditTradeFee dData mData fee
            updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then
            storeU8 lpBuy LegOff.side targetSide
            storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
            addU64At mData MktOff.activeLegs 1
          addU64At lpBuy LegOff.rawBasis rawXfer
          syncLegMargins mData fSData slotBuy curSlot
          requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then
            let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
            if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotSell
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        dsimp only
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiSide
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rMktSide
        apply ms_req_bind _ _; intro _
        apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fLData mid 8 0 (by decide))); intro slotSell
        apply ms_req_bind _ _; intro hLtSellB
        have hLtSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtSellB)
        apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
        apply ms_req_bind _ _; intro _
        apply ms_findAllocBind hSNW' hPS; intro slotBuy hLtBuy
        apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro sBuy
        apply ms_req_bind _ _; intro _
        apply ms_bind_le (d1 := 56) (d2 := 928) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hLNW' hLtSell hD hM hPL); intro _
        apply ms_bind_le (d1 := 56) (d2 := 872) (by omega) (ms_settleAndRefreshLeg false false hDNW hMNW hSNW' hLtBuy hD hM hPS); intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rSell
        apply ms_req_bind _ _; intro _
        have hAfterCapSell : ∀ capSell : UInt64, MemSpec R 864 (do
            SolanaM.require (qty <= capSell) PErr.invalidParams
            let rawXfer ← proportionalRawRedU64 qty rSell rMktSide oiSide
            SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
            let rSell' := rSell - rawXfer
            storeU64 (legPtrAt fLData slotSell) LegOff.rawBasis rSell'
            if rSell' == 0 then storeU8 (legPtrAt fLData slotSell) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fLData slotSell curSlot
            if mode == 2 then applyExecSpread mData fSData fLData qty execPrice
            else applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
            if fee > 0 then
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (cBuy >= fee) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              creditTradeFee dData mData fee
              updatePremiumEwma mData qty execPrice markP oiSide fee
            if sBuy == SIDE_FLAT then
              storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
              storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
              addU64At mData MktOff.activeLegs 1
            addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
            syncLegMargins mData fSData slotBuy curSlot
            requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then
              let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
              if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotSell
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capSell => by
          apply ms_req_bind _ _; intro _
          apply ms_bind_le (d1 := 8) (d2 := 856) (by omega) (ms_proportionalRawRedU64 _ _ _ _); intro rawXfer
          apply ms_req_bind _ _; intro _
          apply ms_bind0 (ms_leg_storeU64 LegOff.rawBasis hLNW' hLtSell (by decide) hPL); intro _
          have hAfterSell0 : MemSpec R 856 (do
              syncLegMargins mData fLData slotSell curSlot
              if mode == 2 then applyExecSpread mData fSData fLData qty execPrice
              else applyExecSpread mData fLData fSData qty execPrice
              let markP ← loadU64 mData MktOff.markPrice
              let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
              if fee > 0 then
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                creditTradeFee dData mData fee
                updatePremiumEwma mData qty execPrice markP oiSide fee
              if sBuy == SIDE_FLAT then
                storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                addU64At mData MktOff.activeLegs 1
              addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              syncLegMargins mData fSData slotBuy curSlot
              requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then
                let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
              freeLegIfEmpty fLData slotSell
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
            apply ms_bind_le (d1 := 40) (d2 := 816) (by omega) (ms_syncLegMargins hLNW' hLtSell hPL); intro _
            have hAfterSp : MemSpec R 800 (do
                let markP ← loadU64 mData MktOff.markPrice
                let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
                if fee > 0 then
                  let cBuy ← loadU64 fSData PflOff.capital
                  SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee)
                  creditTradeFee dData mData fee
                  updatePremiumEwma mData qty execPrice markP oiSide fee
                if sBuy == SIDE_FLAT then
                  storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                  storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                  addU64At mData MktOff.activeLegs 1
                addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                syncLegMargins mData fSData slotBuy curSlot
                requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                freeLegIfEmpty fLData slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
              apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro markP
              apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
              apply ms_bind_le (d1 := 16) (d2 := 784) (by omega) (ms_of_cfs (cfs_computeMarginReq _ _ _)); intro fee
              have hAfterFee2 : MemSpec R 752 (do
                  if sBuy == SIDE_FLAT then
                    storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                    storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                    addU64At mData MktOff.activeLegs 1
                  addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                  syncLegMargins mData fSData slotBuy curSlot
                  requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != markP then
                    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                    if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                  freeLegIfEmpty fLData slotSell
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
                have hAfterBuy0 : MemSpec R 752 (do
                    addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                    syncLegMargins mData fSData slotBuy curSlot
                    requirePortfolioIm fSData freshCtx curSlot
                    if execPrice != 0 && execPrice != markP then
                      let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                      if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                    freeLegIfEmpty fLData slotSell
                    log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
                  apply ms_bind0 (ms_leg_addU64At LegOff.rawBasis hSNW' hLtBuy (by decide) hPS); intro _
                  apply ms_bind_le (d1 := 40) (d2 := 712) (by omega) (ms_syncLegMargins hSNW' hLtBuy hPS); intro _
                  apply ms_bind_le (d1 := 192) (d2 := 520) (by omega) (ms_of_cfs (cfs_requirePortfolioIm _ _ _)); intro _
                  have hFree2 : MemSpec R 0 (do freeLegIfEmpty fLData slotSell; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
                    ms_bind0 (ms_freeLegIfEmpty hLNW hLtSell hPL) fun _ => hLog
                  dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) hFree2); intro _
                  apply ms_ite _ (fun _ => ms_le (by omega) hFree2); intro _
                  exact ms_le (by omega) (ms_bind_r0 (ms_of_cfs (cfs_requirePortfolioIm _ _ _)) fun _ => hFree2)
                dsimp only; apply ms_ite _ (fun _ => hAfterBuy0); intro _
                apply ms_bind0 (ms_leg_storeU8 LegOff.side hSNW' hLtBuy (by decide) hPS); intro _
                apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
                apply ms_bind0 (ms_leg_storeU64 LegOff.entryK hSNW' hLtBuy (by decide) hPS); intro _
                exact ms_bind0 (ms_addU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hAfterBuy0
              dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) hAfterFee2); intro _
              apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
              apply ms_req_bind _ _; intro _
              apply ms_bind0 (ms_storeU64_pfl PflOff.capital hSNW' (by decide) hPS); intro _
              apply ms_bind_le (d1 := 8) (d2 := 776) (by omega) (ms_creditTradeFee hDNW hMNW hD hM); intro _
              exact ms_bind_le (d1 := 24) (d2 := 752) (by omega) (ms_updatePremiumEwma hMNW hM) fun _ => hAfterFee2
            dsimp only; apply ms_ite
            · intro _; exact ms_bind_le (d1 := 16) (d2 := 800) (by omega) (ms_applyExecSpread true hSNW' hLNW' hPS hPL) fun _ => hAfterSp
            · intro _; exact ms_bind_le (d1 := 16) (d2 := 800) (by omega) (ms_applyExecSpread true hLNW' hSNW' hPL hPS) fun _ => hAfterSp
          dsimp only; apply ms_ite _ (fun _ => hAfterSell0); intro _
          apply ms_bind0 (ms_leg_storeU8 LegOff.side hLNW' hLtSell (by decide) hPL); intro _
          exact ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hAfterSell0
        apply ms_ite
        · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hAfterCapSell)
        · intro _; exact ms_bind_le (d1 := 8) (d2 := 864) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun _ => ms_bind0 (ms_pure _) hAfterCapSell
      apply ms_ite _ (fun _ => hAfterOrac); intro _
      exact ms_bind0 (ms_of_cfs (cfs_checkOracleFresh _ _)) fun _ => hAfterOrac

private theorem ms_tradeNettedCore {R : UInt64 → Prop} {dData mData fBData fSData argsPtr : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hBNW : fBData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x)
    (hPB : ∀ x, PflMutSpan fBData x → R x)
    (hPS : ∀ x, PflMutSpan fSData x → R x) :
    MemSpec R 3200 (Program.tradeNettedCore dData mData fBData fSData argsPtr) := by
  unfold Program.tradeNettedCore
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAlign40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mktKeyPtr
  apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro allowWideClose
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro qty
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro execPrice
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro freshCtx
  apply ms_req_bind _ _; intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
  apply ms_bind_le (d1 := 8) (d2 := 3192) (by omega) (ms_legCloseCapU64 _ _ _ _); intro closeB
  apply ms_bind_le (d1 := 8) (d2 := 3184) (by omega) (ms_legCloseCapU64 _ _ _ _); intro closeS
  apply ms_le (d1 := (((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat + 3144)) (by rw [hAlign40]; omega)
  apply ms_stackAlloc_bind 40; intro subArgs hSubB
  rw [hAlign40] at hSubB
  have hSt8 : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → MemSpec R 0 (storeU64 subArgs off v) :=
    fun off v h => ms_of_cfs (cfs_storeU64_stack (by omega))
  have hSt1 : ∀ (off : UInt64) (v : UInt8), off.toNat + 1 ≤ 40 → MemSpec R 0 (storeU8 subArgs off v) :=
    fun off v h => ms_of_cfs (cfs_storeU8_stack (by omega))
  apply ms_bind0 (hSt8 0 _ (by decide)); intro _
  apply ms_bind0 (hSt8 24 _ (by decide)); intro _
  apply ms_bind0 (hSt8 32 _ (by decide)); intro _
  have hRem2 : ∀ r2 : UInt64, MemSpec R 1024 (if r2 > 0 then do
      storeU64 subArgs 8 0; storeU64 subArgs 16 r2; tradeCore dData mData fBData fSData subArgs else pure ()) := fun r2 => by
    apply ms_ite _ (fun _ => ms_le (by omega) (ms_pure ())); intro _
    apply ms_bind0 (hSt8 8 _ (by decide)); intro _
    apply ms_bind0 (hSt8 16 _ (by decide)); intro _
    exact ms_tradeCore hDNW hMNW hBNW hSNW hD hM hPB hPS
  have hAfterBoth : MemSpec R 2080 (do
      let rem1 := qty - (if qty < (if closeB < closeS then closeB else closeS) then qty else (if closeB < closeS then closeB else closeS))
      let mut rem2 := rem1
      if rem1 > 0 then
        let remS ← legCloseCapU64 mData fSData mid SIDE_LONG
        let remB ← legCloseCapU64 mData fBData mid SIDE_SHORT
        if remS > 0 then
          let cHo := if rem1 < remS then rem1 else remS
          storeU64 subArgs 8 2; storeU64 subArgs 16 cHo
          tradeCore dData mData fSData fBData subArgs
          rem2 := rem1 - cHo
        else if remB > 0 then
          let cHo := if rem1 < remB then rem1 else remB
          storeU64 subArgs 8 3; storeU64 subArgs 16 cHo
          tradeCore dData mData fBData fSData subArgs
          rem2 := rem1 - cHo
      if rem2 > 0 then storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; tradeCore dData mData fBData fSData subArgs) := by
    dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) (hRem2 _)); intro _
    apply ms_bind_le (d1 := 8) (d2 := 2072) (by omega) (ms_legCloseCapU64 _ _ _ _); intro remS
    apply ms_bind_le (d1 := 8) (d2 := 2064) (by omega) (ms_legCloseCapU64 _ _ _ _); intro remB
    apply ms_ite
    · intro _
      apply ms_bind0 (hSt8 8 _ (by decide)); intro _
      apply ms_bind0 (hSt8 16 _ (by decide)); intro _
      exact ms_bind_le (d1 := 1024) (d2 := 1040) (by omega) (ms_tradeCore hDNW hMNW hSNW hBNW hD hM hPS hPB) fun _ => ms_le (by omega) (hRem2 _)
    · intro _; apply ms_ite _ (fun _ => ms_le (by omega) (hRem2 _)); intro _
      apply ms_bind0 (hSt8 8 _ (by decide)); intro _
      apply ms_bind0 (hSt8 16 _ (by decide)); intro _
      exact ms_bind_le (d1 := 1024) (d2 := 1040) (by omega) (ms_tradeCore hDNW hMNW hBNW hSNW hD hM hPB hPS) fun _ => ms_le (by omega) (hRem2 _)
  dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) hAfterBoth); intro _
  apply ms_bind0 (hSt8 8 _ (by decide)); intro _
  apply ms_bind0 (hSt1 9 _ (by decide)); intro _
  apply ms_bind0 (hSt8 16 _ (by decide)); intro _
  exact ms_bind_le (d1 := 1024) (d2 := 2120) (by omega) (ms_tradeCore hDNW hMNW hSNW hBNW hD hM hPS hPB) fun _ => ms_le (by omega) hAfterBoth

/-! ===========================================================================
    SECTION 4: PROTECTED-BYTE DISJOINTNESS & ALL 24 OPCODE DISCHARGES
    =========================================================================== -/

private def ProtectedByte (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (progId : Pubkey)
    (j : Nat) (hj : j < metas.length)
    (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (x : UInt64) : Prop :=
  let acct := c.acctOrEmpty (metas[j]'hj).key
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  acct.owner = progId ∧
  ((acct.data.size = MktOff.size.toNat ∧ byteArrayReadU32 acct.data 0 = MAGIC_MARKET ∧
      (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨
       ∃ i, i < MktOff.size.toNat ∧ MktBirthParamOff i ∧ x = AccountView.dataPtr p + UInt64.ofNat i)) ∨
   (acct.data.size = MktOff.size.toNat ∧ byteArrayReadU32 acct.data 0 = MAGIC_CLOSED ∧
      (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) MktOff.size.toNat x)) ∨
   (acct.data.size = PflOff.size.toNat ∧ byteArrayReadU32 acct.data 0 = MAGIC_PORTFOLIO ∧
      byteArrayReadPubkey acct.data PflOff.owner.toNat ∉ signers ∧
      (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨
       ∃ i, i < PflOff.size.toNat ∧ PflFrozenOff i ∧ x = AccountView.dataPtr p + UInt64.ofNat i)) ∨
   (acct.data.size = InsOff.size.toNat ∧ byteArrayReadU32 acct.data 0 = MAGIC_INSURANCE ∧
      byteArrayReadPubkey acct.data InsOff.owner.toNat ∉ signers ∧
      (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) InsOff.size.toNat x)))

private theorem dispatchSlotPres_of_prot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (h : ∀ j hj hnd x, ProtectedByte c metas signers progId j hj hnd x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    DispatchSlotPres c metas signers ix progId sPost :=
  ⟨fun j hj hnd hO hS hM =>
     ⟨fun x hx => h j hj hnd x ⟨hO, Or.inl ⟨hS, hM, Or.inl hx⟩⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inl ⟨hS, hM, Or.inr (Or.inl hx)⟩⟩,
      Or.inl fun i hi hB => h j hj hnd _ ⟨hO, Or.inl ⟨hS, hM, Or.inr (Or.inr ⟨i, hi, hB, rfl⟩)⟩⟩⟩,
   fun j hj hnd hO hS hM =>
     ⟨fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inl ⟨hS, hM, Or.inl hx⟩)⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inl ⟨hS, hM, Or.inr (Or.inl hx)⟩)⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inl ⟨hS, hM, Or.inr (Or.inr hx)⟩)⟩⟩,
   fun j hj hnd hO hS hM hNS =>
     ⟨fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inr (Or.inl ⟨hS, hM, hNS, Or.inl hx⟩))⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inr (Or.inl ⟨hS, hM, hNS, Or.inr (Or.inl hx)⟩))⟩,
      fun i hi hF => h j hj hnd _ ⟨hO, Or.inr (Or.inr (Or.inl ⟨hS, hM, hNS, Or.inr (Or.inr ⟨i, hi, hF, rfl⟩)⟩))⟩⟩,
   fun j hj hnd hO hS hM hNS =>
     ⟨fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inr (Or.inr ⟨hS, hM, hNS, Or.inl hx⟩))⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inr (Or.inr ⟨hS, hM, hNS, Or.inr (Or.inl hx)⟩))⟩,
      fun x hx => h j hj hnd x ⟨hO, Or.inr (Or.inr (Or.inr ⟨hS, hM, hNS, Or.inr (Or.inr hx)⟩))⟩⟩⟩

private theorem prot_in_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} {hj : j < metas.length}
    {hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false} {x : UInt64}
    (hP : ProtectedByte c metas signers progId j hj hnd x) :
    let acct := c.acctOrEmpty (metas[j]'hj).key
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    ACC_MEM_LO.toNat ≤ x.toNat ∧
    (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) acct.data.size x) ∧
    (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 88 + acct.data.size) := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have h40 : (40 : UInt64).toNat = 40 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
  have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
  have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
  have hDataOf : ∀ (n i : Nat), (c.acctOrEmpty (metas[j]'hj).key).data.size = n → i < n →
      x = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i →
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
    fun n i hSz hi hEq => by
      subst hEq; have hI2 := hI.2.1; rw [hSz] at hI2
      have hA := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hPD]; omega)
      unfold inSpanNat; rw [hA, hSz]; omega
  have hCase : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rcases hP.2 with ⟨hS, _, h | h | ⟨i, hi, _, hEq⟩⟩ | ⟨hS, _, h | h | h⟩ | ⟨hS, _, _, h | h | ⟨i, hi, _, hEq⟩⟩ | ⟨hS, _, _, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hDataOf _ i hS hi hEq))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rwa [hS]))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hDataOf _ i hS hi hEq))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rwa [hS]))
  refine ⟨?_, hCase, ?_⟩
  · rcases hCase with h | h | h <;> (unfold inSpanNat at h; omega)
  · rcases hCase with h | h | h <;> (unfold inSpanNat at h; omega)

private theorem prot_not_other_data {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j k : Nat} {hj : j < metas.length} {hk : k < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    {hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false}
    (hjk : j ≠ k) {len : Nat} (hLen : len ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) {x : UInt64}
    (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  intro hIn
  have hIk := slotInfo c metas signers ix progId hB hk hndK
  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hjk hndJ hndK
  have ⟨_, _, hBx⟩ := prot_in_slot hB hP
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat at hIn; rcases hD with d | d <;> omega

private theorem prot_not_other_slot253 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j k : Nat} {hj : j < metas.length} {hk : k < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    {hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false}
    (hjk : j ≠ k) {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) 253 x := by
  intro hIn
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hjk hndJ hndK
  have ⟨_, _, hBx⟩ := prot_in_slot hB hP
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat at hIn; rcases hD with d | d <;> omega

private theorem prot_not_dex {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jd : Nat} {hj : j < metas.length} {hjd : jd < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat) {x : UInt64}
    (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x :=
  prot_not_other_data (hndK := hndD) hB (fun hEq => by
    subst hEq; rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ <;> (rw [hDSz] at hS; exact absurd hS (by decide))) (by omega) hP

private theorem prot_not_mktMut {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jm : Nat} {hj : j < metas.length} {hjm : jm < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hMMag : (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ MktMutSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) x := by
  intro ⟨hIn, hNotB⟩
  by_cases hEq : j = jm
  · subst hEq
    have hI := slotInfo c metas signers ix progId hB hj hndJ
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
    have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
    have hMagB : byteArrayReadU32 (c.acctOrEmpty (metas[j]'hj).key).data 0 = MAGIC_MARKET := by
      have h32 := serializeTx_slot_readU32 c metas signers ix progId hB hj hndJ 0 (by rw [hMSz]; decide)
      rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h32; exact h32.symm.trans hMMag
    unfold inSpanNat at hIn
    rcases hP.2 with ⟨_, _, h1 | h2 | ⟨i, hi, hBi, hX⟩⟩ | ⟨_, hMc, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩
    · unfold inSpanNat at h1; omega
    · unfold inSpanNat at h2; omega
    · subst hX
      have hA := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hPD]; omega)
      rw [hA, Nat.add_sub_cancel_left] at hNotB; exact hNotB hBi
    · rw [hMagB] at hMc; exact absurd hMc (by decide)
    · rw [hMSz] at hS; exact absurd hS (by decide)
    · rw [hMSz] at hS; exact absurd hS (by decide)
  · exact prot_not_other_data (hndK := hndM) hB hEq (by omega) hP hIn

private theorem prot_not_pflMut {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jp : Nat} {hj : j < metas.length} {hjp : jp < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ PflMutSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) x := by
  intro ⟨hIn, hNotF⟩
  by_cases hEq : j = jp
  · subst hEq
    have hI := slotInfo c metas signers ix progId hB hj hndJ
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
    have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
    unfold inSpanNat at hIn
    rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨_, _, _, h1 | h2 | ⟨i, hi, hFi, hX⟩⟩ | ⟨hS, _⟩
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · unfold inSpanNat at h1; omega
    · unfold inSpanNat at h2; omega
    · subst hX
      have hA := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hPD]; omega)
      rw [hA, Nat.add_sub_cancel_left] at hNotF; exact hNotF hFi
    · rw [hPSz] at hS; exact absurd hS (by decide)
  · exact prot_not_other_data (hndK := hndP) hB hEq (by omega) hP hIn

private theorem prot_not_fresh {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jf : Nat} {hj : j < metas.length} {hjf : jf < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndF : ((txAccSpecs c metas signers)[jf]'(by rw [txAccSpecs_length]; exact hjf)).isDup = false)
    {sz : Nat} (hSz : sz ≤ (c.acctOrEmpty (metas[jf]'hjf).key).data.size) (hGe4 : 4 ≤ sz)
    (hMag0 : (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jf)) = 0)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jf)) sz x :=
  prot_not_other_data (hndK := hndF) hB (fun hEq => by
    subst hEq
    have h32 := serializeTx_slot_readU32 c metas signers ix progId hB hj hndJ 0 (by omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h32
    have h0 : byteArrayReadU32 (c.acctOrEmpty (metas[j]'hj).key).data 0 = 0 := h32.symm.trans hMag0
    rcases hP.2 with ⟨_, hM, _⟩ | ⟨_, hM, _⟩ | ⟨_, hM, _⟩ | ⟨_, hM, _⟩ <;> (rw [h0] at hM; exact absurd hM (by decide))) hSz hP

private theorem prot_not_spl {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (hNeSpl : progId ≠ splTokenProgId)
    {j js : Nat} {hj : j < metas.length} {hjs : js < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false)
    (hSpl : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId ∨
            (c.acctOrEmpty (metas[js]'hjs).key).data.size = 0)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js) 253 x :=
  prot_not_other_slot253 (hk := hjs) (hndK := hndS) hB (fun hEq => by
    subst hEq
    rcases hSpl with hO | hZ
    · have hI := slotInfo c metas signers ix progId hB hj hndJ
      exact hNeSpl (hP.1.symm.trans (hI.2.2.2.2.1.symm.trans hO))
    · rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ <;> (rw [hZ] at hS; exact absurd hS (by decide))) hP

private theorem prot_not_lam {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jl : Nat} {hj : j < metas.length} {hjl : jl < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndL : ((txAccSpecs c metas signers)[jl]'(by rw [txAccSpecs_length]; exact hjl)).isDup = false)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl + ABI.accLamportsOffset) 8 x := by
  intro hIn
  have hIl := slotInfo c metas signers ix progId hB hjl hndL
  have hP72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl) (b := ABI.accLamportsOffset) (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  unfold inSpan at hIn; rw [hP72, h72, h8] at hIn
  by_cases hEq : j = jl
  · subst hEq
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by omega)
    have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by omega)
    have ⟨_, hCase, _⟩ := prot_in_slot hB hP
    rcases hCase with h | h | h <;> (unfold inSpanNat at h; omega)
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hjl hEq hndJ hndL
    have ⟨_, _, hBx⟩ := prot_in_slot hB hP
    rcases hD with d | d <;> omega

private theorem prot_not_ext {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j je : Nat} {hj : j < metas.length} {hje : je < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndE : ((txAccSpecs c metas signers)[je]'(by rw [txAccSpecs_length]; exact hje)).isDup = false)
    (hOwnNe : (c.acctOrEmpty (metas[je]'hje).key).owner ≠ progId)
    {len : Nat} (hLen : len ≤ (c.acctOrEmpty (metas[je]'hje).key).data.size)
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) je)) len x :=
  prot_not_other_data (hndK := hndE) hB (fun hEq => by subst hEq; exact hOwnNe hP.1) hLen hP

private theorem prot_not_signedIns {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jr jlp : Nat} {hj : j < metas.length} {hjr : jr < metas.length} {hjlp : jlp < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false)
    (hndLp : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false)
    (hRSz : (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat)
    (hLpSig : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp + ABI.accIsSignerOffset) ≠ 0)
    (hOwnEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp)) =
              LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr) + InsOff.owner))
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x :=
  prot_not_other_data (hndK := hndR) hB (fun hEq => by
    subst hEq
    rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨_, _, hNS, _⟩
    · rw [hRSz] at hS; exact absurd hS (by decide)
    · rw [hRSz] at hS; exact absurd hS (by decide)
    · rw [hRSz] at hS; exact absurd hS (by decide)
    · have hIlp := slotInfo c metas signers ix progId hB hjlp hndLp
      have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hndJ InsOff.owner.toNat (by rw [hRSz]; decide)
      have hKeyEq : (metas[jlp]'hjlp).key = byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data InsOff.owner.toNat := by
        rw [← hIlp.2.2.2.1, hOwnEq]; simpa [UInt64.ofNat_toNat] using hPk
      exact hNS (hKeyEq ▸ hIlp.2.2.2.2.2.2.2.1.mp hLpSig)) (by omega) hP

private theorem prot_not_signedPflMc {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jp jo : Nat} {hj : j < metas.length} {hjp : jp < metas.length} {hjo : jo < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hndO : ((txAccSpecs c metas signers)[jo]'(by rw [txAccSpecs_length]; exact hjo)).isDup = false)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hOSig : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0)
    (hOwnEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
              LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner))
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.matcherCtx) 32 x := by
  intro hIn
  have hIp := slotInfo c metas signers ix progId hB hjp hndP
  have hPDp := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
  have hIp2 := hIp.2.1; rw [hPSz] at hIp2
  have h112 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (b := PflOff.matcherCtx) (by rw [hPDp]; have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  have hInD : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x := by
    unfold UserSecurity.inSpan at hIn; rw [h112] at hIn
    have : PflOff.matcherCtx.toNat = 112 := rfl; have : (32 : UInt64).toNat = 32 := rfl; have : PflOff.size.toNat = 976 := rfl
    exact ⟨by omega, by omega⟩
  exact prot_not_other_data (hndK := hndP) hB (fun hEq => by
    subst hEq
    rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨_, _, hNS, _⟩ | ⟨hS, _⟩
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · have hIo := slotInfo c metas signers ix progId hB hjo hndO
      have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hndJ PflOff.owner.toNat (by rw [hPSz]; decide)
      have hKeyEq : (metas[jo]'hjo).key = byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data PflOff.owner.toNat := by
        rw [← hIo.2.2.2.1, hOwnEq]; simpa [UInt64.ofNat_toNat] using hPk
      exact hNS (hKeyEq ▸ hIo.2.2.2.2.2.2.2.1.mp hOSig)
    · rw [hPSz] at hS; exact absurd hS (by decide)) (by omega) hP hInD

private theorem prot_not_signedPfl {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j jp jo : Nat} {hj : j < metas.length} {hjp : jp < metas.length} {hjo : jo < metas.length}
    {hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false}
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hndO : ((txAccSpecs c metas signers)[jo]'(by rw [txAccSpecs_length]; exact hjo)).isDup = false)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hOSig : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0)
    (hOwnEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
              LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner))
    {x : UInt64} (hP : ProtectedByte c metas signers progId j hj hndJ x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x :=
  prot_not_other_data (hndK := hndP) hB (fun hEq => by
    subst hEq
    rcases hP.2 with ⟨hS, _⟩ | ⟨hS, _⟩ | ⟨_, _, hNS, _⟩ | ⟨hS, _⟩
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · rw [hPSz] at hS; exact absurd hS (by decide)
    · have hIo := slotInfo c metas signers ix progId hB hjo hndO
      have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hndJ PflOff.owner.toNat (by rw [hPSz]; decide)
      have hKeyEq : (metas[jo]'hjo).key = byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data PflOff.owner.toNat := by
        rw [← hIo.2.2.2.1, hOwnEq]; simpa [UInt64.ofNat_toNat] using hPk
      exact hNS (hKeyEq ▸ hIo.2.2.2.2.2.2.2.1.mp hOSig)
    · rw [hPSz] at hS; exact absurd hS (by decide)) (by omega) hP

private theorem slot_data_nw {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : Nat} (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + sz < 2 ^ 64 := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hI2 := hI.2.1; rw [hSz] at hI2; omega

private theorem op0_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, admin, vp, _, _, hP0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen, _, hFr⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRA
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 0 := by
    have := slot_size_eq_of_readU64 c metas signers ix progId hB hjv hndV hVLen; exact this
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_lam (hjl := hja) hB hndA hP) (prot_not_spl hB hNeSpl hndV (Or.inr hVSz) hP)

private theorem op2_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, mkt, _, cTok, fvTok, _, _, cf, hP0, hRD, hRM, _, hRCT, hRFV, ndD, ndM, _, ndCT, ndFV,
    hMMag0, hDLen, hMLen, _, _, _, _, hCf0, hCfNZ⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hDNW := slot_data_nw progId hB hjd hndD hDSz
  have hNotDexOff : ∀ j hj hnd x, ProtectedByte c metas signers progId j hj hnd x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x :=
    fun j hj hnd x hP hIn => prot_not_dex hB hndD hDSz hP (by
      have h136 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextMarketId)
        (by have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      unfold inSpanNat at hIn ⊢; rw [h136] at hIn; have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
  by_cases hcf : cf = 0
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hCf0 hcf x (prot_in_slot hB hP).1 (hNotDexOff j hj hnd x hP)
        (prot_not_fresh hB hndM (by omega) (by decide) hMMag0 hP)
  · obtain ⟨hCTO, hFVO, _, _, _, _, hFr, _⟩ := hCfNZ hcf
    obtain ⟨jct, hjct, rfl, _, hndCTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRCT
    obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRFV
    have hndCT := hndCTFn ndCT; have hndFV := hndFVFn ndFV
    exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hFr x (prot_in_slot hB hP).1 (hNotDexOff j hj hnd x hP)
        (prot_not_fresh hB hndM (by omega) (by decide) hMMag0 hP)
        (prot_not_spl (hjs := hjct) hB hNeSpl hndCT (Or.inl hCTO) hP) (prot_not_spl (hjs := hjfv) hB hNeSpl hndFV (Or.inl hFVO) hP)

private theorem op4_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleUpdateOracle at hCall
  obtain ⟨⟨mkt, oa, ix0, pid⟩, s0, hP2, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict2_ok_pure hP2; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  have hBody : MemSpec (MktMutSpan mData) 256 (do
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
      Program.requireKeyEq (AccountView.keyPtr oa) (mData + MktOff.oracleAuth) PErr.unauthorized
      let curSlot ← Program.getClockSlot
      let lastSlot ← loadU64 mData MktOff.lastOracleSlot
      SolanaM.require (curSlot > lastSlot) PErr.oracleSameSlot
      let newPrice ← loadU64 ix0.ptr 1
      let fundSign ← loadU8 ix0.ptr 9
      let fundE6 ← loadU64 ix0.ptr 10
      SolanaM.require (newPrice > 0 && newPrice <= MAX_PRICE) PErr.invalidParams
      let oldPrice ← loadU64 mData MktOff.markPrice
      let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
      let mut effFundSign : UInt8 := 0; let mut effFundE6 : UInt64 := 0
      if isEmpty then
        SolanaM.require (fundE6 == 0) PErr.oracleClamp
        storeU64 mData MktOff.lastRampSlot 0; storeU64 mData MktOff.insFronted 0
        if (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 mData MktOff.premiumEwma PREM_ZERO
      else
        let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
        let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed ← mulDiv64 oldPrice effMaxMove BPS_DEN
        let fundingCfg ← loadU64 mData MktOff.fundingCfg
        if fundingCfg != 0 then
          SolanaM.require (fundE6 == 0) PErr.invalidParams
          SolanaM.require (diff <= maxAllowed) PErr.oracleClamp
          let remBudget := maxAllowed - diff; let dtRaw := curSlot - lastSlot
          let maxStale ← loadU64 mData MktOff.maxStaleness
          let dt := if dtRaw < maxStale then dtRaw else maxStale
          let curPrem ← loadU64 mData MktOff.premiumEwma
          let (fs, fe, nextPrem) ← computeBuiltInFunding fundingCfg curPrem oldPrice remBudget dt
          storeU64 mData MktOff.premiumEwma nextPrem
          effFundSign := fs; effFundE6 := fe
        else
          SolanaM.require ((← checkedAdd64 diff fundE6) <= maxAllowed) PErr.oracleClamp
          effFundSign := fundSign; effFundE6 := fundE6
        let rampThresh := maxAllowed >>> 1
        if maxAllowed > 0 && diff >= rampThresh then storeU64 mData MktOff.lastRampSlot curSlot
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
      if newPrice > oldPrice then
        addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
        let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
        subU64At mData MktOff.kShort dkS
      else if oldPrice > newPrice then
        let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
        subU64At mData MktOff.kLong dkL
        addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
      if effFundE6 > 0 then
        if effFundSign == 0 then
          let dkL ← if rL == 0 then pure effFundE6 else mulDiv64Ceil oiL effFundE6 rL
          subU64At mData MktOff.kLong dkL
          addU64At mData MktOff.kShort (← mulDiv64 adlS effFundE6 ADL_ONE)
        else
          let dkS ← if rS == 0 then pure effFundE6 else mulDiv64Ceil oiS effFundE6 rS
          subU64At mData MktOff.kShort dkS
          addU64At mData MktOff.kLong (← mulDiv64 adlL effFundE6 ADL_ONE)
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot curSlot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) := by
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind_le (d1 := 40) (d2 := 216) (by omega) (ms_of_cfs cfs_getClockSlot); intro curSlot
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro lastSlot
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro newPrice
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro fundSign
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro fundE6
    apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oldPrice
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiL
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiS
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rL
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rS
    let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
    have hEnd : ∀ (efs : UInt8) (efe : UInt64), MemSpec (MktMutSpan mData) 120 (do
        let maxOiCur := if oiL > oiS then oiL else oiS
        if maxOiCur > 0 then
          let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
          SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
        if newPrice > oldPrice then
          addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
          let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
          subU64At mData MktOff.kShort dkS
        else if oldPrice > newPrice then
          let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
          subU64At mData MktOff.kLong dkL
          addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
        if efe > 0 then
          if efs == 0 then
            let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
          else
            let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
            subU64At mData MktOff.kShort dkS
            addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun efs efe => by
      have hFin : MemSpec (MktMutSpan mData) 0 (do
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) :=
        ms_bind0 (ms_storeU64_mkt MktOff.markPrice hMNW (by decide) fun _ h => h) fun _ =>
        ms_bind0 (ms_storeU64_mkt MktOff.lastOracleSlot hMNW (by decide) fun _ h => h) fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _)
      have hAfterNot : MemSpec (MktMutSpan mData) 112 (do
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then
            addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
            subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then
            let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
          if efe > 0 then
            if efs == 0 then
              let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
              subU64At mData MktOff.kLong dkL
              addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
            else
              let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
              subU64At mData MktOff.kShort dkS
              addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice
          storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := by
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro adlL
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro adlS
        have hAfterPr : MemSpec (MktMutSpan mData) 32 (do
            if efe > 0 then
              if efs == 0 then
                let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
                subU64At mData MktOff.kLong dkL
                addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
              else
                let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
                subU64At mData MktOff.kShort dkS
                addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := by
          dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) hFin); intro _
          apply ms_ite
          · intro _
            have hA : ∀ dkL : UInt64, MemSpec (MktMutSpan mData) 16 (do
                subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
                storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
                log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun _ =>
              ms_bind0 (ms_subU64At_mkt MktOff.kLong hMNW (by decide) fun _ h => h) fun _ =>
              ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ =>
              ms_le (by omega) (ms_bind0 (ms_addU64At_mkt MktOff.kShort hMNW (by decide) fun _ h => h) fun _ => hFin)
            apply ms_ite
            · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hA)
            · intro _; exact ms_bind_le (d1 := 8) (d2 := 16) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) hA
          · intro _
            have hB' : ∀ dkS : UInt64, MemSpec (MktMutSpan mData) 16 (do
                subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
                storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
                log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun _ =>
              ms_bind0 (ms_subU64At_mkt MktOff.kShort hMNW (by decide) fun _ h => h) fun _ =>
              ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ =>
              ms_le (by omega) (ms_bind0 (ms_addU64At_mkt MktOff.kLong hMNW (by decide) fun _ h => h) fun _ => hFin)
            apply ms_ite
            · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hB')
            · intro _; exact ms_bind_le (d1 := 8) (d2 := 16) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) hB'
        dsimp only; apply ms_ite
        · intro _
          apply ms_bind_le (d1 := 8) (d2 := 104) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)); intro _
          apply ms_bind0 (ms_addU64At_mkt MktOff.kLong hMNW (by decide) fun _ h => h); intro _
          have hS' : ∀ dkS : UInt64, MemSpec (MktMutSpan mData) 32 (do
              subU64At mData MktOff.kShort dkS
              if efe > 0 then
                if efs == 0 then
                  let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
                  subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
                  subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun _ =>
            ms_bind0 (ms_subU64At_mkt MktOff.kShort hMNW (by decide) fun _ h => h) fun _ => hAfterPr
          apply ms_ite
          · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hS')
          · intro _; exact ms_bind_le (d1 := 8) (d2 := 96) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun x => ms_le (by omega) (hS' x)
        · intro _; apply ms_ite _ (fun _ => ms_le (by omega) hAfterPr); intro _
          have hL' : ∀ dkL : UInt64, MemSpec (MktMutSpan mData) 40 (do
              subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
              if efe > 0 then
                if efs == 0 then
                  let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
                  subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
                  subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun _ =>
            ms_bind0 (ms_subU64At_mkt MktOff.kLong hMNW (by decide) fun _ h => h) fun _ =>
            ms_bind_le (d1 := 8) (d2 := 32) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun _ =>
            ms_bind0 (ms_addU64At_mkt MktOff.kShort hMNW (by decide) fun _ h => h) fun _ => hAfterPr
          apply ms_ite
          · intro _; exact ms_le (by omega) (ms_bind0 (ms_pure _) hL')
          · intro _; exact ms_bind_le (d1 := 8) (d2 := 104) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)) fun x => ms_le (by omega) (hL' x)
      dsimp only; apply ms_ite _ (fun _ => ms_le (by omega) hAfterNot); intro _
      apply ms_bind_le (d1 := 8) (d2 := 112) (by omega) (ms_of_cfs (cfs_mulDiv64Ceil _ _ _)); intro _
      apply ms_req_bind _ _; intro _; exact hAfterNot
    dsimp only; apply ms_ite
    · intro _
      apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.lastRampSlot hMNW (by decide) fun _ h => h); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.insFronted hMNW (by decide) fun _ h => h); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
      have hAfterDef : MemSpec (MktMutSpan mData) 216 (do
          storeU64 mData MktOff.premiumEwma PREM_ZERO
          let maxOiCur := if oiL > oiS then oiL else oiS
          if maxOiCur > 0 then
            let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
            SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then
            addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
            subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then
            let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
          if (0 : UInt64) > 0 then
            if (0 : UInt8) == 0 then
              let dkL ← if rL == 0 then pure 0 else mulDiv64Ceil oiL 0 rL
              subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS 0 ADL_ONE)
            else
              let dkS ← if rS == 0 then pure 0 else mulDiv64Ceil oiS 0 rS
              subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL 0 ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice (0 : UInt8).toUInt64 0) :=
        ms_bind0 (ms_storeU64_mkt MktOff.premiumEwma hMNW (by decide) fun _ h => h) fun _ => ms_le (by omega) (hEnd 0 0)
      apply ms_ite _ (fun _ => hAfterDef); intro _
      exact ms_bind0 (ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) fun _ h => h) fun _ => hAfterDef
    · intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
      apply ms_bind_le (d1 := 8) (d2 := 208) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)); intro maxAllowed
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro fundingCfg
      have hAfterF : ∀ (efs : UInt8) (efe : UInt64), MemSpec (MktMutSpan mData) 120 (do
          let rampThresh := maxAllowed >>> 1
          if maxAllowed > 0 && diff >= rampThresh then storeU64 mData MktOff.lastRampSlot curSlot
          let maxOiCur := if oiL > oiS then oiL else oiS
          if maxOiCur > 0 then
            let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
            SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then
            addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
            subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then
            let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
          if efe > 0 then
            if efs == 0 then
              let dkL ← if rL == 0 then pure efe else mulDiv64Ceil oiL efe rL
              subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS efe ADL_ONE)
            else
              let dkS ← if rS == 0 then pure efe else mulDiv64Ceil oiS efe rS
              subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL efe ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) := fun efs efe => by
        dsimp only; apply ms_ite _ (fun _ => hEnd efs efe); intro _
        exact ms_bind0 (ms_storeU64_mkt MktOff.lastRampSlot hMNW (by decide) fun _ h => h) fun _ => hEnd efs efe
      apply ms_ite
      · intro _
        apply ms_req_bind _ _; intro _
        apply ms_req_bind _ _; intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
        apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
        apply ms_bind_le (d1 := 16) (d2 := 192) (by omega) (ms_computeBuiltInFunding _ _ _ _ _); intro ⟨fs, fe, _⟩
        exact ms_bind0 (ms_storeU64_mkt MktOff.premiumEwma hMNW (by decide) fun _ h => h) fun _ => ms_le (by omega) (hAfterF fs fe)
      · intro _
        apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro _
        apply ms_req_bind _ _; intro _
        exact ms_le (by omega) (hAfterF fundSign fundE6)
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (prot_not_mktMut hB hndM hMSz hMMag hP)

private theorem op5_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, own, _, _⟩, s0, hP3, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure hP3; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h4; subst s4
  obtain ⟨_, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3
  obtain ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  have hndD := hndDFn ndD; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hPNW := slot_data_nw progId hB hjp hndP hPSz
  let R5 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x
  have hBody : MemSpec R5 0 (do
      let pid ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.nextPortfolioId
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.nextPortfolioId (← checkedAdd64 pid 1)
      zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) 0 (PflOff.size >>> 3)
      storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.magic MAGIC_PORTFOLIO
      storeU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.legCount 0
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.portfolioId pid
      pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner) (AccountView.keyPtr own)) :=
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_storeU64_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_zeroWordsLoop_in hPNW (fun _ => Or.inr) 122 0 (PflOff.size >>> 3) (by decide) (by decide))) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_storeU32_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr)) fun _ =>
    ms_of_cfs (cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr)
  have hM := (hBody sPre () sPost (Nat.zero_le _) (by rw [hRes.1]; decide) k).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) (prot_not_fresh hB hndP (by omega) (by decide) hPMag0 hP))

private theorem op6_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleDepositCollateral at hCall
  obtain ⟨⟨dex, pfl, own, oTok, mint, vp, tokP, _, _⟩, s0, hP7, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict7_ok_pure hP7; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, hDvm⟩ := (ChainOpSplSwaps.checkDexVaultAndMint_ok h8); subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h9; subst s9
  obtain ⟨amt, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h11; subst s11
  obtain ⟨dec, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k
  obtain ⟨_, h0, hRD, hRP, hRO, hROT, hRM, hRV, hRT⟩ := UserSecurity.parseStrict7_reach hP7
  obtain ⟨ndD, ndP, ndO, ndOT, ndM, ndV, ndT⟩ := parseStrict7_nonDup hP7
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRO
  obtain ⟨jot, hjot, rfl, _, hndOTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hROT
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRV
  obtain ⟨jt, hjt, rfl, _, hndTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRT
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndOT := hndOTFn ndOT
  have hndM := hndMFn ndM; have hndV := hndVFn ndV; have hndT := hndTFn ndT
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hPNW := Nat.le_of_lt (slot_data_nw progId hB hjp hndP hPSz)
  have hIO := slotInfo c metas signers ix progId hB hjo hndO; have hIOT := slotInfo c metas signers ix progId hB hjot hndOT
  have hIM := slotInfo c metas signers ix progId hB hjm hndM; have hIV := slotInfo c metas signers ix progId hB hjv hndV
  have hIT := slotInfo c metas signers ix progId hB hjt hndT
  have hGen := defaultCpi_tokenTransferChecked_general_ok _ _ _ _ _ amt dec sPre sX hRes.2.2.1
    (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hIT.1 (by omega) hIOT.1 (by omega) hIM.1 (by omega) hIV.1 (by omega) hIO.1 (by omega) hDvm.2.2 hX
  let R6 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
    PflMutSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) x
  have hSuf : MemSpec R6 0 (do
      addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amt
      addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalCapital amt
      addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.capital amt
      log64 EvtTag.deposit (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.portfolioId) amt
        (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.capital) 0) :=
    ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
    ms_bind0 (ms_addU64At_pfl PflOff.capital hPNW (by decide) fun _ => Or.inr) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _)
  have hSub376 : (sPre.stackSp - 376).toNat = sPre.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by rw [hRes.1]; decide)
  have hSM := (hSuf sX () sPost (Nat.zero_le _) (by rw [hGen.2.2.1, hSub376, hRes.1]; decide) kX).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    (hSM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) (prot_not_pflMut hB hndP hPSz hP))).trans
      (hGen.2.2.2.2.2.2.2.1 x (prot_in_slot hB hP).1 (prot_not_spl (hjs := hjot) hB hNeSpl hndOT (Or.inl hGen.2.2.2.1) hP) (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hGen.2.2.2.2.1) hP))

private theorem hdr88_not_in_data {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {len : Nat} (hLen : len ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size)
    {x : UInt64} (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  intro hIn
  have hIk := slotInfo c metas signers ix progId hB hk hndK
  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
  unfold inSpanNat at hx hIn; rw [hPDk] at hIn
  by_cases hEq : j = k
  · subst hEq; omega
  · have hDj := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hEq hndJ hndK
    rcases hDj with d | d <;> omega

private theorem readKey_eq_of_mem_hdr88 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {s1 : SvmState}
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x →
      s1.mem x = (serializeTx c metas signers ix progId).mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hP8 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 8 := by
    unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
  exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hP8]; omega) (by rw [hP8]; omega)
    fun x hxLo hxIn => hMem x hxLo (by unfold inSpanNat at hxIn ⊢; rw [hP8] at hxIn; omega)

private theorem readOwn_eq_of_mem_hdr88 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {s1 : SvmState}
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x →
      s1.mem x = (serializeTx c metas signers ix progId).mem x) :
    LeanSVM.Verify.readPubkey s1 (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
    unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)]; rfl
  exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hP40]; omega) (by rw [hP40]; omega)
    fun x hxLo hxIn => hMem x hxLo (by unfold inSpanNat at hxIn ⊢; rw [hP40] at hxIn; omega)

private theorem ite_bind_ok_elim {c : Prop} [Decidable c] {α β : Type} {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (if c then m1 >>= jp else m2 >>= jp) s = .ok b s') :
    (c ∧ ∃ a s1, m1 s = .ok a s1 ∧ jp a s1 = .ok b s') ∨ (¬ c ∧ ∃ a s1, m2 s = .ok a s1 ∧ jp a s1 = .ok b s') := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact Or.inl ⟨hc, bind_ok_elim h⟩
  · exact Or.inr ⟨hc, bind_ok_elim h⟩

private theorem ite_ok_elim {c : Prop} [Decidable c] {α : Type} {m1 m2 : SolanaM α}
    {s s' : SvmState} {a : α} (h : (if c then m1 else m2) s = .ok a s') :
    (c ∧ m1 s = .ok a s') ∨ (¬ c ∧ m2 s = .ok a s') := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact Or.inl ⟨hc, h⟩
  · exact Or.inr ⟨hc, h⟩

private theorem hdr88_not_in_wf_data {s : SvmState} {input : Ptr} {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    {a b : AccountView} (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    {sz : UInt64} (hBLen : s.readU64 (b + ABI.accDataLenOffset) = sz) {x : UInt64} (hx : inSpanNat a 88 x) :
    ¬ inSpanNat (AccountView.dataPtr b) sz.toNat x := by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n acc0 ix progId hP0).1 b hb ndb
  have hBD := ChainLift.dataPtr_toNat (a := b) (by omega); intro hin; unfold inSpanNat at hx hin; rw [hBD] at hin
  by_cases heq : a = b
  · subst heq; omega
  · have hDisj := ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb heq).2; rw [hBLen] at hDisj; rcases hDisj with h1 | h2 <;> omega

private theorem op7_mem_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl own dTok vp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧ UserSecurity.AccInTx n dex s own ∧
      UserSecurity.AccInTx n dex s dTok ∧ UserSecurity.AccInTx n dex s vp ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧ s.mem own = ABI.nonDupMarker ∧
      s.mem dTok = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.mem (own + ABI.accIsSignerOffset) ≠ 0 ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr own) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dTok) = splTokenProgId ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x →
        ¬ inSpanNat vp 253 x → ¬ inSpanNat dTok 253 x → s'.mem x = s.mem x) := by
  unfold Program.handleWithdrawCollateral at hCall
  obtain ⟨⟨dex, pfl, own, dTok, mint, vp, tokP, ix, pid⟩, s0, hP7, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict7_ok_pure hP7; rw [hs0] at hP7 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim h1).2] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, hOwnSig⟩ := UserSecurity.requireSigner_ok_pure h2; rw [hs2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [UserSecurity.requireWritable_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hs5, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; rw [hs5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [(requireKeyEq_ok h7).1] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, hOwnEq⟩ := requireKeyEq_ok h8; rw [hs8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hs9, hDvm⟩ := checkDexVaultAndMint_ok h9; rw [hs9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; rw [(requireKeyNe_ok h10).1] at k10
  obtain ⟨amt, s11, h11, k11⟩ := bind_ok_elim k10; rw [(UserSecurity.loadU64_ok_pure h11).2] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; rw [(UserSecurity.require_ok_elim h12).2] at k12
  obtain ⟨n, h0, hRD, hRP, hRO, hRDT, hRM, hRV, hRT⟩ := UserSecurity.parseStrict7_reach hP7
  obtain ⟨ndD, ndP, ndO, ndDT, ndM, ndV, ndT⟩ := parseStrict7_nonDup hP7
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix pid h0).1 dex hRD ndD; have ⟨hPLo, hPHi⟩ := (hWf n dex ix pid h0).1 pfl hRP ndP
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix pid h0).1 dTok hRDT ndDT; have ⟨hMLo, hMHi⟩ := (hWf n dex ix pid h0).1 mint hRM ndM
  have ⟨hVLo, hVHi⟩ := (hWf n dex ix pid h0).1 vp hRV ndV; have ⟨hTLo, hTHi⟩ := (hWf n dex ix pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := dex) (by omega)]; rw [hDLen] at hDHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := pfl) (by omega)]; rw [hPLen] at hPHi; omega
  let R7 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hAlign40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨curSlot, c0, hc0, k13⟩ := bind_ok_elim k12
  have ⟨hC0C, hC0Le, hC0Dr, hC0M⟩ := ms_of_cfs (R := R7) cfs_getClockSlot s curSlot c0 (by omega) hSpHi hc0
  obtain ⟨nA, c1, hc1, k14⟩ := bind_ok_elim k13
  have hc1Eq : c1 = c0 := by unfold numAccounts at hc1; exact (UserSecurity.rawLoadU64_ok_pure hc1).2
  rw [hc1Eq] at k14
  have hTrail : ∃ ts : UInt64, (do
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid; storeU64 freshCtx 8 0; storeU64 freshCtx 16 0; storeU64 freshCtx 24 ts; storeU64 freshCtx 32 (if nA > 7 then nA - 7 else 0)
      checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx curSlot 0 true
      let freeCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
      let remFree ← checkedSub64 freeCap amt PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm)
      SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm)) PErr.insufficientMargin
      storeU64 (AccountView.dataPtr pfl) PflOff.capital remFree
      subU64At (AccountView.dataPtr dex) DexOff.totalCapital amt
      subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
      let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
      let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
      tokenTransferCheckedSigned tokP vp mint dTok vp amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt remFree 0) c0 = .ok () s' := by
    rcases ite_bind_ok_elim k14 with ⟨_, ts, c2, hc2, k15⟩ | ⟨_, ts, c2, hc2, k15⟩
    · rw [UserSecurity.nextCursor_ok_pure hc2] at k15; exact ⟨ts, k15⟩
    · cases hc2; exact ⟨0, k15⟩
  obtain ⟨ts, kt0⟩ := hTrail
  obtain ⟨fc, c3, hc3, kt1⟩ := bind_ok_elim kt0
  have ⟨hC3C, hC3Le, hC3Dr, hFcHi, hC3M⟩ : c3.cpiHandler = c0.cpiHandler ∧ c3.stackSp.toNat ≤ c0.stackSp.toNat ∧ c0.stackSp.toNat ≤ c3.stackSp.toNat + 40 ∧
      fc.toNat + 40 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → c3.mem x = c0.mem x) := by
    unfold stackAlloc rawStackAlloc at hc3; cases hc3
    have hSub := u64_sub_toNat_noWrap (a := c0.stackSp) (b := (40 + 7) &&& 0xFFFFFFFFFFFFFFF8) (by rw [hAlign40]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAlign40]; omega, by dsimp only; rw [hSub, hAlign40]; omega,
      by rw [hSub, hAlign40]; omega, fun _ _ => rfl⟩
  have hSt8 : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → MemSpec R7 0 (storeU64 fc off v) := fun off v h => ms_of_cfs (cfs_storeU64_stack (by omega))
  obtain ⟨_, b1, hb1, kt2⟩ := bind_ok_elim kt1; have ⟨c1C, c1Le, c1Dr, m1⟩ := hSt8 0 pid (by decide) c3 _ b1 (Nat.zero_le _) (by omega) hb1
  obtain ⟨_, b2, hb2, kt3⟩ := bind_ok_elim kt2; have ⟨c2C, c2Le, c2Dr, m2⟩ := hSt8 8 0 (by decide) b1 _ b2 (Nat.zero_le _) (by omega) hb2
  obtain ⟨_, b3, hb3, kt4⟩ := bind_ok_elim kt3; have ⟨c3C, c3Le, c3Dr, m3⟩ := hSt8 16 0 (by decide) b2 _ b3 (Nat.zero_le _) (by omega) hb3
  obtain ⟨_, b4, hb4, kt5⟩ := bind_ok_elim kt4; have ⟨c4C, c4Le, c4Dr, m4⟩ := hSt8 24 ts (by decide) b3 _ b4 (Nat.zero_le _) (by omega) hb4
  obtain ⟨_, b5, hb5, kt6⟩ := bind_ok_elim kt5; have ⟨c5C, c5Le, c5Dr, m5⟩ := hSt8 32 _ (by decide) b4 _ b5 (Nat.zero_le _) (by omega) hb5
  obtain ⟨_, b6, hb6, kt7⟩ := bind_ok_elim kt6
  have ⟨c6C, c6Le, c6Dr, m6⟩ := ms_of_cfs (R := R7) (cfs_checkAllLegsFreshLoop _ fc curSlot true 8 0 (by decide)) b5 _ b6 (by omega) (by omega) hb6
  obtain ⟨_, b7, hb7, kt8⟩ := bind_ok_elim kt7; rw [(UserSecurity.loadU64_ok_pure hb7).2] at kt8
  obtain ⟨remF, b8, hb8, kt9⟩ := bind_ok_elim kt8; rw [(UserSecurity.checkedSub64_ok_pure hb8).2.2.2] at kt9
  obtain ⟨_, b9, hb9, kt10⟩ := bind_ok_elim kt9; rw [(UserSecurity.loadU64_ok_pure hb9).2] at kt10
  obtain ⟨_, b10, hb10, kt11⟩ := bind_ok_elim kt10; rw [(UserSecurity.checkedAdd64_ok_pure hb10).2.2.2] at kt11
  obtain ⟨_, b11, hb11, kt12⟩ := bind_ok_elim kt11; rw [(UserSecurity.loadU64_ok_pure hb11).2] at kt12
  obtain ⟨_, b12, hb12, kt13⟩ := bind_ok_elim kt12; rw [(UserSecurity.require_ok_elim hb12).2] at kt13
  obtain ⟨_, b13, hb13, kt14⟩ := bind_ok_elim kt13
  have ⟨c13C, c13Le, c13Dr, m13⟩ := ms_of_cfs (R := R7) (cfs_storeU64_in (sz := PflOff.size.toNat) hPNW (by decide) fun _ => Or.inr) b6 _ b13 (Nat.zero_le _) (by omega) hb13
  obtain ⟨_, b14, hb14, kt15⟩ := bind_ok_elim kt14
  have ⟨c14C, c14Le, c14Dr, m14⟩ := ms_of_cfs (R := R7) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b13 _ b14 (Nat.zero_le _) (by omega) hb14
  obtain ⟨_, b15, hb15, kt16⟩ := bind_ok_elim kt15
  have ⟨c15C, c15Le, c15Dr, m15⟩ := ms_of_cfs (R := R7) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b14 _ b15 (Nat.zero_le _) (by omega) hb15
  obtain ⟨dec, b16, hb16, kt17⟩ := bind_ok_elim kt16; rw [(UserSecurity.loadU8_ok_pure hb16).2] at kt17
  obtain ⟨bump, b17, hb17, kt18⟩ := bind_ok_elim kt17; rw [(UserSecurity.loadU8_ok_pure hb17).2] at kt18
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim kt18
  have hMem15 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R7 x → b15.mem x = s.mem x := fun x hx hN =>
    (m15 x hx hN).trans ((m14 x hx hN).trans ((m13 x hx hN).trans ((m6 x hx hN).trans
      ((m5 x hx hN).trans ((m4 x hx hN).trans ((m3 x hx hN).trans ((m2 x hx hN).trans
        ((m1 x hx hN).trans ((hC3M x hx).trans (hC0M x hx hN))))))))))
  have hKey15 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey b15 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda
    have hK := keyPtr_toNat (a := a) (by omega)
    exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
      hMem15 x hxLo (fun h => h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
        (hdr88_not_in_wf_data hWf h0 ha hRP nda ndP hPLen (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega)))
  have hOwn15 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey b15 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda
    have hO := ownerPtr_toNat (a := a) (by omega)
    exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
      hMem15 x hxLo (fun h => h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
        (hdr88_not_in_wf_data hWf h0 ha hRP nda ndP hPLen (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega)))
  have hDK := keyPtr_toNat (a := dex) (by omega)
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokP vp mint dTok vp amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump b15 sX
    (c15C.trans (c14C.trans (c13C.trans (c6C.trans (c5C.trans (c4C.trans (c3C.trans (c2C.trans (c1C.trans (hC3C.trans (hC0C.trans hCpi)))))))))))
    (by omega) (by omega) hTLo (by omega) hVLo (by omega) hMLo (by omega) hDTLo (by omega) hVLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega)
    ((hKey15 tokP hRT ndT).trans hDvm.2.2) hX
  have hLogMem : ∀ x, s'.mem x = sX.mem x := by
    obtain ⟨_, sL1, hL1, kL⟩ := bind_ok_elim kX; rw [(UserSecurity.loadU64_ok_pure hL1).2] at kL
    unfold log64 sysLog64 at kL; cases kL; intro _; rfl
  exact ⟨n, dex, pfl, own, dTok, vp, ix, pid, h0, hRD, hRP, hRO, hRDT, hRV, ndD, ndP, ndO, ndDT, ndV, hDLen, hPLen, hOwnSig, hOwnEq,
    (hOwn15 vp hRV ndV).symm.trans hGen.2.2.2.1, (hOwn15 dTok hRDT ndDT).symm.trans hGen.2.2.2.2.1,
    fun x hxLo hND hNP hNV hNDT => (hLogMem x).trans ((hGen.2.2.2.2.2.2.1 x hxLo hNV hNDT).trans (hMem15 x hxLo fun h => h.elim hND hNP))⟩

private theorem op7_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, pfl, own, dTok, vp, _, _, hP0, hRD, hRP, hRO, hRDT, hRV, ndD, ndP, ndO, ndDT, ndV, hDLen, hPLen, hOwnSig, hOwnEq, hVpO, hDTO, hFr⟩ :=
    op7_mem_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRO
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP)
      (prot_not_signedPfl (hjo := hjo) hB hndP hndO hPSz hOwnSig hOwnEq hP)
      (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP)
      (prot_not_spl (hjs := hjdt) hB hNeSpl hndDT (Or.inl hDTO) hP)

private theorem op14_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, hMMag, _, hBody⟩ :=
    UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨_, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hMNW := slot_data_nw progId hB hjm hndM hMSz
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    have hNotMut := prot_not_mktMut hB hndM hMSz hMMag hP
    hFrame x (prot_in_slot hB hP).1
      (fun hEq => hNotMut (by
        have h4 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        refine ⟨by unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega, ?_⟩
        rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; intro hb; unfold MktBirthParamOff at hb; rcases hb with h | h | h | h | h | h <;> omega))
      (fun hIn => hNotMut (by
        have h128 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.windDownSlot) (by have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
        unfold UserSecurity.inSpan at hIn; rw [h128] at hIn
        have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl
        refine ⟨by unfold inSpanNat; omega, ?_⟩
        intro hb; unfold MktBirthParamOff at hb; rcases hb with h | h | h | h | h | h <;> omega))

private theorem op18_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  obtain ⟨mkt, _, _, hP1, _, hMLen, hMMag, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨_, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  have hndM := hndMFn (parseStrict1_nonDup hP1)
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hMNW := slot_data_nw progId hB hjm hndM hMSz
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFrame x fun hEq => prot_not_mktMut hB hndM hMSz hMMag hP (by
      have h4 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      refine ⟨by unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega, ?_⟩
      rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; intro hb; unfold MktBirthParamOff at hb; rcases hb with h | h | h | h | h | h <;> omega)

private theorem op19_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  let sPre := serializeTx c metas signers ix progId
  obtain ⟨acc, auth, destRaw, dest, _, _, sz, hP3, hResDup, hAuthSig, _, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec hCall
  obtain ⟨n, h0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
  have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
    unfold Program.handleCloseAccount at hCall
    obtain ⟨⟨_, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure hp0; subst s0; rw [hP3] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k1⟩ := bind_ok_elim k0; have ⟨d1, hs1⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha1; rw [hs1] at k1
    obtain ⟨_, a2, ha2, k2⟩ := bind_ok_elim k1; have ⟨d2, hs2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha2; rw [hs2] at k2
    obtain ⟨_, a3, ha3, k3⟩ := bind_ok_elim k2; have hs3 := (UserSecurity.resolveDup_ok_pure ha3).1; rw [hs3] at ha3 k3; rw [hResDup] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k4⟩ := bind_ok_elim k3; rw [(UserSecurity.requireSigner_ok_pure ha4).1] at k4
    obtain ⟨_, _, ha5, k5⟩ := bind_ok_elim k4; rw [UserSecurity.requireWritable_ok_pure ha5] at k5
    obtain ⟨_, _, ha6, k6⟩ := bind_ok_elim k5; rw [UserSecurity.requireWritable_ok_pure ha6] at k6
    obtain ⟨_, _, ha7, _⟩ := bind_ok_elim k6; exact ⟨d1, d2, (requireKeyNe_ok ha7).2⟩
  have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndAuth hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hRDestRaw, hnd⟩; exact ⟨hRAuth, ndAuth⟩
  obtain ⟨ja, hja, rfl, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRAcc
  obtain ⟨jau, hjau, rfl, _, hndAuFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRAuth
  obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRDest
  have hndA := hndAFn ndAcc; have hndAu := hndAuFn ndAuth; have hndDst := hndDstFn ndDest
  have hIa := slotInfo c metas signers ix progId hB hja hndA
  have hIau := slotInfo c metas signers ix progId hB hjau hndAu
  have hIdst := slotInfo c metas signers ix progId hB hjdst hndDst
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
    have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
    have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with d | d; left; omega; right; omega
  obtain ⟨hClosed, hFrame⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hja hndA (sz := sz) hSzLeC)
      (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjdst hndDst (sz := 0) (Nat.zero_le _)) hDisjADst
  have hNotLam : ∀ {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
      (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
      (x : UInt64),
      (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
       inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
       inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
      ¬ UserSecurity.inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accLamportsOffset) 8 x := fun {j k} hj hk hndJ hndK x hx hIn => by
    have hIj := slotInfo c metas signers ix progId hB hj hndJ; have hIk := slotInfo c metas signers ix progId hB hk hndK
    have hP40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have hL72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (b := ABI.accLamportsOffset) (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : (40 : UInt64).toNat = 40 := rfl; have : (80 : UInt64).toNat = 80 := rfl
    unfold UserSecurity.inSpan at hIn; rw [hL72] at hIn
    by_cases hEq : j = k
    · subst hEq; rcases hx with h | h | h <;> (unfold inSpanNat at h; omega)
    · have hDj := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hEq hndJ hndK
      rcases hx with h | h | h <;> (unfold inSpanNat at h; rcases hDj with d | d <;> omega)
  have hHdrOk : ∀ {j : Nat} (hj : j < metas.length)
      (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun hj hndJ =>
    ⟨fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix progId hB hj hja hndJ hndA (Or.inl hx) 0 sz (by simpa using hSzLeC) |> fun h hn => h (by rwa [u64_add_0]))
        (hNotLam hj hja hndJ hndA x (Or.inl hx)) (hNotLam hj hjdst hndJ hndDst x (Or.inl hx)),
     fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix progId hB hj hja hndJ hndA (Or.inr hx) 0 sz (by simpa using hSzLeC) |> fun h hn => h (by rwa [u64_add_0]))
        (hNotLam hj hja hndJ hndA x (Or.inr (Or.inl hx))) (hNotLam hj hjdst hndJ hndDst x (Or.inr (Or.inl hx)))⟩
  have hDataNe : ∀ {j : Nat} (hj : j < metas.length)
      (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hne : j ≠ ja) (x : UInt64),
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = sPre.mem x := fun hj hndJ hne x hx =>
    hFrame x (slot_data_not_in_other_field_span c metas signers ix progId hB hj hja hne hndJ hndA hx 0 sz (by simpa using hSzLeC) |> fun h hn => h (by rwa [u64_add_0]))
      (hNotLam hj hja hndJ hndA x (Or.inr (Or.inr hx))) (hNotLam hj hjdst hndJ hndDst x (Or.inr (Or.inr hx)))
  have hMagA : ∀ (h4 : 4 ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size),
      sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) =
        byteArrayReadU32 (c.acctOrEmpty (metas[ja]'hja).key).data 0 := fun h4 => by
    have h32 := serializeTx_slot_readU32 c metas signers ix progId hB hja hndA 0 h4
    rwa [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h32
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hnd; dsimp only; intro _ hSz hMag
    refine ⟨(hHdrOk hj hnd).1, (hHdrOk hj hnd).2, ?_⟩
    by_cases hEq : j = ja
    · subst hEq
      rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hStT⟩
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
      · right
        have hSt := hIa.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hSz]; decide)
        rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hSt
        exact ⟨hSt.symm.trans hStT, hClosed⟩
    · left; intro i hi _
      have hIj := slotInfo c metas signers ix progId hB hj hnd
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have hPi := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := UInt64.ofNat i) (by rw [hPD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rw [hSz] at hIj; omega)
      exact hDataNe hj hnd hEq _ (by unfold inSpanNat; rw [hPi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSz]; omega)
  · intro j hj hnd; dsimp only; intro _ hSz hMag
    refine ⟨(hHdrOk hj hnd).1, (hHdrOk hj hnd).2, fun x hx => ?_⟩
    by_cases hEq : j = ja
    · subst hEq
      rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide))
    · exact hDataNe hj hnd hEq x (by rwa [hSz])
  · intro j hj hnd; dsimp only; intro _ hSz hMag hNS
    refine ⟨(hHdrOk hj hnd).1, (hHdrOk hj hnd).2, fun i hi _ => ?_⟩
    by_cases hEq : j = ja
    · subst hEq
      rcases hKind with ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
      · have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd PflOff.owner.toNat (by rw [hSz]; decide)
        have hKeyEq : (metas[jau]'hjau).key = byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data PflOff.owner.toNat := by
          rw [← hIau.2.2.2.1, readPubkey_eq_of_user hEqO]; simpa [UInt64.ofNat_toNat] using hPk
        exact absurd (hKeyEq ▸ hIau.2.2.2.2.2.2.2.1.mp hAuthSig) hNS
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
    · have hIj := slotInfo c metas signers ix progId hB hj hnd
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have hPi := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := UInt64.ofNat i) (by rw [hPD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rw [hSz] at hIj; omega)
      exact hDataNe hj hnd hEq _ (by unfold inSpanNat; rw [hPi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hSz]; omega)
  · intro j hj hnd; dsimp only; intro _ hSz hMag hNS
    refine ⟨(hHdrOk hj hnd).1, (hHdrOk hj hnd).2, fun x hx => ?_⟩
    by_cases hEq : j = ja
    · subst hEq
      rcases hKind with ⟨hm, _⟩ | ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
      · have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd InsOff.owner.toNat (by rw [hSz]; decide)
        have hKeyEq : (metas[jau]'hjau).key = byteArrayReadPubkey (c.acctOrEmpty (metas[j]'hj).key).data InsOff.owner.toNat := by
          rw [← hIau.2.2.2.1, readPubkey_eq_of_user hEqO]; simpa [UInt64.ofNat_toNat] using hPk
        exact absurd (hKeyEq ▸ hIau.2.2.2.2.2.2.2.1.mp hAuthSig) hNS
      · rw [hMagA (by rw [hSz]; decide), hMag] at hm; exact absurd hm (by decide)
    · exact hDataNe hj hnd hEq x (by rwa [hSz])

private theorem op20_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, fv, vp, _, _, hP0, hRD, hRFV, hRV, ndD, ndFV, ndV, hDLen, _, hVpO, hFVO, _, _, _, _, hFr, _⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jfv, hjfv, rfl, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRFV
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndFV := hndFVFn ndFV; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP)
      (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP)
      (prot_not_spl (hjs := hjfv) hB hNeSpl hndFV (Or.inl hFVO) hP)

private theorem op21_mem_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleClaimReward input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt dt vp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s dt ∧ UserSecurity.AccInTx n dex s vp ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem dt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dt) = splTokenProgId ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ MktMutSpan (AccountView.dataPtr mkt) x →
        ¬ inSpanNat vp 253 x → ¬ inSpanNat dt 253 x → s'.mem x = s.mem x) := by
  unfold Program.handleClaimReward at hCall
  obtain ⟨⟨dex, mkt, _, mint, vp, dt, tokP, ix, pid⟩, s0, hP7, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict7_ok_pure hP7; rw [hs0] at hP7 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim h1).2] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.requireSigner_ok_pure h2).1] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [UserSecurity.requireWritable_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [UserSecurity.requireWritable_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [UserSecurity.requireWritable_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; rw [hs7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; rw [hs8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [(requireKeyEq_ok h9).1] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, hDvm⟩ := checkDexVaultAndMint_ok h10; rw [hs10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; rw [(requireKeyNe_ok h11).1] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; rw [UserSecurity.pubkeyIsZero_ok_pure h12] at k12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; rw [(UserSecurity.require_ok_elim h13).2] at k13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; rw [(requireKeyEq_ok h14).1] at k14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; rw [(UserSecurity.loadU64_ok_pure h15).2] at k15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; rw [(UserSecurity.loadU64_ok_pure h16).2] at k16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; rw [(UserSecurity.require_ok_elim h17).2] at k17
  obtain ⟨n, h0, hRD, hRM, _, hRMint, hRV, hRDT, hRT⟩ := UserSecurity.parseStrict7_reach hP7
  obtain ⟨ndD, ndM, _, ndMint, ndV, ndDT, ndT⟩ := parseStrict7_nonDup hP7
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ix pid h0).1 mkt hRM ndM
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix pid h0).1 mint hRMint ndMint; have ⟨hVLo, hVHi⟩ := (hWf n dex ix pid h0).1 vp hRV ndV
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix pid h0).1 dt hRDT ndDT; have ⟨hTLo, hTHi⟩ := (hWf n dex ix pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := dex) (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := mkt) (by omega)]; rw [hMLen] at hMHi; omega
  let R21 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ MktMutSpan (AccountView.dataPtr mkt) x
  obtain ⟨_, b1, hb1, k18⟩ := bind_ok_elim k17
  have ⟨m1C, m1Le, m1Dr, m1M⟩ := ms_subU64At_mkt (R := R21) MktOff.rewardAccrued hMNW (by decide) (fun _ => Or.inr) s _ b1 (Nat.zero_le _) hSpHi hb1
  obtain ⟨_, b2, hb2, k19⟩ := bind_ok_elim k18
  have ⟨m2C, m2Le, m2Dr, m2M⟩ := ms_of_cfs (R := R21) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b1 _ b2 (Nat.zero_le _) (by omega) hb2
  obtain ⟨_, b3, hb3, k20⟩ := bind_ok_elim k19
  have ⟨m3C, m3Le, m3Dr, m3M⟩ := ms_of_cfs (R := R21) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b2 _ b3 (Nat.zero_le _) (by omega) hb3
  obtain ⟨dec, b4, hb4, k21⟩ := bind_ok_elim k20; rw [(UserSecurity.loadU8_ok_pure hb4).2] at k21
  obtain ⟨bump, b5, hb5, k22⟩ := bind_ok_elim k21; rw [(UserSecurity.loadU8_ok_pure hb5).2] at k22
  obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim k22
  have hMem3 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R21 x → b3.mem x = s.mem x := fun x hx hN => (m3M x hx hN).trans ((m2M x hx hN).trans (m1M x hx hN))
  have hKey3 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey b3 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda; have hK := keyPtr_toNat (a := a) (by omega)
    exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
      hMem3 x hxLo (fun h => h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))
        (fun hM => hdr88_not_in_wf_data hWf h0 ha hRM nda ndM hMLen (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega) hM.1))
  have hOwn3 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      LeanSVM.Verify.readPubkey b3 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
    have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda; have hO := ownerPtr_toNat (a := a) (by omega)
    exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
      hMem3 x hxLo (fun h => h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
        (fun hM => hdr88_not_in_wf_data hWf h0 ha hRM nda ndM hMLen (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega) hM.1))
  have hDK := keyPtr_toNat (a := dex) (by omega)
  have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokP vp mint dt vp _ dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump b3 sX
    (m3C.trans (m2C.trans (m1C.trans hCpi))) (by omega) (by omega)
    hTLo (by omega) hVLo (by omega) hMintLo (by omega) hDTLo (by omega) hVLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega)
    ((hKey3 tokP hRT ndT).trans hDvm.2.2) hX
  have hLogMem : ∀ x, s'.mem x = sX.mem x := by
    obtain ⟨_, sL1, hL1, kL⟩ := bind_ok_elim kX; rw [(UserSecurity.loadU64_ok_pure hL1).2] at kL
    unfold log64 sysLog64 at kL; cases kL; intro _; rfl
  exact ⟨n, dex, mkt, dt, vp, ix, pid, h0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, hMMag,
    (hOwn3 vp hRV ndV).symm.trans hGen.2.2.2.1, (hOwn3 dt hRDT ndDT).symm.trans hGen.2.2.2.2.1,
    fun x hxLo hND hNM hNV hNDT => (hLogMem x).trans ((hGen.2.2.2.2.2.2.1 x hxLo hNV hNDT).trans (hMem3 x hxLo fun h => h.elim hND hNM))⟩

private theorem op21_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, mkt, dt, vp, _, _, hP0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, hMMag, hVpO, hDTO, hFr⟩ :=
    op21_mem_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
      (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP)
      (prot_not_spl (hjs := hjdt) hB hNeSpl hndDT (Or.inl hDTO) hP)

private theorem op22_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  let sPre := serializeTx c metas signers ix progId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, hOwnSig, _, hPLen, _, hOwnKey, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ⟨ndP, ndO⟩ : sPre.mem pfl = ABI.nonDupMarker ∧ sPre.mem owner = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hOwnCur] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k3⟩ := bind_ok_elim k0; have ⟨d1, hs3⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha3; rw [hs3] at k3
    obtain ⟨_, _, ha4, _⟩ := bind_ok_elim k3; exact ⟨d1, (ChainOpSplSwaps.perc_requireNonDup_ok ha4).1⟩
  have hRP : UserSecurity.AccInTx n pfl sPre pfl := ⟨0, by omega, .zero⟩
  have hRO : UserSecurity.AccInTx n pfl sPre owner := ⟨1, by omega, .next .zero hOwnCur⟩
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRO
  have hndP := hndPFn ndP; have hndO := hndOFn ndO
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  obtain ⟨_, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hFrame x (prot_not_signedPflMc (hjo := hjo) hB hndP hndO hPSz hOwnSig (readPubkey_eq_of_user hOwnKey) hP)

private theorem op10_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleRefreshLeg at hCall
  obtain ⟨⟨n, dex, ix0, pid⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseIxOnly_ok_pure h0; rw [hs0] at h0 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hn3, hs1⟩ := UserSecurity.require_ok_elim h1; rw [hs1] at k1
  obtain ⟨mkt, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := UserSecurity.nextCursor_ok_pure h2; rw [hs2] at h2 k2
  obtain ⟨pfl, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := UserSecurity.nextCursor_ok_pure h3; rw [hs3] at h3 k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndD, hs4⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; rw [hs4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨ndM, hs5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; rw [hs5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨ndP, hs6⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h6; rw [hs6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [UserSecurity.requireWritable_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [UserSecurity.requireWritable_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [UserSecurity.requireWritable_ok_pure h9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; rw [hs10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨hs11, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h11; rw [hs11] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hs12, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; rw [hs12] at k12
  have hn3' : 3 ≤ n.toNat := by have := of_decide_eq_true hn3; exact UInt64.le_iff_toNat_le.mp this
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, .next .zero h2⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  have hPNW := slot_data_nw progId hB hjp hndP hPSz
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
  let R10 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fData x
  have hBody : MemSpec R10 256 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fData + PflOff.dex) PErr.dexMismatch
      let st ← loadU8 mData MktOff.status
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let curSlot ← Program.getClockSlot
      let mid ← loadU64 mData MktOff.marketId
      let slotIdx ← findLegLoop fData mid 0
      SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (legPtrAt fData slotIdx + LegOff.market) PErr.marketMismatch
      let optFlag ← if ix0.len >= 2 then loadU8 ix0.ptr 1 else pure 0
      if optFlag == 2 then
        let lp := legPtrAt fData slotIdx
        let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 fData PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8 lp LegOff.bankruptMark 1
        storeU64 lp LegOff.lastRefreshSlot curSlot
      else
        let forceHaircut := optFlag != 0
        if forceHaircut then
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
          Program.requireNonDup owner; Program.requireSigner owner
          Program.requireKeyEq (AccountView.keyPtr owner) (fData + PflOff.owner) PErr.ownerMismatch
          SolanaM.require ((← loadU64 (legPtrAt fData slotIdx) LegOff.rawBasis) == 0) PErr.nonzeroState
        let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut false
        freeLegIfEmpty fData slotIdx) := by
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 40) (d2 := 216) (by omega) (ms_of_cfs cfs_getClockSlot); intro curSlot
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
    apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fData mid 8 0 (by decide))); intro slotIdx
    apply ms_req_bind _ _; intro hLtB
    have hLt8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    have hAfterOpt : ∀ optFlag : UInt8, MemSpec R10 216 (if optFlag == 2 then do
        let lp := legPtrAt fData slotIdx; let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK; SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 fData PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot
      else do
        let forceHaircut := optFlag != 0
        if forceHaircut then
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
          Program.requireNonDup owner; Program.requireSigner owner
          Program.requireKeyEq (AccountView.keyPtr owner) (fData + PflOff.owner) PErr.ownerMismatch
          SolanaM.require ((← loadU64 (legPtrAt fData slotIdx) LegOff.rawBasis) == 0) PErr.nonzeroState
        let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut false
        freeLegIfEmpty fData slotIdx) := fun optFlag => by
      apply ms_ite
      · intro _
        exact ms_have <| ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
          ms_req_bind _ _ fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
          ms_req_bind _ _ fun _ => ms_bind_le (d1 := 8) (d2 := 208) (by omega) (ms_of_cfs (cfs_mulDiv64CeilSat _ _ _)) fun _ =>
          ms_le (by omega) <| ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)) fun _ => ms_req_bind _ _ fun _ =>
          ms_bind0 (ms_leg_storeU8 LegOff.bankruptMark (Nat.le_of_lt hPNW) hLt8 (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
          ms_leg_storeU64 LegOff.lastRefreshSlot (Nat.le_of_lt hPNW) hLt8 (by decide) fun _ h => Or.inr (Or.inr h)
      · intro _
        have hTail : MemSpec R10 216 (do
            let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot (optFlag != 0) false
            freeLegIfEmpty fData slotIdx) :=
          ms_le (by omega) <| ms_bind_r0 (ms_settleAndRefreshLeg (optFlag != 0) false hDNW hMNW (Nat.le_of_lt hPNW) hLt8
            (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))) fun _ =>
            ms_freeLegIfEmpty hPNW hLt8 fun _ h => Or.inr (Or.inr h)
        exact ms_have <| ms_ite (fun _ =>
          ms_req_bind _ _ fun _ => ms_bind0 (ms_of_cfs (cfs_nextCursor _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_requireNonDup _)) fun _ => ms_bind0 (ms_of_cfs (cfs_requireSigner _)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
          ms_req_bind _ _ fun _ => hTail) (fun _ => hTail)
    exact ms_ite (fun _ => ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) hAfterOpt) (fun _ => ms_bind0 (ms_pure 0) hAfterOpt)
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k12).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) fun h' => h'.elim (prot_not_mktMut hB hndM hMSz hMMag hP) (prot_not_pflMut hB hndP hPSz hP))

private theorem op11_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleTrade at hCall
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix0, pid⟩, s0, hP6, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parse6_ok_pure hP6; rw [hs0] at hP6 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨ndD, hs1⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h1; rw [hs1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨ndM, hs2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h2; rw [hs2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨ndPL, hs3⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h3; rw [hs3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndOL, hs4⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; rw [hs4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨ndPS, hs5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; rw [hs5] at k5
  obtain ⟨ownerS, s6, h6, k6⟩ := bind_ok_elim k5; rw [(UserSecurity.resolveDup_ok_pure h6).1] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [(UserSecurity.require_ok_elim h7).2] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [(UserSecurity.requireSigner_ok_pure h8).1] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [(UserSecurity.requireSigner_ok_pure h9).1] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; rw [UserSecurity.requireWritable_ok_pure h10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; rw [UserSecurity.requireWritable_ok_pure h11] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; rw [UserSecurity.requireWritable_ok_pure h12] at k12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; rw [UserSecurity.requireWritable_ok_pure h13] at k13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; rw [(requireKeyNe_ok h14).1] at k14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨hs15, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h15; rw [hs15] at k15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨hs16, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h16; rw [hs16] at k16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨hs17, _, hPLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h17; rw [hs17] at k17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨hs18, _, hPSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h18; rw [hs18] at k18
  obtain ⟨_, h0, hRD, hRM, hRPL, _, hRPS, _⟩ := UserSecurity.parse6_reach hP6
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jpL, hjpL, rfl, _, hndPLFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPL
  obtain ⟨jpS, hjpS, rfl, _, hndPSFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndPL := hndPLFn ndPL; have hndPS := hndPSFn ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPLSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjpL hndPL hPLLen
  have hPSSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjpS hndPS hPSLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  have hPLNW := slot_data_nw progId hB hjpL hndPL hPLSz
  have hPSNW := slot_data_nw progId hB hjpS hndPS hPSSz
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)
  let R11 : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fLData x ∨ PflMutSpan fSData x
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBody : MemSpec R11 3600 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fLData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fSData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr ownerL) (fLData + PflOff.owner) PErr.ownerMismatch
      Program.requireKeyEq (AccountView.keyPtr ownerS) (fSData + PflOff.owner) PErr.ownerMismatch
      let mode ← loadU8 ix0.ptr 1; let qty ← loadU64 ix0.ptr 2
      let execPrice ← if ix0.len >= 18 then loadU64 ix0.ptr 10 else pure 0
      SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
      let nAccs ← numAccounts ACC_MEM_LO
      let trailCnt := if nAccs > 6 then nAccs - 6 else 0
      let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownerSRaw else pure 0
      let mktArr ← stackAlloc 8; storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      storeU64 args 8 mode.toUInt64; storeU8 args 9 1; storeU64 args 16 qty; storeU64 args 24 execPrice; storeU64 args 32 freshCtx
      if mode == 4 then tradeNettedCore dData mData fLData fSData args
      else tradeCore dData mData fLData fSData args) := by
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro mode
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro qty
    have hAfterEp : ∀ execPrice : UInt64, MemSpec R11 3600 (do
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        let nAccs ← numAccounts ACC_MEM_LO
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownerSRaw else pure 0
        let mktArr ← stackAlloc 8; storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
        storeU64 args 8 mode.toUInt64; storeU8 args 9 1; storeU64 args 16 qty; storeU64 args 24 execPrice; storeU64 args 32 freshCtx
        if mode == 4 then tradeNettedCore dData mData fLData fSData args
        else tradeCore dData mData fLData fSData args) := fun execPrice => by
      apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_of_cfs (cfs_numAccounts _)); intro nAccs
      apply ms_have
      have hAfterTs : ∀ trailStart : UInt64, MemSpec R11 3600 (do
          let mktArr ← stackAlloc 8; storeU64 mktArr 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 (if nAccs > 6 then nAccs - 6 else 0)
          let args ← stackAlloc 40
          storeU64 args 0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
          storeU64 args 8 mode.toUInt64; storeU8 args 9 1; storeU64 args 16 qty; storeU64 args 24 execPrice; storeU64 args 32 freshCtx
          if mode == 4 then tradeNettedCore dData mData fLData fSData args
          else tradeCore dData mData fLData fSData args) := fun trailStart =>
        have hAl8 : ((8 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 8 := by decide
        have hAl40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
        have hSt64 : ∀ (base off v : UInt64), base.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 → MemSpec R11 0 (storeU64 base off v) :=
          fun _ _ _ hb ho => ms_of_cfs (cfs_storeU64_stack (by omega))
        have hSt8 : ∀ (base off : UInt64) (v : UInt8), base.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ 40 → MemSpec R11 0 (storeU8 base off v) :=
          fun _ _ _ hb ho => ms_of_cfs (cfs_storeU8_stack (by omega))
        ms_le (by rw [hAl8]; omega) <|
        ms_stackAlloc_bind (d := 3400) 8 fun mktArr hMa =>
        have hMa8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by rw [hAl8] at hMa; exact hMa
        ms_bind0 (ms_of_cfs (cfs_storeU64_stack (by have : (0 : UInt64).toNat = 0 := rfl; omega))) fun _ =>
        ms_le (by rw [hAl40]; omega) <|
        ms_stackAlloc_bind (d := 3300) 40 fun freshCtx hFc =>
        have hFc40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by rw [hAl40] at hFc; exact hFc
        ms_bind0 (hSt64 freshCtx 0 _ hFc40 (by decide)) fun _ =>
        ms_bind0 (hSt64 freshCtx 8 _ hFc40 (by decide)) fun _ =>
        ms_bind0 (hSt64 freshCtx 16 _ hFc40 (by decide)) fun _ =>
        ms_bind0 (hSt64 freshCtx 24 _ hFc40 (by decide)) fun _ =>
        ms_bind0 (hSt64 freshCtx 32 _ hFc40 (by decide)) fun _ =>
        ms_le (by rw [hAl40]; omega) <|
        ms_stackAlloc_bind (d := 3200) 40 fun args hAr =>
        have hAr40 : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by rw [hAl40] at hAr; exact hAr
        ms_bind0 (hSt64 args 0 _ hAr40 (by decide)) fun _ =>
        ms_bind0 (hSt64 args 8 _ hAr40 (by decide)) fun _ =>
        ms_bind0 (hSt8 args 9 _ hAr40 (by decide)) fun _ =>
        ms_bind0 (hSt64 args 16 _ hAr40 (by decide)) fun _ =>
        ms_bind0 (hSt64 args 24 _ hAr40 (by decide)) fun _ =>
        ms_bind0 (hSt64 args 32 _ hAr40 (by decide)) fun _ =>
        ms_ite
          (fun _ => ms_tradeNettedCore hDNW hMNW hPLNW hPSNW (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h))))
          (fun _ => ms_le (by omega) (ms_tradeCore hDNW hMNW hPLNW hPSNW (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))))
      exact ms_ite (fun _ => ms_bind0 (ms_of_cfs (cfs_nextCursor _)) hAfterTs) (fun _ => ms_bind0 (ms_pure 0) hAfterTs)
    exact ms_ite (fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) hAfterEp) (fun _ => ms_bind0 (ms_pure 0) hAfterEp)
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k18).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) fun h1 => h1.elim (prot_not_mktMut hB hndM hMSz hMMag hP) fun h2 => h2.elim (prot_not_pflMut hB hndPL hPLSz hP) (prot_not_pflMut hB hndPS hPSSz hP))

private theorem op13_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleClearDeadLeg at hCall
  obtain ⟨⟨dex, mkt, pfl, _, _⟩, s0, hP3, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict3_ok_pure hP3; rw [hs0] at hP3 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hs4, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hs5, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; rw [hs5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k6
  obtain ⟨_, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  obtain ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  have hPNW := slot_data_nw progId hB hjp hndP hPSz
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
  let R13 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fData x
  have hBody : MemSpec R13 256 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fData + PflOff.dex) PErr.dexMismatch
      let st ← loadU8 mData MktOff.status; SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let curSlot ← Program.getClockSlot; let mid ← loadU64 mData MktOff.marketId
      let slotIdx ← findLegLoop fData mid 0; SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
      let lp := legPtrAt fData slotIdx
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (lp + LegOff.market) PErr.marketMismatch
      let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
      SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot false
      if side == SIDE_LONG then
        SolanaM.require ((← loadU64 mData MktOff.oiLong) == 0) PErr.nonzeroOi
        let rL' ← checkedSub64 (← loadU64 mData MktOff.rawBasisLong) rawB
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.adlLong (← deriveAdlU64 0 rL')
      else
        SolanaM.require ((← loadU64 mData MktOff.oiShort) == 0) PErr.nonzeroOi
        let rS' ← checkedSub64 (← loadU64 mData MktOff.rawBasisShort) rawB
        storeU64 mData MktOff.rawBasisShort rS'; storeU64 mData MktOff.adlShort (← deriveAdlU64 0 rS')
      storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.rawBasis 0
      subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
         (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0) := by
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _; apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 40) (d2 := 216) (by omega) (ms_of_cfs cfs_getClockSlot); intro curSlot
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
    apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fData mid 8 0 (by decide))); intro slotIdx
    apply ms_req_bind _ _; intro hLtB
    have hLt8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
    apply ms_have; apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro side
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rawB
    apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 56) (d2 := 160) (by omega) (ms_settleAndRefreshLeg false true hDNW hMNW (Nat.le_of_lt hPNW) hLt8 (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))); intro _
    have hEnd : MemSpec R13 64 (do
        storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis 0
        subU64At mData MktOff.activeLegs 1; syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
        if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
           (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0) :=
      ms_bind0 (ms_leg_storeU8 LegOff.side (Nat.le_of_lt hPNW) hLt8 (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
      ms_bind0 (ms_leg_storeU64 LegOff.rawBasis (Nat.le_of_lt hPNW) hLt8 (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
      ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
      ms_bind_le (d1 := 40) (d2 := 24) (by omega) (ms_syncLegMargins (Nat.le_of_lt hPNW) hLt8 fun _ h => Or.inr (Or.inr h)) fun _ =>
      ms_le (by omega) <| ms_bind0 (ms_freeLegIfEmpty hPNW hLt8 fun _ h => Or.inr (Or.inr h)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_ite (fun _ => ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) fun _ h => Or.inr (Or.inl h)) (fun _ => ms_pure _)
    apply ms_ite
    · intro _
      exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_req_bind _ _ fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)) fun _ =>
        ms_bind0 (ms_storeU64_mkt MktOff.rawBasisLong hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
        ms_bind_le (d1 := 8) (d2 := 144) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)) fun _ =>
        ms_bind0 (ms_storeU64_mkt MktOff.adlLong hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => ms_le (by omega) hEnd
    · intro _
      exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_req_bind _ _ fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)) fun _ =>
        ms_bind0 (ms_storeU64_mkt MktOff.rawBasisShort hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
        ms_bind_le (d1 := 8) (d2 := 144) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)) fun _ =>
        ms_bind0 (ms_storeU64_mkt MktOff.adlShort hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => ms_le (by omega) hEnd
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k6).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) fun h' => h'.elim (prot_not_mktMut hB hndM hMSz hMMag hP) (prot_not_pflMut hB hndP hPSz hP))

private theorem op15_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleForceClosePair at hCall
  obtain ⟨⟨dex, mkt, pflL, pflS, _, _⟩, s0, hP4, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict4_ok_pure hP4; rw [hs0] at hP4 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [UserSecurity.requireWritable_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [(requireKeyNe_ok h5).1] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; rw [hs7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, _, hPLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; rw [hs8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hs9, _, hPSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h9; rw [hs9] at k9
  obtain ⟨_, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4
  obtain ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jpL, hjpL, rfl, _, hndPLFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPL
  obtain ⟨jpS, hjpS, rfl, _, hndPSFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndPL := hndPLFn ndPL; have hndPS := hndPSFn ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPLSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjpL hndPL hPLLen
  have hPSSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjpS hndPS hPSLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  have hPLNW := slot_data_nw progId hB hjpL hndPL hPLSz
  have hPSNW := slot_data_nw progId hB hjpS hndPS hPSSz
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)
  let R15 : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fLData x ∨ PflMutSpan fSData x
  have hBody : MemSpec R15 512 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fLData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fSData + PflOff.dex) PErr.dexMismatch
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      let curSlot ← Program.getClockSlot
      let unlockSlot ← checkedAdd64 (← loadU64 mData MktOff.windDownSlot) (← loadU64 mData MktOff.exitWindow)
      SolanaM.require (curSlot >= unlockSlot) PErr.exitWindowActive
      let mid ← loadU64 mData MktOff.marketId
      let slotL ← findLegLoop fLData mid 0; let slotS ← findLegLoop fSData mid 0
      SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
      let lpL := legPtrAt fLData slotL; let lpS := legPtrAt fSData slotS
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (lpL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (lpS + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpL LegOff.side) == SIDE_LONG && (← loadU8 lpS LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData fLData slotL curSlot false
      let _ ← settleAndRefreshLeg dData mData fSData slotS curSlot false
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      SolanaM.require (rLegL > 0 && rLegS > 0) PErr.invalidParams
      let eL0 ← legEffectiveQty mData lpL; let eS0 ← legEffectiveQty mData lpS
      let effL := if eL0 == 0 then 1 else eL0; let effS := if eS0 == 0 then 1 else eS0
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let q1 := if effL < effS then effL else effS; let q2 := if oiL < oiS then oiL else oiS
      let q := if q1 < q2 then q1 else q2
      SolanaM.require (q > 0) PErr.nonzeroOi
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      let redL ← proportionalRawRedU64 q rLegL rMktL oiL; let redS ← proportionalRawRedU64 q rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - q; let oiS' := oiS - q; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 lpL LegOff.rawBasis rLegL'; storeU64 lpS LegOff.rawBasis rLegS'
      if rLegL' == 0 then storeU8 lpL LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then storeU8 lpS LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
      freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
      if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      log64 EvtTag.forceClose mid q oiL' curSlot) := by
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _; apply ms_req_bind _ _; intro _
    apply ms_bind_le (d1 := 40) (d2 := 472) (by omega) (ms_of_cfs cfs_getClockSlot); intro curSlot
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_checkedAdd64 _ _)); intro _; apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
    apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fLData mid 8 0 (by decide))); intro slotL
    apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fSData mid 8 0 (by decide))); intro slotS
    apply ms_req_bind _ _; intro hLtB
    have ⟨hLtL, hLtS⟩ : slotL.toNat < 8 ∧ slotS.toNat < 8 := by
      have hB' := Bool.and_eq_true_iff.mp hLtB
      exact ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB'.1), UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB'.2)⟩
    apply ms_have; apply ms_have
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    have hAfterSide : MemSpec R15 472 (do
        let _ ← settleAndRefreshLeg dData mData fLData slotL curSlot false
        let _ ← settleAndRefreshLeg dData mData fSData slotS curSlot false
        let rLegL ← loadU64 (legPtrAt fLData slotL) LegOff.rawBasis; let rLegS ← loadU64 (legPtrAt fSData slotS) LegOff.rawBasis
        SolanaM.require (rLegL > 0 && rLegS > 0) PErr.invalidParams
        let eL0 ← legEffectiveQty mData (legPtrAt fLData slotL); let eS0 ← legEffectiveQty mData (legPtrAt fSData slotS)
        let effL := if eL0 == 0 then 1 else eL0; let effS := if eS0 == 0 then 1 else eS0
        let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
        let q1 := if effL < effS then effL else effS; let q2 := if oiL < oiS then oiL else oiS
        let q := if q1 < q2 then q1 else q2
        SolanaM.require (q > 0) PErr.nonzeroOi
        let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
        let redL ← proportionalRawRedU64 q rLegL rMktL oiL; let redS ← proportionalRawRedU64 q rLegS rMktS oiS
        SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
        let oiL' := oiL - q; let oiS' := oiS - q; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
        SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
        storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
        let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
        storeU64 (legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (legPtrAt fSData slotS) LegOff.rawBasis rLegS'
        if rLegL' == 0 then storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
        if rLegS' == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
        syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
        freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
        if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        log64 EvtTag.forceClose mid q oiL' curSlot) := by
      apply ms_bind_le (d1 := 56) (d2 := 416) (by omega) (ms_settleAndRefreshLeg false true hDNW hMNW (Nat.le_of_lt hPLNW) hLtL (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h)))); intro _
      apply ms_bind_le (d1 := 56) (d2 := 360) (by omega) (ms_settleAndRefreshLeg false true hDNW hMNW (Nat.le_of_lt hPSNW) hLtS (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inr h)))); intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rLegL; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rLegS
      apply ms_req_bind _ _; intro _
      apply ms_bind_le (d1 := 8) (d2 := 336) (by omega) (ms_of_cfs (cfs_legEffectiveQty _ _)); intro eL0
      apply ms_bind_le (d1 := 8) (d2 := 328) (by omega) (ms_of_cfs (cfs_legEffectiveQty _ _)); intro eS0
      apply ms_have; apply ms_have
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiL; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiS
      apply ms_have; apply ms_have; apply ms_have; apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rMktL; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rMktS
      apply ms_bind_le (d1 := 8) (d2 := 320) (by omega) (ms_proportionalRawRedU64 _ _ _ _); intro redL
      apply ms_bind_le (d1 := 8) (d2 := 312) (by omega) (ms_proportionalRawRedU64 _ _ _ _); intro redS
      apply ms_req_bind _ _; intro _; apply ms_have; apply ms_have; apply ms_have; apply ms_have; apply ms_req_bind _ _; intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.oiLong hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.oiShort hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisLong hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.rawBasisShort hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_bind_le (d1 := 8) (d2 := 304) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.adlLong hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_bind_le (d1 := 8) (d2 := 296) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
      apply ms_bind0 (ms_storeU64_mkt MktOff.adlShort hMNW (by decide) fun _ h => Or.inr (Or.inl h)); intro _
      apply ms_have; apply ms_have
      apply ms_bind0 (ms_leg_storeU64 LegOff.rawBasis (Nat.le_of_lt hPLNW) hLtL (by decide) fun _ h => Or.inr (Or.inr (Or.inl h))); intro _
      apply ms_bind0 (ms_leg_storeU64 LegOff.rawBasis (Nat.le_of_lt hPSNW) hLtS (by decide) fun _ h => Or.inr (Or.inr (Or.inr h))); intro _
      let mEnd : SolanaM Unit := do
        syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
        freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
        if (rMktL - redL) == 0 && (rMktS - redS) == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        log64 EvtTag.forceClose mid (if (if (if eL0 == 0 then 1 else eL0) < (if eS0 == 0 then 1 else eS0) then (if eL0 == 0 then 1 else eL0) else (if eS0 == 0 then 1 else eS0)) < (if oiL < oiS then oiL else oiS) then (if (if eL0 == 0 then 1 else eL0) < (if eS0 == 0 then 1 else eS0) then (if eL0 == 0 then 1 else eL0) else (if eS0 == 0 then 1 else eS0)) else (if oiL < oiS then oiL else oiS)) (oiL - (if (if (if eL0 == 0 then 1 else eL0) < (if eS0 == 0 then 1 else eS0) then (if eL0 == 0 then 1 else eL0) else (if eS0 == 0 then 1 else eS0)) < (if oiL < oiS then oiL else oiS) then (if (if eL0 == 0 then 1 else eL0) < (if eS0 == 0 then 1 else eS0) then (if eL0 == 0 then 1 else eL0) else (if eS0 == 0 then 1 else eS0)) else (if oiL < oiS then oiL else oiS))) curSlot
      have hEnd : MemSpec R15 128 mEnd :=
        ms_bind_le (d1 := 40) (d2 := 88) (by omega) (ms_syncLegMargins (Nat.le_of_lt hPLNW) hLtL fun _ h => Or.inr (Or.inr (Or.inl h))) fun _ =>
        ms_bind_le (d1 := 40) (d2 := 48) (by omega) (ms_syncLegMargins (Nat.le_of_lt hPSNW) hLtS fun _ h => Or.inr (Or.inr (Or.inr h))) fun _ =>
        ms_le (by omega) <| ms_bind0 (ms_freeLegIfEmpty hPLNW hLtL fun _ h => Or.inr (Or.inr (Or.inl h))) fun _ =>
        ms_bind0 (ms_freeLegIfEmpty hPSNW hLtS fun _ h => Or.inr (Or.inr (Or.inr h))) fun _ =>
        ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
        ms_ite (fun _ => ms_bind0 (ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _))
               (fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _))
      have hAfterS : MemSpec R15 128 (do
          if rLegS - redS == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          mEnd) :=
        ms_ite (fun _ => ms_bind0 (ms_leg_storeU8 LegOff.side (Nat.le_of_lt hPSNW) hLtS (by decide) fun _ h => Or.inr (Or.inr (Or.inr h))) fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => hEnd) (fun _ => hEnd)
      exact ms_le (by omega) <| ms_ite
        (fun _ => ms_bind0 (ms_leg_storeU8 LegOff.side (Nat.le_of_lt hPLNW) hLtL (by decide) fun _ h => Or.inr (Or.inr (Or.inl h))) fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => hAfterS) (fun _ => hAfterS)
    exact ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ => ms_req_bind _ _ fun _ => hAfterSide
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k9).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) fun h1 => h1.elim (prot_not_mktMut hB hndM hMSz hMMag hP) fun h2 => h2.elim (prot_not_pflMut hB hndPL hPLSz hP) (prot_not_pflMut hB hndPS hPSSz hP))

private theorem op16_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleResolveMarket at hCall
  obtain ⟨⟨dex, mkt, _, _⟩, s0, hP2, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict2_ok_pure hP2; rw [hs0] at hP2 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hs3, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h3; rw [hs3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hs4, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k4
  obtain ⟨_, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let R16 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x
  have hBody : MemSpec R16 0 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      SolanaM.require ((← loadU64 mData MktOff.oiLong) == 0 && (← loadU64 mData MktOff.oiShort) == 0 &&
                       (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
                       (← loadU64 mData MktOff.activeLegs) == 0) PErr.nonzeroOi
      let rPool ← loadU64 mData MktOff.realizedPool; let totPnl ← loadU64 mData MktOff.totalPosPnl
      let resNum := if rPool < totPnl then rPool else totPnl
      storeU64 mData MktOff.resolvedNum resNum; storeU64 mData MktOff.resolvedDen totPnl
      storeU8 mData MktOff.status STATUS_RESOLVED; sweepResolvedDust dData mData
      log64 EvtTag.resolve (← loadU64 mData MktOff.marketId) resNum totPnl 0) := by
    have hAfterReq : MemSpec R16 0 (do
        let rPool ← loadU64 mData MktOff.realizedPool; let totPnl ← loadU64 mData MktOff.totalPosPnl
        let resNum := if rPool < totPnl then rPool else totPnl
        storeU64 mData MktOff.resolvedNum resNum; storeU64 mData MktOff.resolvedDen totPnl
        storeU8 mData MktOff.status STATUS_RESOLVED; sweepResolvedDust dData mData
        log64 EvtTag.resolve (← loadU64 mData MktOff.marketId) resNum totPnl 0) :=
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_have <|
      ms_bind0 (ms_storeU64_mkt MktOff.resolvedNum hMNW (by decide) fun _ => Or.inr) fun _ =>
      ms_bind0 (ms_storeU64_mkt MktOff.resolvedDen hMNW (by decide) fun _ => Or.inr) fun _ =>
      ms_bind0 (ms_storeU8_mkt MktOff.status hMNW (by decide) fun _ => Or.inr) fun _ =>
      ms_bind0 (ms_sweepResolvedDust hDNW hMNW (fun _ => Or.inl) (fun _ => Or.inr)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _)
    exact ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)) fun _ => ms_req_bind _ _ fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_req_bind _ _ fun _ => hAfterReq
  have hM := (hBody sPre () sPost (Nat.zero_le _) (by rw [hRes.1]; decide) k4).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP))

private theorem op17_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  let sPre := serializeTx c metas signers ix progId
  unfold Program.handleClaimResolved at hCall
  obtain ⟨⟨dex, mkt, pfl, _, _⟩, s0, hP3, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict3_ok_pure hP3; rw [hs0] at hP3 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure h2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hs4, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hs5, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; rw [hs5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k6
  obtain ⟨_, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  obtain ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hDNW := Nat.le_of_lt (slot_data_nw progId hB hjd hndD hDSz)
  have hMNW := Nat.le_of_lt (slot_data_nw progId hB hjm hndM hMSz)
  have hPNW := slot_data_nw progId hB hjp hndP hPSz
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
  let R17 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fData x
  have hBody : MemSpec R17 16 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (fData + PflOff.dex) PErr.dexMismatch
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_RESOLVED) PErr.invalidStatus
      let mid ← loadU64 mData MktOff.marketId; let slotIdx ← findLegLoop fData mid 0
      SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
      let lp := legPtrAt fData slotIdx
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (lp + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lp LegOff.side) == SIDE_FLAT && (← loadU64 lp LegOff.rawBasis) == 0) PErr.nonzeroOi
      let posPnl ← loadU64 lp LegOff.posPnl; let resNum ← loadU64 mData MktOff.resolvedNum; let resDen ← loadU64 mData MktOff.resolvedDen
      let pay ← if resDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl resNum resDen
      if pay > 0 then
        subU64At mData MktOff.realizedPool pay; subU64At dData DexOff.totalResidual pay
        addU64At fData PflOff.capital pay; addU64At dData DexOff.totalCapital pay
      if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl
      storeU64 lp LegOff.posPnl 0; freeLegIfEmpty fData slotIdx; sweepResolvedDust dData mData) := by
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _; apply ms_req_bind _ _; intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro mid
    apply ms_bind0 (ms_of_cfs (cfs_findLegLoop fData mid 8 0 (by decide))); intro slotIdx
    apply ms_req_bind _ _; intro hLtB
    have hLt8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
    apply ms_have; apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
    apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro _
    have hAfterReq : MemSpec R17 16 (do
        let posPnl ← loadU64 (legPtrAt fData slotIdx) LegOff.posPnl
        let resNum ← loadU64 mData MktOff.resolvedNum; let resDen ← loadU64 mData MktOff.resolvedDen
        let pay ← if resDen == 0 || posPnl == 0 then pure 0 else mulDiv64 posPnl resNum resDen
        if pay > 0 then
          subU64At mData MktOff.realizedPool pay; subU64At dData DexOff.totalResidual pay
          addU64At fData PflOff.capital pay; addU64At dData DexOff.totalCapital pay
        if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl
        storeU64 (legPtrAt fData slotIdx) LegOff.posPnl 0; freeLegIfEmpty fData slotIdx; sweepResolvedDust dData mData) := by
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro posPnl
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro resNum
      apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro resDen
      have hTail : MemSpec R17 0 (do
          storeU64 (legPtrAt fData slotIdx) LegOff.posPnl 0; freeLegIfEmpty fData slotIdx; sweepResolvedDust dData mData) :=
        ms_bind0 (ms_leg_storeU64 LegOff.posPnl (Nat.le_of_lt hPNW) hLt8 (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
        ms_bind0 (ms_freeLegIfEmpty hPNW hLt8 fun _ h => Or.inr (Or.inr h)) fun _ =>
        ms_sweepResolvedDust hDNW hMNW (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h))
      have hAfterPay : ∀ pay : UInt64, MemSpec R17 0 (do
          if pay > 0 then
            subU64At mData MktOff.realizedPool pay; subU64At dData DexOff.totalResidual pay
            addU64At fData PflOff.capital pay; addU64At dData DexOff.totalCapital pay
          if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl
          storeU64 (legPtrAt fData slotIdx) LegOff.posPnl 0; freeLegIfEmpty fData slotIdx; sweepResolvedDust dData mData) := fun pay =>
        have hAfterP : MemSpec R17 0 (do
            if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl
            storeU64 (legPtrAt fData slotIdx) LegOff.posPnl 0; freeLegIfEmpty fData slotIdx; sweepResolvedDust dData mData) :=
          ms_ite (fun _ => ms_bind0 (ms_subU64At_mkt MktOff.totalPosPnl hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => hTail) (fun _ => hTail)
        ms_ite (fun _ =>
          ms_bind0 (ms_subU64At_mkt MktOff.realizedPool hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
          ms_bind0 (ms_addU64At_pfl PflOff.capital (Nat.le_of_lt hPNW) (by decide) fun _ h => Or.inr (Or.inr h)) fun _ =>
          ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ => hAfterP) (fun _ => hAfterP)
      exact ms_ite (fun _ => ms_le (by omega) (ms_bind0 (ms_pure 0) hAfterPay))
        (fun _ => ms_bind_le (d1 := 8) (d2 := 8) (by omega) (ms_of_cfs (cfs_mulDiv64 _ _ _)) fun p => ms_le (by omega) (hAfterPay p))
    exact ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ => ms_req_bind _ _ fun _ => hAfterReq
  have hM := (hBody sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) k6).2.2.2
  exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
    hM x (prot_in_slot hB hP).1 (fun h => h.elim (prot_not_dex hB hndD hDSz hP) fun h' => h'.elim (prot_not_mktMut hB hndM hMSz hMMag hP) (prot_not_pflMut hB hndP hPSz hP))

private theorem op8_mem_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp lpTok vp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧
      UserSecurity.AccInTx n dex s lp ∧ UserSecurity.AccInTx n dex s lpTok ∧ UserSecurity.AccInTx n dex s vp ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem lp = ABI.nonDupMarker ∧
      s.mem lpTok = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧ s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vp 253 x → s'.mem x = s.mem x) ∨
       (s.mem receipt = ABI.nonDupMarker ∧ s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨
          LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.owner)) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vp 253 x → s'.mem x = s.mem x))) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vp, tokP, ix, pid⟩, s0, hP8, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parse8_ok_pure hP8; rw [hs0] at hP8 k0
  obtain ⟨n, h0, _, hRD, hRM, hRR, hRLp, hRLT, hRMint, hRV, hRT⟩ := UserSecurity.parse8_reach hP8
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨ndD, hs1⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h1; rw [hs1] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨ndM, hs2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h2; rw [hs2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨ndLp, hs3⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h3; rw [hs3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨ndLT, hs4⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; rw [hs4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨ndMint, hs5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; rw [hs5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨ndV, hs6⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h6; rw [hs6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨ndT, hs7⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h7; rw [hs7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [(UserSecurity.require_ok_elim h8).2] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hs9, hLpSig⟩ := UserSecurity.requireSigner_ok_pure h9; rw [hs9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; rw [UserSecurity.requireWritable_ok_pure h10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; rw [UserSecurity.requireWritable_ok_pure h11] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hs12, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; rw [hs12] at k12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨hs13, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; rw [hs13] at k13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; rw [(requireKeyEq_ok h14).1] at k14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨hs15, hDvm⟩ := checkDexVaultAndMint_ok h15; rw [hs15] at k15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; rw [(requireKeyNe_ok h16).1] at k16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; rw [(UserSecurity.loadU8_ok_pure h17).2] at k17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; rw [(UserSecurity.require_ok_elim h18).2] at k18
  obtain ⟨amt, s19, h19, k19⟩ := bind_ok_elim k18; rw [(UserSecurity.loadU64_ok_pure h19).2] at k19
  obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; rw [(UserSecurity.require_ok_elim h20).2] at k20
  have ⟨donate, k21⟩ : ∃ donate : UInt8, (do
      let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
      if donate != 0 then
        tokenTransferChecked tokP lpTok mint vp lp amt dec
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
      else
        let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
        let ins ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
        let isEmpty := (← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort) == 0 &&
                       (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0
        let fronted ← if isEmpty then pure 0 else loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
        SolanaM.require (fronted == 0) PErr.nonzeroState
        let nav := ins
        Program.requireNonDup receipt; Program.requireWritable receipt
        Program.requireKeyEq (AccountView.ownerPtr receipt) pid Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen receipt) == InsOff.size) Err.invalidAccountData
        let rData := AccountView.dataPtr receipt
        let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
        if (← loadU32 rData InsOff.magic) == 0 then
          zeroWordsLoop rData 0 (InsOff.size >>> 3); storeU32 rData InsOff.magic MAGIC_INSURANCE
          storeU64 rData InsOff.marketId mid; pubkeyCopy (rData + InsOff.owner) (AccountView.keyPtr lp)
          pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
        else
          SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
          Program.requireKeyEq (AccountView.keyPtr lp) (rData + InsOff.owner) PErr.ownerMismatch
          Program.requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
          SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
        let minted ← if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
                     else do SolanaM.require (nav > 0) PErr.nonzeroState; mulDiv64 amt totSh nav
        SolanaM.require (minted > 0) PErr.invalidParams
        tokenTransferChecked tokP lpTok mint vp lp amt dec
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
        if totSh == 0 && nav > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares nav
        addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
        addU64At rData InsOff.shares minted
        let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) s = .ok () s' := by
    rcases ite_bind_ok_elim k20 with ⟨_, d, sd, hd, kd⟩ | ⟨_, d, sd, hd, kd⟩
    · rw [(UserSecurity.loadU8_ok_pure hd).2] at kd; exact ⟨d, kd⟩
    · cases hd; exact ⟨0, kd⟩
  obtain ⟨dec, s22, h22, k22⟩ := bind_ok_elim k21; rw [(UserSecurity.loadU8_ok_pure h22).2] at k22
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ix pid h0).1 mkt hRM ndM
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix pid h0).1 lp hRLp ndLp; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix pid h0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix pid h0).1 mint hRMint ndMint; have ⟨hVLo, hVHi⟩ := (hWf n dex ix pid h0).1 vp hRV ndV
  have ⟨hTLo, hTHi⟩ := (hWf n dex ix pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := dex) (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := mkt) (by omega)]; rw [hMLen] at hMHi; omega
  rcases ite_ok_elim k22 with ⟨_, kDon⟩ | ⟨_, kNonDon⟩
  · obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim kDon
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokP lpTok mint vp lp amt dec s sX hCpi (by omega) hSpHi
      hTLo (by omega) hLTLo (by omega) hMintLo (by omega) hVLo (by omega) hLpLo (by omega) hDvm.2.2 hX
    let R8d : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ MktMutSpan (AccountView.dataPtr mkt) x
    have hSuf : MemSpec R8d 0 (do addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt; addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt; addU64At (AccountView.dataPtr mkt) MktOff.insurance amt) :=
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
      ms_addU64At_mkt MktOff.insurance hMNW (by decide) fun _ => Or.inr
    have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 := u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    have hSM := (hSuf sX () s' (Nat.zero_le _) (by rw [hGen.2.2.1, hSub376]; omega) kX).2.2.2
    exact ⟨n, dex, mkt, receipt, lp, lpTok, vp, ix, pid, h0, hRD, hRM, hRR, hRLp, hRLT, hRV, ndD, ndM, ndLp, ndLT, ndV, hLpSig, hDLen, hMLen, hMMag,
      hGen.2.2.2.1, hGen.2.2.2.2.1, Or.inl fun x hxLo hND hNM hNLT hNV => (hSM x hxLo fun h => h.elim hND hNM).trans (hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNV)⟩
  · obtain ⟨totSh, q1, hq1, kq⟩ := bind_ok_elim kNonDon; rw [(UserSecurity.loadU64_ok_pure hq1).2] at kq
    obtain ⟨ins, q2, hq2, kq⟩ := bind_ok_elim kq; rw [(UserSecurity.loadU64_ok_pure hq2).2] at kq
    obtain ⟨oiL, q3, hq3, kq⟩ := bind_ok_elim kq; rw [(UserSecurity.loadU64_ok_pure hq3).2] at kq
    obtain ⟨oiS, q4, hq4, kq⟩ := bind_ok_elim kq; rw [(UserSecurity.loadU64_ok_pure hq4).2] at kq
    obtain ⟨rL, q5, hq5, kq⟩ := bind_ok_elim kq; rw [(UserSecurity.loadU64_ok_pure hq5).2] at kq
    obtain ⟨rS, q6, hq6, kq⟩ := bind_ok_elim kq; rw [(UserSecurity.loadU64_ok_pure hq6).2] at kq
    have ⟨fronted, kq1⟩ : ∃ fronted : UInt64, (do
        SolanaM.require (fronted == 0) PErr.nonzeroState
        Program.requireNonDup receipt; Program.requireWritable receipt
        Program.requireKeyEq (AccountView.ownerPtr receipt) pid Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen receipt) == InsOff.size) Err.invalidAccountData
        let rData := AccountView.dataPtr receipt
        let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
        if (← loadU32 rData InsOff.magic) == 0 then
          zeroWordsLoop rData 0 (InsOff.size >>> 3); storeU32 rData InsOff.magic MAGIC_INSURANCE
          storeU64 rData InsOff.marketId mid; pubkeyCopy (rData + InsOff.owner) (AccountView.keyPtr lp)
          pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
        else
          SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
          Program.requireKeyEq (AccountView.keyPtr lp) (rData + InsOff.owner) PErr.ownerMismatch
          Program.requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
          SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
        let minted ← if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
                     else do SolanaM.require (ins > 0) PErr.nonzeroState; mulDiv64 amt totSh ins
        SolanaM.require (minted > 0) PErr.invalidParams
        tokenTransferChecked tokP lpTok mint vp lp amt dec
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
        if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
        addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
        addU64At rData InsOff.shares minted
        let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) s = .ok () s' := by
      rcases ite_bind_ok_elim kq with ⟨_, fr, sf, hf, kf⟩ | ⟨_, fr, sf, hf, kf⟩
      · cases hf; exact ⟨0, kf⟩
      · rw [(UserSecurity.loadU64_ok_pure hf).2] at kf; exact ⟨fr, kf⟩
    obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim kq1; rw [(UserSecurity.require_ok_elim hr1).2] at kr1
    obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; have ⟨ndR, hsr2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok hr2; rw [hsr2] at kr2
    obtain ⟨_, r3, hr3, kr3⟩ := bind_ok_elim kr2; rw [UserSecurity.requireWritable_ok_pure hr3] at kr3
    obtain ⟨_, r4, hr4, kr4⟩ := bind_ok_elim kr3; rw [(requireKeyEq_ok hr4).1] at kr4
    obtain ⟨rLen, r5, hr5, kr5⟩ := bind_ok_elim kr4; have ⟨hrLenV, hsr5⟩ := UserSecurity.loadU64_ok_pure hr5; rw [hsr5] at kr5
    obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; have ⟨hrLenB, hsr6⟩ := UserSecurity.require_ok_elim hr6; rw [hsr6] at kr6
    have hRLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
    obtain ⟨mid, r7, hr7, kr7⟩ := bind_ok_elim kr6; rw [(UserSecurity.loadU64_ok_pure hr7).2] at kr7
    obtain ⟨rMag, r8, hr8, kr8⟩ := bind_ok_elim kr7; have ⟨hrMagV, hsr8⟩ := UserSecurity.loadU32_ok_pure hr8; rw [hsr8] at kr8
    have ⟨_, hRHi⟩ := (hWf n dex ix pid h0).1 receipt hRR ndR
    have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat < 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := receipt) (by omega)]; rw [hRLen] at hRHi; omega
    let R8r : UInt64 → Prop := inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat
    have ⟨sR, hRecCase, hCpiR, hSpR, hMemR, kR⟩ : ∃ sR : SvmState,
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨
          LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.owner)) ∧
        sR.cpiHandler = defaultCpiHandler ∧ sR.stackSp = s.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sR.mem x = s.mem x) ∧
        (do
          let minted ← if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
                       else do SolanaM.require (ins > 0) PErr.nonzeroState; mulDiv64 amt totSh ins
          SolanaM.require (minted > 0) PErr.invalidParams
          tokenTransferChecked tokP lpTok mint vp lp amt dec
          addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
          addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
          addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
          if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
          addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
          addU64At (AccountView.dataPtr receipt) InsOff.shares minted
          let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) sR = .ok () s' := by
      rcases ite_ok_elim kr8 with ⟨hZ, kZ⟩ | ⟨_, kNZ⟩
      · have hMag0 : s.readU32 (AccountView.dataPtr receipt) = 0 := by have hE := beq_iff_eq.mp hZ; rw [hrMagV] at hE; simpa [InsOff.magic, u64_add_0] using hE
        obtain ⟨_, b1, hb1, kz1⟩ := bind_ok_elim kZ; have ⟨c1, l1, d1, m1⟩ := ms_of_cfs (cfs_zeroWordsLoop_in (R := R8r) hRNW (fun _ h => h) 11 0 _ (by decide) (by decide)) s _ b1 (Nat.zero_le _) hSpHi hb1
        obtain ⟨_, b2, hb2, kz2⟩ := bind_ok_elim kz1; have ⟨c2, l2, d2, m2⟩ := ms_of_cfs (cfs_storeU32_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) b1 _ b2 (Nat.zero_le _) (by omega) hb2
        obtain ⟨_, b3, hb3, kz3⟩ := bind_ok_elim kz2; have ⟨c3, l3, d3, m3⟩ := ms_of_cfs (cfs_storeU64_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) b2 _ b3 (Nat.zero_le _) (by omega) hb3
        obtain ⟨_, b4, hb4, kz4⟩ := bind_ok_elim kz3; have ⟨c4, l4, d4, m4⟩ := ms_of_cfs (cfs_pubkeyCopy_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) b3 _ b4 (Nat.zero_le _) (by omega) hb4
        obtain ⟨_, b5, hb5, kz5⟩ := bind_ok_elim kz4; have ⟨c5, l5, d5, m5⟩ := ms_of_cfs (cfs_pubkeyCopy_in (R := R8r) (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) (fun _ h => h)) b4 _ b5 (Nat.zero_le _) (by omega) hb5
        exact ⟨b5, Or.inl hMag0, c5.trans (c4.trans (c3.trans (c2.trans (c1.trans hCpi)))), UInt64.toNat_inj.mp (by omega),
          fun x hx hN => (m5 x hx hN).trans ((m4 x hx hN).trans ((m3 x hx hN).trans ((m2 x hx hN).trans (m1 x hx hN)))), kz5⟩
      · obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim kNZ; rw [(UserSecurity.loadU32_ok_pure hu1).2] at ku1
        obtain ⟨_, u2, hu2, ku2⟩ := bind_ok_elim ku1; rw [(UserSecurity.require_ok_elim hu2).2] at ku2
        obtain ⟨_, u3, hu3, ku3⟩ := bind_ok_elim ku2; have ⟨hsu3, hLpOwn⟩ := requireKeyEq_ok hu3; rw [hsu3] at ku3
        obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3; rw [(requireKeyEq_ok hu4).1] at ku4
        obtain ⟨_, u5, hu5, ku5⟩ := bind_ok_elim ku4; rw [(UserSecurity.loadU64_ok_pure hu5).2] at ku5
        obtain ⟨_, u6, hu6, ku6⟩ := bind_ok_elim ku5; rw [(UserSecurity.require_ok_elim hu6).2] at ku6
        exact ⟨s, Or.inr hLpOwn, hCpi, rfl, fun _ _ _ => rfl, ku6⟩
    have ⟨minted, sM, hCpiM, hSpMLo, hSpMHi, hMemM, kM⟩ : ∃ (minted : UInt64) (sM : SvmState),
        sM.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sM.stackSp.toNat ∧ sM.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sR.mem x) ∧
        (do
          SolanaM.require (minted > 0) PErr.invalidParams
          tokenTransferChecked tokP lpTok mint vp lp amt dec
          addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
          addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
          addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
          if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
          addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
          addU64At (AccountView.dataPtr receipt) InsOff.shares minted
          let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) sM = .ok () s' := by
      rcases ite_ok_elim kR with ⟨_, kT0⟩ | ⟨_, kTNZ⟩
      · obtain ⟨_, w1, hw1, kw1⟩ := bind_ok_elim kT0; rw [(UserSecurity.require_ok_elim hw1).2] at kw1
        obtain ⟨m, w2, hw2, kw2⟩ := bind_ok_elim kw1; cases hw2
        exact ⟨amt, sR, hCpiR, by rw [hSpR]; omega, by rw [hSpR]; exact hSpHi, fun _ _ => rfl, kw2⟩
      · obtain ⟨_, w1, hw1, kw1⟩ := bind_ok_elim kTNZ; rw [(UserSecurity.require_ok_elim hw1).2] at kw1
        obtain ⟨m, sM, hm, km⟩ := bind_ok_elim kw1
        have ⟨cM, leM, drM, mM⟩ := ms_of_cfs (R := fun _ => False) (cfs_mulDiv64 amt totSh ins) sR m sM (by rw [hSpR]; omega) (by rw [hSpR]; exact hSpHi) hm
        exact ⟨m, sM, cM.trans hCpiR, by rw [hSpR] at drM; omega, Nat.le_trans leM (by rw [hSpR]; exact hSpHi), fun x hx => mM x hx id, km⟩
    obtain ⟨_, sM1, hM1, kM1⟩ := bind_ok_elim kM; rw [(UserSecurity.require_ok_elim hM1).2] at kM1
    obtain ⟨_, sX, hX, kX⟩ := bind_ok_elim kM1
    have hMemMs : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8r x → sM.mem x = s.mem x := fun x hx hN => (hMemM x hx).trans (hMemR x hx hN)
    have hTokM : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr tokP) = splTokenProgId := by
      have hK := keyPtr_toNat (a := tokP) (by omega)
      exact (ChainLift.readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
        hMemMs x hxLo (hdr88_not_in_wf_data hWf h0 hRT hRR ndT ndR hRLen (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))).trans hDvm.2.2
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokP lpTok mint vp lp amt dec sM sX hCpiM (by omega) hSpMHi
      hTLo (by omega) hLTLo (by omega) hMintLo (by omega) hVLo (by omega) hLpLo (by omega) hTokM hX
    have hOwnPre : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey sM (AccountView.ownerPtr a) = splTokenProgId →
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) = splTokenProgId := fun a ha nda hO => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda; have hP40 := ownerPtr_toNat (a := a) (by omega)
      exact (ChainLift.readPubkey_eq_of_mem_agree (by rw [hP40]; omega) (by rw [hP40]; omega) fun x hxLo hx =>
        hMemMs x hxLo (hdr88_not_in_wf_data hWf h0 ha hRR nda ndR hRLen (by unfold inSpanNat at hx ⊢; rw [hP40] at hx; omega))).symm.trans hO
    let R8 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ MktMutSpan (AccountView.dataPtr mkt) x ∨ R8r x
    have hSufTail : MemSpec R8 40 (do
        addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
        addU64At (AccountView.dataPtr receipt) InsOff.shares minted
        let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) :=
      ms_bind0 (ms_addU64At_mkt MktOff.totalInsShares hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) fun _ h => Or.inr (Or.inr h))) fun _ =>
      ms_bind_r0 (ms_of_cfs cfs_getClockSlot) fun _ => ms_have <|
      ms_of_cfs (cfs_storeU32_in (sz := InsOff.size.toNat) (Nat.le_of_lt hRNW) (by decide) fun _ h => Or.inr (Or.inr h))
    have hSuf : MemSpec R8 40 (do
        addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
        addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
        if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
        addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
        addU64At (AccountView.dataPtr receipt) InsOff.shares minted
        let curSlot ← Program.getClockSlot; let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) :=
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
      ms_bind0 (ms_of_cfs (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl)) fun _ =>
      ms_bind0 (ms_addU64At_mkt MktOff.insurance hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ =>
      ms_ite (fun _ => ms_bind0 (ms_addU64At_mkt MktOff.totalInsShares hMNW (by decide) fun _ h => Or.inr (Or.inl h)) fun _ => hSufTail) (fun _ => hSufTail)
    have hSub376 : (sM.stackSp - 376).toNat = sM.stackSp.toNat - 376 := u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    have hSM := (hSuf sX () s' (by rw [hGen.2.2.1, hSub376]; omega) (by rw [hGen.2.2.1, hSub376]; omega) kX).2.2.2
    exact ⟨n, dex, mkt, receipt, lp, lpTok, vp, ix, pid, h0, hRD, hRM, hRR, hRLp, hRLT, hRV, ndD, ndM, ndLp, ndLT, ndV, hLpSig, hDLen, hMLen, hMMag,
      hOwnPre lpTok hRLT ndLT hGen.2.2.2.1, hOwnPre vp hRV ndV hGen.2.2.2.2.1,
      Or.inr ⟨ndR, hRLen, hRecCase, fun x hxLo hND hNM hNR hNLT hNV =>
        (hSM x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNR).trans ((hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNV).trans (hMemMs x hxLo hNR))⟩⟩

private theorem op8_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, mkt, rec, lp, lt, vp, _, _, hP0, hRD, hRM, hRR, hRLp, hRLT, hRV, ndD, ndM, ndLp, ndLT, ndV, hLpSig, hDLen, hMLen, hMMag, hLTO, hVpO, hCase⟩ :=
    op8_mem_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jlp, hjlp, rfl, _, hndLpFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLp
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndLp := hndLpFn ndLp; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  rcases hCase with hDon | ⟨ndR, hRLen, hRecCase, hFr⟩
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hDon x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (prot_not_spl (hjs := hjlt) hB hNeSpl hndLT (Or.inl hLTO) hP) (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP)
  · obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
    have hndR := hndRFn ndR
    have hRSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjr hndR hRLen
    exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (hRecCase.elim (fun h0 => prot_not_fresh hB hndR (by omega) (by decide) h0 hP)
          (fun hOwn => prot_not_signedIns (hjlp := hjlp) hB hndR hndLp hRSz hLpSig hOwn hP))
        (prot_not_spl (hjs := hjlt) hB hNeSpl hndLT (Or.inl hLTO) hP) (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP)

private theorem op9_mem_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp dt vp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧
      UserSecurity.AccInTx n dex s lp ∧ UserSecurity.AccInTx n dex s dt ∧ UserSecurity.AccInTx n dex s vp ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem receipt = ABI.nonDupMarker ∧
      s.mem lp = ABI.nonDupMarker ∧ s.mem dt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧ s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) = LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.owner) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dt) = splTokenProgId ∧
        ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          ¬ inSpanNat vp 253 x → ¬ inSpanNat dt 253 x → s'.mem x = s.mem x)) := by
  unfold Program.handleWithdrawInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, dt, mint, vp, tokP, ix, pid⟩, s0, hP8, k0⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parseStrict8_ok_pure hP8; rw [hs0] at hP8 k0
  obtain ⟨n, h0, hRD, hRM, hRR, hRLp, hRDT, hRMint, hRV, hRT⟩ := UserSecurity.parseStrict8_reach hP8
  obtain ⟨ndD, ndM, ndR, ndLp, ndDT, ndMint, ndV, ndT⟩ := parseStrict8_nonDup hP8
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim h1).2] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, hLpSig⟩ := UserSecurity.requireSigner_ok_pure h2; rw [hs2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [UserSecurity.requireWritable_ok_pure h3] at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [UserSecurity.requireWritable_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [UserSecurity.requireWritable_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hs6, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; rw [hs7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, _, hRLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; rw [hs8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [(requireKeyEq_ok h9).1] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, hLpOwn⟩ := requireKeyEq_ok h10; rw [hs10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; rw [(requireKeyEq_ok h11).1] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; rw [(UserSecurity.loadU64_ok_pure h12).2] at k12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; rw [(UserSecurity.loadU64_ok_pure h13).2] at k13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; rw [(UserSecurity.require_ok_elim h14).2] at k14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨hs15, hDvm⟩ := checkDexVaultAndMint_ok h15; rw [hs15] at k15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; rw [(requireKeyNe_ok h16).1] at k16
  obtain ⟨ins, s17, h17, k17⟩ := bind_ok_elim k16; rw [(UserSecurity.loadU64_ok_pure h17).2] at k17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; rw [(UserSecurity.loadU8_ok_pure h18).2] at k18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; rw [(UserSecurity.require_ok_elim h19).2] at k19
  obtain ⟨oiL, s20, h20, k20⟩ := bind_ok_elim k19; rw [(UserSecurity.loadU64_ok_pure h20).2] at k20
  obtain ⟨oiS, s21, h21, k21⟩ := bind_ok_elim k20; rw [(UserSecurity.loadU64_ok_pure h21).2] at k21
  obtain ⟨rL, s22, h22, k22⟩ := bind_ok_elim k21; rw [(UserSecurity.loadU64_ok_pure h22).2] at k22
  obtain ⟨rS, s23, h23, k23⟩ := bind_ok_elim k22; rw [(UserSecurity.loadU64_ok_pure h23).2] at k23
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ix pid h0).1 mkt hRM ndM
  have ⟨_, hRHi⟩ := (hWf n dex ix pid h0).1 receipt hRR ndR; have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix pid h0).1 dt hRDT ndDT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix pid h0).1 mint hRMint ndMint; have ⟨hVLo, hVHi⟩ := (hWf n dex ix pid h0).1 vp hRV ndV
  have ⟨hTLo, hTHi⟩ := (hWf n dex ix pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := dex) (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := mkt) (by omega)]; rw [hMLen] at hMHi; omega
  have hRNW : (AccountView.dataPtr receipt).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := receipt) (by omega)]; rw [hRLen] at hRHi; omega
  have ⟨sE, hCpiE, hSpELo, hSpEHi, hMemE, kE⟩ : ∃ sE : SvmState,
      sE.cpiHandler = defaultCpiHandler ∧ 1800 ≤ sE.stackSp.toNat ∧ sE.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x) ∧
      (do
        let burnShares ← loadU64 ix.ptr 1; SolanaM.require (burnShares > 0) PErr.invalidParams
        let curSh ← loadU64 (AccountView.dataPtr receipt) InsOff.shares
        let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
        SolanaM.require (curSh <= totSh) PErr.nonzeroState
        SolanaM.require (curSh >= burnShares) PErr.insufficientFunds
        let payout ← mulDiv64 burnShares ins totSh
        storeU64 (AccountView.dataPtr receipt) InsOff.shares (curSh - burnShares)
        subU64At (AccountView.dataPtr mkt) MktOff.totalInsShares burnShares
        if payout > 0 then
          subU64At (AccountView.dataPtr mkt) MktOff.insurance payout
          subU64At (AccountView.dataPtr dex) DexOff.totalInsurance payout
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance payout
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokP vp mint dt vp payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump) sE = .ok () s' := by
    rcases ite_ok_elim k23 with ⟨_, kNe⟩ | ⟨_, kEm⟩
    · obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim kNe; rw [(UserSecurity.loadU64_ok_pure he1).2] at ke1
      obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim ke1; rw [(UserSecurity.require_ok_elim he2).2] at ke2
      obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2; rw [(UserSecurity.loadU64_ok_pure he3).2] at ke3
      obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3; rw [(UserSecurity.loadU64_ok_pure he4).2] at ke4
      obtain ⟨_, e5, he5, ke5⟩ := bind_ok_elim ke4; rw [(UserSecurity.require_ok_elim he5).2] at ke5
      obtain ⟨_, sE, he6, ke6⟩ := bind_ok_elim ke5
      have ⟨cE, leE, drE, mE⟩ := ms_of_cfs (R := fun _ => False) cfs_getClockSlot s _ sE (by omega) hSpHi he6
      obtain ⟨_, e7, he7, ke7⟩ := bind_ok_elim ke6; rw [(UserSecurity.loadU32_ok_pure he7).2] at ke7
      obtain ⟨_, e8, he8, ke8⟩ := bind_ok_elim ke7; rw [(UserSecurity.require_ok_elim he8).2] at ke8
      exact ⟨sE, cE.trans hCpi, by omega, Nat.le_trans leE hSpHi, fun x hx => mE x hx id, ke8⟩
    · exact ⟨s, hCpi, by omega, hSpHi, fun _ _ => rfl, kEm⟩
  obtain ⟨burnSh, f1, hf1, kf1⟩ := bind_ok_elim kE; rw [(UserSecurity.loadU64_ok_pure hf1).2] at kf1
  obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; rw [(UserSecurity.require_ok_elim hf2).2] at kf2
  obtain ⟨curSh, f3, hf3, kf3⟩ := bind_ok_elim kf2; rw [(UserSecurity.loadU64_ok_pure hf3).2] at kf3
  obtain ⟨totSh, f4, hf4, kf4⟩ := bind_ok_elim kf3; rw [(UserSecurity.loadU64_ok_pure hf4).2] at kf4
  obtain ⟨_, f5, hf5, kf5⟩ := bind_ok_elim kf4; rw [(UserSecurity.require_ok_elim hf5).2] at kf5
  obtain ⟨_, f6, hf6, kf6⟩ := bind_ok_elim kf5; rw [(UserSecurity.require_ok_elim hf6).2] at kf6
  obtain ⟨payout, sM, hf7, kf7⟩ := bind_ok_elim kf6
  have ⟨cM, leM, drM, mM⟩ := ms_of_cfs (R := fun _ => False) (cfs_mulDiv64 burnSh ins totSh) sE payout sM (by omega) hSpEHi hf7
  let R9 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ MktMutSpan (AccountView.dataPtr mkt) x ∨ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x
  obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim kf7
  have ⟨c1, le1, dr1, m1⟩ := ms_of_cfs (R := R9) (cfs_storeU64_in (sz := InsOff.size.toNat) hRNW (by decide) fun _ h => Or.inr (Or.inr h)) sM _ b1 (Nat.zero_le _) (by omega) hb1
  obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1
  have ⟨c2, le2, dr2, m2⟩ := ms_subU64At_mkt (R := R9) MktOff.totalInsShares hMNW (by decide) (fun _ h => Or.inr (Or.inl h)) b1 _ b2 (Nat.zero_le _) (by omega) hb2
  have hMem2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → b2.mem x = s.mem x := fun x hx hN =>
    (m2 x hx hN).trans ((m1 x hx hN).trans ((mM x hx id).trans (hMemE x hx)))
  rcases ite_ok_elim kb2 with ⟨_, kb2P⟩ | ⟨_, kb2Z⟩
  · obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2P
    have ⟨c3, le3, dr3, m3⟩ := ms_subU64At_mkt (R := R9) MktOff.insurance hMNW (by decide) (fun _ h => Or.inr (Or.inl h)) b2 _ b3 (Nat.zero_le _) (by omega) hb3
    obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3
    have ⟨c4, le4, dr4, m4⟩ := ms_of_cfs (R := R9) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b3 _ b4 (Nat.zero_le _) (by omega) hb4
    obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4
    have ⟨c5, le5, dr5, m5⟩ := ms_of_cfs (R := R9) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) b4 _ b5 (Nat.zero_le _) (by omega) hb5
    obtain ⟨dec, b6, hb6, kb6⟩ := bind_ok_elim kb5; rw [(UserSecurity.loadU8_ok_pure hb6).2] at kb6
    obtain ⟨bump, b7, hb7, kb7⟩ := bind_ok_elim kb6; rw [(UserSecurity.loadU8_ok_pure hb7).2] at kb7
    have hMem5 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → b5.mem x = s.mem x := fun x hx hN =>
      (m5 x hx hN).trans ((m4 x hx hN).trans ((m3 x hx hN).trans (hMem2 x hx hN)))
    have hNotR9Hdr : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R9 x := fun a ha nda _ hx h =>
      h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen hx) fun h' =>
        h'.elim (fun hM => hdr88_not_in_wf_data hWf h0 ha hRM nda ndM hMLen hx hM.1) (hdr88_not_in_wf_data hWf h0 ha hRR nda ndR hRLen hx)
    have hTok5 : LeanSVM.Verify.readPubkey b5 (AccountView.keyPtr tokP) = splTokenProgId := by
      have hK := keyPtr_toNat (a := tokP) (by omega)
      exact (ChainLift.readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
        hMem5 x hxLo (hNotR9Hdr tokP hRT ndT x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))).trans hDvm.2.2
    have hOwn5 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey b5 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda; have hO := ownerPtr_toNat (a := a) (by omega)
      exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
        hMem5 x hxLo (hNotR9Hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
    have hDK := keyPtr_toNat (a := dex) (by omega)
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokP vp mint dt vp payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump b5 s'
      (c5.trans (c4.trans (c3.trans (c2.trans (c1.trans (cM.trans hCpiE)))))) (by omega) (by omega)
      hTLo (by omega) hVLo (by omega) hMintLo (by omega) hDTLo (by omega) hVLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) hTok5 kb7
    exact ⟨n, dex, mkt, receipt, lp, dt, vp, ix, pid, h0, hRD, hRM, hRR, hRLp, hRDT, hRV, ndD, ndM, ndR, ndLp, ndDT, ndV, hLpSig, hDLen, hMLen, hMMag, hRLen, hLpOwn,
      Or.inr ⟨(hOwn5 vp hRV ndV).symm.trans hGen.2.2.2.1, (hOwn5 dt hRDT ndDT).symm.trans hGen.2.2.2.2.1,
        fun x hxLo hND hNM hNR hNV hNDT => (hGen.2.2.2.2.2.2.1 x hxLo hNV hNDT).trans (hMem5 x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNR)⟩⟩
  · cases kb2Z
    exact ⟨n, dex, mkt, receipt, lp, dt, vp, ix, pid, h0, hRD, hRM, hRR, hRLp, hRDT, hRV, ndD, ndM, ndR, ndLp, ndDT, ndV, hLpSig, hDLen, hMLen, hMMag, hRLen, hLpOwn,
      Or.inl fun x hxLo hND hNM hNR => hMem2 x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNR⟩

private theorem op9_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨_, dex, mkt, rec, lp, dt, vp, _, _, hP0, hRD, hRM, hRR, hRLp, hRDT, hRV, ndD, ndM, ndR, ndLp, ndDT, ndV, hLpSig, hDLen, hMLen, hMMag, hRLen, hLpOwn, hCase⟩ :=
    op9_mem_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
  obtain ⟨jlp, hjlp, rfl, _, hndLpFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLp
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndLp := hndLpFn ndLp; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hRSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjr hndR hRLen
  rcases hCase with hNoPay | ⟨hVpO, hDTO, hFr⟩
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hNoPay x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (prot_not_signedIns (hjlp := hjlp) hB hndR hndLp hRSz hLpSig hLpOwn hP)
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (prot_not_signedIns (hjlp := hjlp) hB hndR hndLp hRSz hLpSig hLpOwn hP)
        (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP) (prot_not_spl (hjs := hjdt) hB hNeSpl hndDT (Or.inl hDTO) hP)

private theorem op12_tail_ms {R : UInt64 → Prop} {mData fData slotIdx curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode : UInt8}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hLt8 : slotIdx.toNat < MAX_LEGS.toNat)
    (hM : ∀ x, MktMutSpan mData x → R x) (hP : ∀ x, PflMutSpan fData x → R x) :
    MemSpec R 64 (do
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) :=
  have hTail2 : MemSpec R 64 (do syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx; log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) :=
    ms_bind_le (d1 := 40) (d2 := 24) (by omega) (ms_syncLegMargins (Nat.le_of_lt hPNW) hLt8 hP) fun _ =>
    ms_le (by omega) <| ms_bind0 (ms_freeLegIfEmpty hPNW hLt8 hP) fun _ => ms_of_cfs (cfs_log64 _ _ _ _ _)
  ms_bind0 (ms_leg_storeU64 LegOff.rawBasis (Nat.le_of_lt hPNW) hLt8 (by decide) hP) fun _ =>
  ms_ite (fun _ => ms_bind0 (ms_leg_storeU8 LegOff.side (Nat.le_of_lt hPNW) hLt8 (by decide) hP) fun _ =>
    ms_bind0 (ms_subU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hTail2) (fun _ => hTail2)

private theorem op12_mode1_ms {R : UInt64 → Prop}
    {dex mkt liqOwn dData mData fData lData freshCtx slotIdx curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode side : UInt8}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLPNW : lData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt8 : slotIdx.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, MktMutSpan mData x → R x) (hP : ∀ x, PflMutSpan fData x → R x) (hLP : ∀ x, PflMutSpan lData x → R x) :
    MemSpec R 384 (do
      Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwn) (lData + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqLp := legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
      if liqSide == SIDE_FLAT then
        storeU8 liqLp LegOff.side side
        storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        addU64At mData MktOff.activeLegs 1
      addU64At liqLp LegOff.rawBasis rawClose
      syncLegMargins mData lData liqSlot curSlot
      requirePortfolioIm lData freshCtx curSlot
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_requireKeyEq _ _ _)); intro _
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro _; apply ms_req_bind _ _; intro _
  apply ms_findAllocBind (Nat.le_of_lt hLPNW) hLP; intro liqSlot hLtL
  apply ms_have; apply ms_bind0 (ms_of_cfs (cfs_loadU8 _ _)); intro liqSide; apply ms_req_bind _ _; intro _
  apply ms_bind_le (d1 := 56) (d2 := 328) (by omega)
    (ms_settleAndRefreshLeg false false hDNW hMNW (Nat.le_of_lt hLPNW) hLtL hD hM hLP); intro _
  have hAfterFlat : MemSpec R 328 (do
      addU64At (legPtrAt lData liqSlot) LegOff.rawBasis rawClose
      syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) :=
    ms_bind0 (ms_leg_addU64At LegOff.rawBasis (Nat.le_of_lt hLPNW) hLtL (by decide) hLP) fun _ =>
    ms_bind_le (d1 := 40) (d2 := 288) (by omega) (ms_syncLegMargins (Nat.le_of_lt hLPNW) hLtL hLP) fun _ =>
    ms_bind_le (d1 := 192) (d2 := 96) (by omega) (ms_of_cfs (cfs_requirePortfolioIm _ _ _)) fun _ =>
    ms_le (by omega) (op12_tail_ms hMNW hPNW hLt8 hM hP)
  exact ms_ite (fun _ =>
    ms_bind0 (ms_leg_storeU8 LegOff.side (Nat.le_of_lt hLPNW) hLtL (by decide) hLP) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
    ms_bind0 (ms_leg_storeU64 LegOff.entryK (Nat.le_of_lt hLPNW) hLtL (by decide) hLP) fun _ =>
    ms_bind0 (ms_addU64At_mkt MktOff.activeLegs hMNW (by decide) hM) fun _ => hAfterFlat) (fun _ => hAfterFlat)

private theorem op12_mode0_ms {R : UInt64 → Prop}
    {mData fData slotIdx curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode side : UInt8}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hLt8 : slotIdx.toNat < MAX_LEGS.toNat)
    (hM : ∀ x, MktMutSpan mData x → R x) (hP : ∀ x, PflMutSpan fData x → R x) :
    MemSpec R 128 (do
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
      let oiL' := oiL - eff; let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiL; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro oiS
  apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rL; apply ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)); intro rS
  apply ms_have; apply ms_have; apply ms_have
  apply ms_bind_le (d1 := 8) (d2 := 120) (by omega) (ms_of_cfs (cfs_proportionalOiForRawU64 _ _ _)); intro effProp
  apply ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)); intro rL'
  apply ms_bind0 (ms_of_cfs (cfs_checkedSub64 _ _ _)); intro rS'
  have hAfterEff : ∀ eff : UInt64, MemSpec R 88 (do
      let oiL' := oiL - eff; let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := fun _ =>
    ms_have <| ms_have <| ms_req_bind _ _ fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.oiLong hMNW (by decide) hM) fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.oiShort hMNW (by decide) hM) fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.rawBasisLong hMNW (by decide) hM) fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.rawBasisShort hMNW (by decide) hM) fun _ =>
    ms_bind_le (d1 := 8) (d2 := 80) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)) fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.adlLong hMNW (by decide) hM) fun _ =>
    ms_bind_le (d1 := 8) (d2 := 72) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)) fun _ =>
    ms_bind0 (ms_storeU64_mkt MktOff.adlShort hMNW (by decide) hM) fun _ =>
    ms_bind0 (ms_of_cfs (cfs_loadU64 _ _)) fun _ =>
    ms_le (by omega) <| ms_ite
      (fun _ => ms_bind0 (ms_storeU8_mkt MktOff.deficitMode hMNW (by decide) hM) fun _ => op12_tail_ms hMNW hPNW hLt8 hM hP)
      (fun _ => op12_tail_ms hMNW hPNW hLt8 hM hP)
  apply ms_ite _ (fun _ => ms_le (by omega) (hAfterEff _)); intro _
  apply ms_have
  apply ms_bind_le (d1 := 8) (d2 := 112) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
  apply ms_bind_le (d1 := 8) (d2 := 104) (by omega) (ms_of_cfs (cfs_deriveAdlU64 _ _)); intro _
  exact ms_ite (fun _ => ms_le (by omega) (hAfterEff _)) (fun _ => ms_le (by omega) (hAfterEff _))

private theorem op12_mem_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b →
        s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl liqTok vp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mLiqPfl : Option AccountView),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s pfl ∧
      UserSecurity.AccInTx n dex s liqTok ∧ UserSecurity.AccInTx n dex s vp ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem liqTok = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧ s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      (∀ lp, mLiqPfl = some lp → UserSecurity.AccInTx n dex s lp ∧ s.mem lp = ABI.nonDupMarker ∧ s.readU64 (lp + ABI.accDataLenOffset) = PflOff.size) ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ PflMutSpan (AccountView.dataPtr pfl) x → (∀ lp, mLiqPfl = some lp → ¬ PflMutSpan (AccountView.dataPtr lp) x) →
          s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ MktMutSpan (AccountView.dataPtr mkt) x →
          ¬ PflMutSpan (AccountView.dataPtr pfl) x → (∀ lp, mLiqPfl = some lp → ¬ PflMutSpan (AccountView.dataPtr lp) x) →
          ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → s'.mem x = s.mem x)) := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, pid⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseIxOnly_ok_pure h0; rw [hs0] at h0 k0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hn7, hs1⟩ := UserSecurity.require_ok_elim h1; rw [hs1] at k1
  obtain ⟨mkt, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := UserSecurity.nextCursor_ok_pure h2; rw [hs2] at h2 k2
  obtain ⟨pfl, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := UserSecurity.nextCursor_ok_pure h3; rw [hs3] at h3 k3
  obtain ⟨liqTok, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := UserSecurity.nextCursor_ok_pure h4; rw [hs4] at h4 k4
  obtain ⟨mint, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := UserSecurity.nextCursor_ok_pure h5; rw [hs5] at h5 k5
  obtain ⟨vp, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := UserSecurity.nextCursor_ok_pure h6; rw [hs6] at h6 k6
  obtain ⟨tokP, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := UserSecurity.nextCursor_ok_pure h7; rw [hs7] at h7 k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨ndD, hs8⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h8; rw [hs8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨ndM, hs9⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h9; rw [hs9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨ndP, hs10⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h10; rw [hs10] at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨ndLT, hs11⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h11; rw [hs11] at k11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨ndMint, hs12⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h12; rw [hs12] at k12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨ndV, hs13⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h13; rw [hs13] at k13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨ndT, hs14⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h14; rw [hs14] at k14
  obtain ⟨mode, s15, h15, k15⟩ := bind_ok_elim k14; have hs15 : s15 = s := by unfold Program.loadOptU8 at h15; rcases ite_ok_elim h15 with ⟨_, h⟩ | ⟨_, h⟩; exact (UserSecurity.loadU8_ok_pure h).2; cases h; rfl
  rw [hs15] at k15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; rw [(UserSecurity.require_ok_elim h16).2] at k16
  obtain ⟨reqQty, s17, h17, k17⟩ := bind_ok_elim k16; have hs17 : s17 = s := by unfold Program.loadOptU64 at h17; rcases ite_ok_elim h17 with ⟨_, h⟩ | ⟨_, h⟩; exact (UserSecurity.loadU64_ok_pure h).2; cases h; rfl
  rw [hs17] at k17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; rw [UserSecurity.requireWritable_ok_pure h18] at k18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; rw [UserSecurity.requireWritable_ok_pure h19] at k19
  obtain ⟨_, s20, h20, k20⟩ := bind_ok_elim k19; rw [UserSecurity.requireWritable_ok_pure h20] at k20
  obtain ⟨_, s21, h21, k21⟩ := bind_ok_elim k20; have ⟨hs21, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h21; rw [hs21] at k21
  obtain ⟨_, s22, h22, k22⟩ := bind_ok_elim k21; have ⟨hs22, _, hMLen, hMMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h22; rw [hs22] at k22
  obtain ⟨_, s23, h23, k23⟩ := bind_ok_elim k22; have ⟨hs23, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h23; rw [hs23] at k23
  obtain ⟨_, s24, h24, k24⟩ := bind_ok_elim k23; rw [(requireKeyEq_ok h24).1] at k24
  obtain ⟨_, s25, h25, k25⟩ := bind_ok_elim k24; rw [(requireKeyEq_ok h25).1] at k25
  obtain ⟨_, s26, h26, k26⟩ := bind_ok_elim k25; have ⟨hs26, hDvm⟩ := checkDexVaultAndMint_ok h26; rw [hs26] at k26
  obtain ⟨_, s27, h27, k27⟩ := bind_ok_elim k26; rw [(requireKeyNe_ok h27).1] at k27
  obtain ⟨_, s28, h28, k28⟩ := bind_ok_elim k27; rw [(UserSecurity.loadU8_ok_pure h28).2] at k28
  obtain ⟨_, s29, h29, k29⟩ := bind_ok_elim k28; rw [(UserSecurity.require_ok_elim h29).2] at k29
  have hn7' : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn7)
  have hRD : UserSecurity.AccInTx n dex s dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex s mkt := ⟨1, by omega, .next .zero h2⟩
  have hRP : UserSecurity.AccInTx n dex s pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩
  have hRLT : UserSecurity.AccInTx n dex s liqTok := ⟨3, by omega, .next (.next (.next .zero h2) h3) h4⟩
  have hRMint : UserSecurity.AccInTx n dex s mint := ⟨4, by omega, .next (.next (.next (.next .zero h2) h3) h4) h5⟩
  have hRV : UserSecurity.AccInTx n dex s vp := ⟨5, by omega, .next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6⟩
  have hRT : UserSecurity.AccInTx n dex s tokP := ⟨6, by omega, .next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7⟩
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ix pid h0).1 mkt hRM ndM
  have ⟨hPLo, hPHi⟩ := (hWf n dex ix pid h0).1 pfl hRP ndP; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix pid h0).1 liqTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix pid h0).1 mint hRMint ndMint; have ⟨hVLo, hVHi⟩ := (hWf n dex ix pid h0).1 vp hRV ndV
  have ⟨hTLo, hTHi⟩ := (hWf n dex ix pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := dex) (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := mkt) (by omega)]; rw [hMLen] at hMHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainLift.dataPtr_toNat (a := pfl) (by omega)]; rw [hPLen] at hPHi; omega
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let R12 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ MktMutSpan mData x ∨ PflMutSpan fData x
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAl8 : ((8 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 8 := by decide
  have hAl40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
  -- Phase 1: up to `if liqFee > 0`
  obtain ⟨curSlot, p1, hp1, kp1⟩ := bind_ok_elim k29
  have ⟨c1, le1, dr1, m1⟩ := ms_of_cfs (R := R12) cfs_getClockSlot s curSlot p1 (by omega) hSpHi hp1
  obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kp1
  have ⟨c2, le2, dr2, m2⟩ := ms_of_cfs (R := R12) (cfs_checkOracleFresh mData curSlot) p1 _ p2 (Nat.zero_le _) (by omega) hp2
  obtain ⟨mid, p3, hp3, kp3⟩ := bind_ok_elim kp2; rw [(UserSecurity.loadU64_ok_pure hp3).2] at kp3
  obtain ⟨slotIdx, p4, hp4, kp4⟩ := bind_ok_elim kp3
  have ⟨c4, le4, dr4, m4⟩ := ms_of_cfs (R := R12) (cfs_findLegLoop fData mid 8 0 (by decide)) p2 slotIdx p4 (Nat.zero_le _) (by omega) hp4
  obtain ⟨_, p5, hp5, kp5⟩ := bind_ok_elim kp4; have ⟨hLtB, hsp5⟩ := UserSecurity.require_ok_elim hp5; rw [hsp5] at kp5
  have hLt8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
  obtain ⟨_, p6, hp6, kp6⟩ := bind_ok_elim kp5; rw [(requireKeyEq_ok hp6).1] at kp6
  obtain ⟨side, p7, hp7, kp7⟩ := bind_ok_elim kp6; rw [(UserSecurity.loadU8_ok_pure hp7).2] at kp7
  obtain ⟨rawB, p8, hp8, kp8⟩ := bind_ok_elim kp7; rw [(UserSecurity.loadU64_ok_pure hp8).2] at kp8
  obtain ⟨_, p9, hp9, kp9⟩ := bind_ok_elim kp8; rw [(UserSecurity.require_ok_elim hp9).2] at kp9
  obtain ⟨shortfall, p10, hp10, kp10⟩ := bind_ok_elim kp9
  have ⟨c10, le10, dr10, m10⟩ := ms_settleAndRefreshLeg (R := R12) false true hDNW hMNW (Nat.le_of_lt hPNW) hLt8 (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h)) p4 shortfall p10 (by omega) (by omega) hp10
  obtain ⟨freeCap, p11, hp11, kp11⟩ := bind_ok_elim kp10; rw [(UserSecurity.loadU64_ok_pure hp11).2] at kp11
  obtain ⟨legLock, p12, hp12, kp12⟩ := bind_ok_elim kp11; rw [(UserSecurity.loadU64_ok_pure hp12).2] at kp12
  obtain ⟨legMm, p13, hp13, kp13⟩ := bind_ok_elim kp12; rw [(UserSecurity.loadU64_ok_pure hp13).2] at kp13
  obtain ⟨posPnl, p14, hp14, kp14⟩ := bind_ok_elim kp13; rw [(UserSecurity.loadU64_ok_pure hp14).2] at kp14
  obtain ⟨mktArr, p15, hp15, kp15⟩ := bind_ok_elim kp14
  have ⟨c15, le15, dr15, hMa8, m15⟩ : p15.cpiHandler = p10.cpiHandler ∧ p15.stackSp.toNat ≤ p10.stackSp.toNat ∧ p10.stackSp.toNat ≤ p15.stackSp.toNat + 8 ∧ mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p15.mem x = p10.mem x) := by
    unfold stackAlloc rawStackAlloc at hp15; cases hp15
    have hSub := u64_sub_toNat_noWrap (a := p10.stackSp) (b := (8 + 7) &&& 0xFFFFFFFFFFFFFFF8) (by rw [hAl8]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAl8]; omega, by dsimp only; rw [hSub, hAl8]; omega, by rw [hSub, hAl8]; omega, fun _ _ => rfl⟩
  obtain ⟨_, p16, hp16, kp16⟩ := bind_ok_elim kp15
  have ⟨c16, le16, dr16, m16⟩ := ms_of_cfs (R := R12) (cfs_storeU64_stack (by have : (0 : UInt64).toNat = 0 := rfl; omega)) p15 _ p16 (Nat.zero_le _) (by omega) hp16
  have ⟨trailStart, trailCnt, kp17⟩ : ∃ (trailStart trailCnt : UInt64), (do
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1; storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      let availCap ← checkedAdd64 freeCap legLock; let eq ← checkedAdd64 availCap posPnl
      SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
      let markP ← loadU64 mData MktOff.markPrice
      let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
      let remRaw := rawB - rawClose
      let closeEff ← mulDiv64 rawClose adlSide ADL_ONE; let notional ← mulDiv64Ceil closeEff markP POS_SCALE
      let maxFee ← mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
      let deficit := if legMm > eq then legMm - eq else 0; let feeFloor := maxFee >>> 2
      let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
      let liqFee := if targetFee < availCap then targetFee else availCap
      if remRaw > 0 then
        let minMm ← loadU64 mData MktOff.minMm; let mmBps ← loadU64 mData MktOff.mmBps
        let remEff ← mulDiv64 remRaw adlSide ADL_ONE; let remMm ← computeMarginWithFloor remEff markP mmBps minMm
        let postAvail := availCap - liqFee; let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
      if liqFee > 0 then
        let feeFree := if liqFee < freeCap then liqFee else freeCap; let feeLock := liqFee - feeFree
        if feeFree > 0 then storeU64 fData PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then storeU64 (legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock); subU64At fData PflOff.totalLockedMm feeLock
        subU64At dData DexOff.totalCapital liqFee; subU64At dData DexOff.vaultBalance liqFee
        let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
        tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      if mode == 1 then
        SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
        Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
        Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
        checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
        let lData := AccountView.dataPtr liqPfl
        Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
        Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
        let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
        SolanaM.require (oiSide > 0) PErr.adlHaircutActive
        let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := legPtrAt lData liqSlot
        let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
        let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
        if liqSide == SIDE_FLAT then
          storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
          addU64At mData MktOff.activeLegs 1
        addU64At liqLp LegOff.rawBasis rawClose; syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
      else
        let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
        let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
        let mut eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        if eff < minOi then
          let remOi := minOi - eff
          if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
        let oiL' := oiL - eff; let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
        if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
      syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) p16 = .ok () s' := by
    rcases ite_ok_elim kp16 with ⟨_, hm1⟩ | ⟨_, hm0⟩
    · obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim hm1; rw [(UserSecurity.require_ok_elim ha1).2] at ka1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [UserSecurity.nextCursor_ok_pure ha2] at ka2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [UserSecurity.nextCursor_ok_pure ha3] at ka3
      rcases ite_bind_ok_elim ka3 with ⟨_, ts, a4, ha4, ka4⟩ | ⟨_, ts, a4, ha4, ka4⟩
      · rw [UserSecurity.nextCursor_ok_pure ha4] at ka4; obtain ⟨⟨_, _⟩, a5, ha5, ka5⟩ := bind_ok_elim ka4; cases ha5; exact ⟨ts, _, ka5⟩
      · cases ha4; obtain ⟨⟨_, _⟩, a5, ha5, ka5⟩ := bind_ok_elim ka4; cases ha5; exact ⟨0, _, ka5⟩
    · rcases ite_bind_ok_elim hm0 with ⟨_, ts, a4, ha4, ka4⟩ | ⟨_, ts, a4, ha4, ka4⟩
      · rw [UserSecurity.nextCursor_ok_pure ha4] at ka4; obtain ⟨⟨_, _⟩, a5, ha5, ka5⟩ := bind_ok_elim ka4; cases ha5; exact ⟨ts, _, ka5⟩
      · cases ha4; obtain ⟨⟨_, _⟩, a5, ha5, ka5⟩ := bind_ok_elim ka4; cases ha5; exact ⟨0, _, ka5⟩
  obtain ⟨freshCtx, p18, hp18, kp18⟩ := bind_ok_elim kp17
  have ⟨c18, le18, dr18, hFc40, m18⟩ : p18.cpiHandler = p16.cpiHandler ∧ p18.stackSp.toNat ≤ p16.stackSp.toNat ∧ p16.stackSp.toNat ≤ p18.stackSp.toNat + 40 ∧ freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p18.mem x = p16.mem x) := by
    unfold stackAlloc rawStackAlloc at hp18; cases hp18
    have hSub := u64_sub_toNat_noWrap (a := p16.stackSp) (b := (40 + 7) &&& 0xFFFFFFFFFFFFFFF8) (by rw [hAl40]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAl40]; omega, by dsimp only; rw [hSub, hAl40]; omega, by rw [hSub, hAl40]; omega, fun _ _ => rfl⟩
  have hStFc : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → MemSpec R12 0 (storeU64 freshCtx off v) := fun _ _ ho => ms_of_cfs (cfs_storeU64_stack (by omega))
  obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim kp18; have ⟨cq1, leq1, drq1, mq1⟩ := hStFc 0 _ (by decide) p18 _ q1 (Nat.zero_le _) (by omega) hq1
  obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨cq2, leq2, drq2, mq2⟩ := hStFc 8 _ (by decide) q1 _ q2 (Nat.zero_le _) (by omega) hq2
  obtain ⟨_, q3, hq3, kq3⟩ := bind_ok_elim kq2; have ⟨cq3, leq3, drq3, mq3⟩ := hStFc 16 _ (by decide) q2 _ q3 (Nat.zero_le _) (by omega) hq3
  obtain ⟨_, q4, hq4, kq4⟩ := bind_ok_elim kq3; have ⟨cq4, leq4, drq4, mq4⟩ := hStFc 24 _ (by decide) q3 _ q4 (Nat.zero_le _) (by omega) hq4
  obtain ⟨_, q5, hq5, kq5⟩ := bind_ok_elim kq4; have ⟨cq5, leq5, drq5, mq5⟩ := hStFc 32 _ (by decide) q4 _ q5 (Nat.zero_le _) (by omega) hq5
  obtain ⟨_, q6, hq6, kq6⟩ := bind_ok_elim kq5
  have ⟨cq6, leq6, drq6, mq6⟩ := ms_of_cfs (R := R12) (cfs_checkAllLegsFreshLoop fData freshCtx curSlot false 8 0 (by decide)) q5 _ q6 (by omega) (by omega) hq6
  obtain ⟨availCap, q7, hq7, kq7⟩ := bind_ok_elim kq6; rw [(UserSecurity.checkedAdd64_ok_pure hq7).2.2.2] at kq7
  obtain ⟨eq, q8, hq8, kq8⟩ := bind_ok_elim kq7; rw [(UserSecurity.checkedAdd64_ok_pure hq8).2.2.2] at kq8
  obtain ⟨_, q9, hq9, kq9⟩ := bind_ok_elim kq8; rw [(UserSecurity.require_ok_elim hq9).2] at kq9
  obtain ⟨markP, q10, hq10, kq10⟩ := bind_ok_elim kq9; rw [(UserSecurity.loadU64_ok_pure hq10).2] at kq10
  obtain ⟨adlSide, q11, hq11, kq11⟩ := bind_ok_elim kq10; rw [(UserSecurity.loadU64_ok_pure hq11).2] at kq11
  obtain ⟨closeEff, q12, hq12, kq12⟩ := bind_ok_elim kq11
  have ⟨cq12, leq12, drq12, mq12⟩ := ms_of_cfs (R := R12) (cfs_mulDiv64 _ adlSide ADL_ONE) q6 closeEff q12 (by omega) (by omega) hq12
  obtain ⟨notional, q13, hq13, kq13⟩ := bind_ok_elim kq12
  have ⟨cq13, leq13, drq13, mq13⟩ := ms_of_cfs (R := R12) (cfs_mulDiv64Ceil closeEff markP POS_SCALE) q12 notional q13 (by omega) (by omega) hq13
  obtain ⟨liqBps, q14, hq14, kq14⟩ := bind_ok_elim kq13; rw [(UserSecurity.loadU64_ok_pure hq14).2] at kq14
  obtain ⟨maxFee, q15, hq15, kq15⟩ := bind_ok_elim kq14
  have ⟨cq15, leq15, drq15, mq15⟩ := ms_of_cfs (R := R12) (cfs_mulDiv64 notional liqBps BPS_DEN) q13 maxFee q15 (by omega) (by omega) hq15
  let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw := rawB - rawClose
  let deficit := if legMm > eq then legMm - eq else 0
  let feeFloor := maxFee >>> 2
  let targetFee := if shortfall > 0 then maxFee else let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee
  let liqFee := if targetFee < availCap then targetFee else availCap
  have ⟨q16, cq16, leq16, drq16, mq16, kq16⟩ : ∃ q16 : SvmState,
      q16.cpiHandler = q15.cpiHandler ∧ q16.stackSp.toNat ≤ q15.stackSp.toNat ∧ q15.stackSp.toNat ≤ q16.stackSp.toNat + 32 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → q16.mem x = q15.mem x) ∧
      (do
        if liqFee > 0 then
          let feeFree := if liqFee < freeCap then liqFee else freeCap; let feeLock := liqFee - feeFree
          if feeFree > 0 then storeU64 fData PflOff.capital (freeCap - feeFree)
          if feeLock > 0 then storeU64 (legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock); subU64At fData PflOff.totalLockedMm feeLock
          subU64At dData DexOff.totalCapital liqFee; subU64At dData DexOff.vaultBalance liqFee
          let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
          tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        if mode == 1 then
          SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
          Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
          Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
          checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
          let lData := AccountView.dataPtr liqPfl
          Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
          Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
          let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
          SolanaM.require (oiSide > 0) PErr.adlHaircutActive
          let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := legPtrAt lData liqSlot
          let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
          if liqSide == SIDE_FLAT then
            storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            addU64At mData MktOff.activeLegs 1
          addU64At liqLp LegOff.rawBasis rawClose; syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
        else
          let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
          let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
          let oiL' := oiL - eff; let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
        syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) q16 = .ok () s' := by
    rcases ite_ok_elim kq15 with ⟨_, hRem⟩ | ⟨_, hNoRem⟩
    · obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim hRem; rw [(UserSecurity.loadU64_ok_pure hr1).2] at kr1
      obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; rw [(UserSecurity.loadU64_ok_pure hr2).2] at kr2
      obtain ⟨remEff, r3, hr3, kr3⟩ := bind_ok_elim kr2
      have ⟨cr3, ler3, drr3, mr3⟩ := ms_of_cfs (R := R12) (cfs_mulDiv64 _ adlSide ADL_ONE) q15 remEff r3 (by omega) (by omega) hr3
      obtain ⟨remMm, r4, hr4, kr4⟩ := bind_ok_elim kr3
      have ⟨cr4, ler4, drr4, mr4⟩ := ms_of_cfs (R := R12) (cfs_computeMarginWithFloor remEff markP _ _) r3 remMm r4 (by omega) (by omega) hr4
      obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4; rw [(UserSecurity.checkedAdd64_ok_pure hr5).2.2.2] at kr5
      obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; rw [(UserSecurity.require_ok_elim hr6).2] at kr6
      exact ⟨r4, cr4.trans cr3, by omega, by omega, fun x hx hN => (mr4 x hx hN).trans (mr3 x hx hN), kr6⟩
    · exact ⟨q15, rfl, Nat.le_refl _, by omega, fun _ _ _ => rfl, hNoRem⟩
  have hMemQ16 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → q16.mem x = s.mem x := fun x hx hN =>
    (mq16 x hx hN).trans ((mq15 x hx hN).trans ((mq13 x hx hN).trans ((mq12 x hx hN).trans ((mq6 x hx hN).trans
      ((mq5 x hx hN).trans ((mq4 x hx hN).trans ((mq3 x hx hN).trans ((mq2 x hx hN).trans ((mq1 x hx hN).trans
        ((m18 x hx).trans ((m16 x hx hN).trans ((m15 x hx).trans ((m10 x hx hN).trans ((m4 x hx hN).trans ((m2 x hx hN).trans (m1 x hx hN))))))))))))))))
  have hCpiQ16 : q16.cpiHandler = defaultCpiHandler :=
    cq16.trans (cq15.trans (cq13.trans (cq12.trans (cq6.trans (cq5.trans (cq4.trans (cq3.trans (cq2.trans (cq1.trans (c18.trans (c16.trans (c15.trans (c10.trans (c4.trans (c2.trans (c1.trans hCpi))))))))))))))))
  have hSpQ16Lo : 2500 ≤ q16.stackSp.toNat := by omega
  have hSpQ16Hi : q16.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  -- Phase 2: `if liqFee > 0` (optional SPL transfer)
  have hNotR12Hdr : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R12 x := fun a ha nda _ hx h =>
    h.elim (hdr88_not_in_wf_data hWf h0 ha hRD nda ndD hDLen hx) fun h' =>
      h'.elim (fun hM => hdr88_not_in_wf_data hWf h0 ha hRM nda ndM hMLen hx hM.1) (fun hP => hdr88_not_in_wf_data hWf h0 ha hRP nda ndP hPLen hx hP.1)
  have ⟨sMid, hSpMLo, hSpMHi, hMidHdr, hMidCase, kPost⟩ : ∃ sMid : SvmState,
      1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → ¬ inSpanNat (AccountView.dataPtr vp + 64) 65 x →
        ¬ inSpanNat (AccountView.dataPtr liqTok + 64) 8 x → ¬ inSpanNat (vp + 72) 8 x → ¬ inSpanNat (liqTok + 72) 8 x → sMid.mem x = s.mem x) ∧
      ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → sMid.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = s.mem x)) ∧
      (do
        if mode == 1 then
          SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
          Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
          Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
          checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
          let lData := AccountView.dataPtr liqPfl
          Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
          Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
          let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
          SolanaM.require (oiSide > 0) PErr.adlHaircutActive
          let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := legPtrAt lData liqSlot
          let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
          if liqSide == SIDE_FLAT then
            storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            addU64At mData MktOff.activeLegs 1
          addU64At liqLp LegOff.rawBasis rawClose; syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
        else
          let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
          let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
          let oiL' := oiL - eff; let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
        syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) sMid = .ok () s' := by
    rcases ite_ok_elim kq16 with ⟨_, hfPos⟩ | ⟨_, hfZero⟩
    · have ⟨u1, cu1, leu1, dru1, mu1, ku1⟩ : ∃ u1 : SvmState,
          u1.cpiHandler = q16.cpiHandler ∧ u1.stackSp.toNat ≤ q16.stackSp.toNat ∧ q16.stackSp.toNat ≤ u1.stackSp.toNat + 0 ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → u1.mem x = q16.mem x) ∧
          (do
            let feeFree := if liqFee < freeCap then liqFee else freeCap; let feeLock := liqFee - feeFree
            if feeLock > 0 then storeU64 (legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock); subU64At fData PflOff.totalLockedMm feeLock
            subU64At dData DexOff.totalCapital liqFee; subU64At dData DexOff.vaultBalance liqFee
            let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
            tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
            if mode == 1 then
              SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
              let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
              Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
              Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
              checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
              let lData := AccountView.dataPtr liqPfl
              Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
              Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
              let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
              SolanaM.require (oiSide > 0) PErr.adlHaircutActive
              let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := legPtrAt lData liqSlot
              let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
              let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
              if liqSide == SIDE_FLAT then
                storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
                addU64At mData MktOff.activeLegs 1
              addU64At liqLp LegOff.rawBasis rawClose; syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
            else
              let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
              let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
              let minOi := if oiL < oiS then oiL else oiS
              let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
              let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
              let mut eff := if effProp < minOi then effProp else minOi
              let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
              let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
              if eff < minOi then
                let remOi := minOi - eff
                if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
              let oiL' := oiL - eff; let oiS' := oiS - eff
              SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
              storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
              storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
              storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
              if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
            storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
            if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) u1 = .ok () s' := by
        rcases ite_ok_elim hfPos with ⟨_, hff⟩ | ⟨_, hnf⟩
        · obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim hff
          have ⟨c, l, d, m⟩ := ms_storeU64_pfl (R := R12) PflOff.capital (Nat.le_of_lt hPNW) (by decide) (fun _ h => Or.inr (Or.inr h)) q16 _ u1 (Nat.zero_le _) hSpQ16Hi hu1
          exact ⟨u1, c, l, d, m, ku1⟩
        · exact ⟨q16, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, hnf⟩
      have ⟨u2, cu2, leu2, dru2, mu2, ku2⟩ : ∃ u2 : SvmState,
          u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp.toNat ≤ u1.stackSp.toNat ∧ u1.stackSp.toNat ≤ u2.stackSp.toNat + 0 ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → u2.mem x = u1.mem x) ∧
          (do
            subU64At dData DexOff.totalCapital liqFee; subU64At dData DexOff.vaultBalance liqFee
            let dec ← loadU8 dData DexOff.decimals; let bump ← loadU8 dData DexOff.vaultBump
            tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
            if mode == 1 then
              SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
              let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
              Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
              Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
              checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
              let lData := AccountView.dataPtr liqPfl
              Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
              Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
              let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
              SolanaM.require (oiSide > 0) PErr.adlHaircutActive
              let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := legPtrAt lData liqSlot
              let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
              let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false false
              if liqSide == SIDE_FLAT then
                storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
                addU64At mData MktOff.activeLegs 1
              addU64At liqLp LegOff.rawBasis rawClose; syncLegMargins mData lData liqSlot curSlot; requirePortfolioIm lData freshCtx curSlot
            else
              let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
              let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
              let minOi := if oiL < oiS then oiL else oiS
              let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
              let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
              let mut eff := if effProp < minOi then effProp else minOi
              let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
              let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
              if eff < minOi then
                let remOi := minOi - eff
                if (rL' > 0 && (← deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← deriveAdlU64 remOi rS') == 0) then eff := minOi
              let oiL' := oiL - eff; let oiS' := oiS - eff
              SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
              storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
              storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
              storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
              if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
            storeU64 (legPtrAt fData slotIdx) LegOff.rawBasis remRaw
            if remRaw == 0 then storeU8 (legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fData slotIdx curSlot; freeLegIfEmpty fData slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) u2 = .ok () s' := by
        rcases ite_ok_elim ku1 with ⟨_, hfl⟩ | ⟨_, hnl⟩
        · obtain ⟨_, w1, hw1, kw1⟩ := bind_ok_elim hfl
          have ⟨cw1, lew1, drw1, mw1⟩ := ms_leg_storeU64 (R := R12) LegOff.lockedMm (Nat.le_of_lt hPNW) hLt8 (by decide) (fun _ h => Or.inr (Or.inr h)) u1 _ w1 (Nat.zero_le _) (by omega) hw1
          obtain ⟨_, u2, hu2, ku2⟩ := bind_ok_elim kw1
          have ⟨cu2, leu2, dru2, mu2⟩ := ms_subU64At_pfl (R := R12) PflOff.totalLockedMm (Nat.le_of_lt hPNW) (by decide) (fun _ h => Or.inr (Or.inr h)) w1 _ u2 (Nat.zero_le _) (by omega) hu2
          exact ⟨u2, cu2.trans cw1, by omega, by omega, fun x hx hN => (mu2 x hx hN).trans (mw1 x hx hN), ku2⟩
        · exact ⟨u1, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, hnl⟩
      obtain ⟨_, u3, hu3, ku3⟩ := bind_ok_elim ku2
      have ⟨cu3, leu3, dru3, mu3⟩ := ms_of_cfs (R := R12) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) u2 _ u3 (Nat.zero_le _) (by omega) hu3
      obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3
      have ⟨cu4, leu4, dru4, mu4⟩ := ms_of_cfs (R := R12) (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) u3 _ u4 (Nat.zero_le _) (by omega) hu4
      obtain ⟨dec, u5, hu5, ku5⟩ := bind_ok_elim ku4; rw [(UserSecurity.loadU8_ok_pure hu5).2] at ku5
      obtain ⟨bump, u6, hu6, ku6⟩ := bind_ok_elim ku5; rw [(UserSecurity.loadU8_ok_pure hu6).2] at ku6
      obtain ⟨_, sMid, hX, kPost⟩ := bind_ok_elim ku6
      have hMemU4 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → u4.mem x = s.mem x := fun x hx hN =>
        (mu4 x hx hN).trans ((mu3 x hx hN).trans ((mu2 x hx hN).trans ((mu1 x hx hN).trans (hMemQ16 x hx hN))))
      have hTokU4 : LeanSVM.Verify.readPubkey u4 (AccountView.keyPtr tokP) = splTokenProgId := by
        have hK := keyPtr_toNat (a := tokP) (by omega)
        exact (ChainLift.readPubkey_eq_of_mem_agree (by rw [hK]; omega) (by rw [hK]; omega) fun x hxLo hx =>
          hMemU4 x hxLo (hNotR12Hdr tokP hRT ndT x (by unfold inSpanNat at hx ⊢; rw [hK] at hx; omega))).trans hDvm.2.2
      have hOwnU4 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
          LeanSVM.Verify.readPubkey u4 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
        have ⟨hLo, hHi⟩ := (hWf n dex ix pid h0).1 a ha nda; have hO := ownerPtr_toNat (a := a) (by omega)
        exact ChainLift.readPubkey_eq_of_mem_agree (by rw [hO]; omega) (by rw [hO]; omega) fun x hxLo hx =>
          hMemU4 x hxLo (hNotR12Hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO] at hx; omega))
      have hDK := keyPtr_toNat (a := dex) (by omega)
      have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump u4 sMid
        (cu4.trans (cu3.trans (cu2.trans (cu1.trans hCpiQ16)))) (by omega) (by omega)
        hTLo (by omega) hVLo (by omega) hMintLo (by omega) hLTLo (by omega) hVLo (by omega) (by rw [hDK]; omega) (by rw [hDK]; omega) hTokU4 hX
      have hHdr := defaultCpi_tokenTransferCheckedSigned_hdr_preserved tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump u4 sMid
        (cu4.trans (cu3.trans (cu2.trans (cu1.trans hCpiQ16)))) (by omega) (by omega)
        hTLo (by omega) hVLo (by omega) hMintLo (by omega) hLTLo (by omega) hVLo (by omega) hTokU4 hX
      have hSub448 : (u4.stackSp - 448).toNat = u4.stackSp.toNat - 448 := u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
      exact ⟨sMid, by rw [hGen.2.2.1, hSub448]; omega, by rw [hGen.2.2.1, hSub448]; omega,
        fun x hxLo hNR h1 h2 h3 h4 => (hHdr x hxLo (fun h => h1 (by unfold inSpan at h; unfold inSpanNat; have : (65 : UInt64).toNat = 65 := rfl; omega))
          (fun h => h2 (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun h => h3 (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun h => h4 (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans (hMemU4 x hxLo hNR),
        Or.inr ⟨(hOwnU4 vp hRV ndV).symm.trans hGen.2.2.2.1, (hOwnU4 liqTok hRLT ndLT).symm.trans hGen.2.2.2.2.1,
          fun x hxLo hNR hNV hNLT => (hGen.2.2.2.2.2.2.1 x hxLo hNV hNLT).trans (hMemU4 x hxLo hNR)⟩, kPost⟩
    · exact ⟨q16, by omega, hSpQ16Hi, fun x hxLo hNR _ _ _ _ => hMemQ16 x hxLo hNR, Or.inl hMemQ16, hfZero⟩
  have hMidSlot88 : ∀ a, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x, inSpanNat a 88 x → ¬ inSpanNat (a + 72) 8 x → sMid.mem x = s.mem x := fun a ha nda x hx hNotLam => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix pid h0).1 a ha nda
    have hVData := ChainLift.dataPtr_toNat (a := vp) (by omega)
    have hLTData := ChainLift.dataPtr_toNat (a := liqTok) (by omega)
    have hV64 := u64_add_toNat_noWrap (a := AccountView.dataPtr vp) (b := 64) (by rw [hVData]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    have hLT64 := u64_add_toNat_noWrap (a := AccountView.dataPtr liqTok) (b := 64) (by rw [hLTData]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    have hV72 := u64_add_toNat_noWrap (a := vp) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hLT72 := u64_add_toNat_noWrap (a := liqTok) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hA72 := u64_add_toNat_noWrap (a := a) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
    have : (64 : UInt64).toNat = 64 := rfl; have : (72 : UInt64).toNat = 72 := rfl
    refine hMidHdr x (by unfold inSpanNat at hx; omega) (hNotR12Hdr a ha nda x hx) ?_ ?_ ?_ ?_
    · intro hIn; unfold inSpanNat at hx hIn; rw [hV64, hVData] at hIn
      by_cases hEq : a = vp; · subst hEq; omega
      · have hDj := ((hWf n dex ix pid h0).2 a vp ha hRV nda ndV hEq).2; rcases hDj with d | d <;> omega
    · intro hIn; unfold inSpanNat at hx hIn; rw [hLT64, hLTData] at hIn
      by_cases hEq : a = liqTok; · subst hEq; omega
      · have hDj := ((hWf n dex ix pid h0).2 a liqTok ha hRLT nda ndLT hEq).2; rcases hDj with d | d <;> omega
    · intro hIn; unfold inSpanNat at hx hIn hNotLam; rw [hV72] at hIn; rw [hA72] at hNotLam
      by_cases hEq : a = vp; · subst hEq; exact hNotLam (by omega)
      · have hDj := ((hWf n dex ix pid h0).2 a vp ha hRV nda ndV hEq).2; rcases hDj with d | d <;> omega
    · intro hIn; unfold inSpanNat at hx hIn hNotLam; rw [hLT72] at hIn; rw [hA72] at hNotLam
      by_cases hEq : a = liqTok; · subst hEq; exact hNotLam (by omega)
      · have hDj := ((hWf n dex ix pid h0).2 a liqTok ha hRLT nda ndLT hEq).2; rcases hDj with d | d <;> omega
  have hMidNC : ∀ a b, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      AccountView.nextCursor a sMid = .ok b sMid → AccountView.nextCursor a s = .ok b s := fun a b ha nda hNC => by
    have ⟨_, hAHi⟩ := (hWf n dex ix pid h0).1 a ha nda
    have hDup : sMid.mem a = s.mem a := hMidSlot88 a ha nda a (by unfold inSpanNat; omega) (by unfold inSpanNat; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    have h80 := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hA72 := u64_add_toNat_noWrap (a := a) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hLen : sMid.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
        hMidSlot88 a ha nda x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; rw [hA72]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hCondM : (sMid.readU8 a == ABI.nonDupMarker) = true := by simp [SvmState.readU8, hDup, nda]
    have hCondS : (s.readU8 a == ABI.nonDupMarker) = true := by simp [SvmState.readU8, nda]
    unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hNC ⊢
    simp only [Bind.bind, SolanaM.bind, Pure.pure, hCondM, hCondS, ↓reduceIte, hLen] at hNC ⊢
    cases hNC; rfl
  -- Phase 3: `if mode == 1` vs `else` + victim tail
  rcases ite_ok_elim kPost with ⟨_, hM1⟩ | ⟨_, hM0⟩
  · -- `mode == 1`: takeover into `liqPfl` + victim tail
    obtain ⟨_, v1, hv1, kv1⟩ := bind_ok_elim hM1; rw [(UserSecurity.require_ok_elim hv1).2] at kv1
    obtain ⟨_, v2, hv2, kv2⟩ := bind_ok_elim kv1; have ⟨hn9, hsv2⟩ := UserSecurity.require_ok_elim hv2; rw [hsv2] at kv2
    have hn9' : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9)
    obtain ⟨liqPfl, v3, hv3, kv3⟩ := bind_ok_elim kv2; have hsv3 := UserSecurity.nextCursor_ok_pure hv3; rw [hsv3] at hv3 kv3
    have hNC7 : AccountView.nextCursor tokP s = .ok liqPfl s := hMidNC tokP liqPfl hRT ndT hv3
    have hRLP : UserSecurity.AccInTx n dex s liqPfl := ⟨7, by omega, .next (.next (.next (.next (.next (.next (.next .zero h2) h3) h4) h5) h6) h7) hNC7⟩
    obtain ⟨liqOwn, v4, hv4, kv4⟩ := bind_ok_elim kv3; rw [UserSecurity.nextCursor_ok_pure hv4] at kv4
    obtain ⟨_, v5, hv5, kv5⟩ := bind_ok_elim kv4; have ⟨ndLPm, hsv5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok hv5; rw [hsv5] at kv5
    obtain ⟨_, v6, hv6, kv6⟩ := bind_ok_elim kv5; rw [(ChainOpSplSwaps.perc_requireNonDup_ok hv6).2] at kv6
    obtain ⟨_, v7, hv7, kv7⟩ := bind_ok_elim kv6; rw [(UserSecurity.requireSigner_ok_pure hv7).1] at kv7
    obtain ⟨_, v8, hv8, kv8⟩ := bind_ok_elim kv7; rw [UserSecurity.requireWritable_ok_pure hv8] at kv8
    obtain ⟨_, v9, hv9, kv9⟩ := bind_ok_elim kv8; rw [(requireKeyNe_ok hv9).1] at kv9
    obtain ⟨_, v10, hv10, kv10⟩ := bind_ok_elim kv9; have ⟨hsv10, _, hLPLenM, _⟩ := UserSecurity.checkOwnedMagic_ok_pure hv10; rw [hsv10] at kv10
    have hLpByte0 : sMid.mem liqPfl = s.mem liqPfl := by
      have hLPDisj : ∀ b, UserSecurity.AccInTx n dex s b → s.mem b = ABI.nonDupMarker →
          ACC_MEM_LO.toNat ≤ liqPfl.toNat ∧
          (b = liqPfl ∨ liqPfl.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ liqPfl.toNat) := fun b hb ndb => by
        by_cases hEq : liqPfl = b
        · exact ⟨by rw [hEq]; exact ((hWf n dex ix pid h0).1 b hb ndb).1, Or.inl hEq.symm⟩
        · have ⟨hLo, hD⟩ := hSlotDisj n dex ix pid h0 liqPfl b hRLP hb ndb hEq
          exact ⟨hLo, Or.inr hD⟩
      have hNotR12B0 : ¬ R12 liqPfl := fun hIn => by
        rcases hIn with hD | hM | hP
        · have ⟨_, hB⟩ := hLPDisj dex hRD ndD; have hBD := ChainLift.dataPtr_toNat (a := dex) (by omega)
          unfold inSpanNat at hD; rw [hBD] at hD; rw [hDLen] at hB; rcases hB with rfl | h | h <;> omega
        · have ⟨_, hB⟩ := hLPDisj mkt hRM ndM; have hBD := ChainLift.dataPtr_toNat (a := mkt) (by omega)
          have hM1 := hM.1; unfold inSpanNat at hM1; rw [hBD] at hM1; rw [hMLen] at hB; rcases hB with rfl | h | h <;> omega
        · have ⟨_, hB⟩ := hLPDisj pfl hRP ndP; have hBD := ChainLift.dataPtr_toNat (a := pfl) (by omega)
          have hP1 := hP.1; unfold inSpanNat at hP1; rw [hBD] at hP1; rw [hPLen] at hB; rcases hB with rfl | h | h <;> omega
      have hVData := ChainLift.dataPtr_toNat (a := vp) (by omega)
      have hLTData := ChainLift.dataPtr_toNat (a := liqTok) (by omega)
      have hV64 := u64_add_toNat_noWrap (a := AccountView.dataPtr vp) (b := 64) (by rw [hVData]; have : (64 : UInt64).toNat = 64 := rfl; omega)
      have hLT64 := u64_add_toNat_noWrap (a := AccountView.dataPtr liqTok) (b := 64) (by rw [hLTData]; have : (64 : UInt64).toNat = 64 := rfl; omega)
      have hV72 := u64_add_toNat_noWrap (a := vp) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
      have hLT72 := u64_add_toNat_noWrap (a := liqTok) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
      have : (64 : UInt64).toNat = 64 := rfl; have : (72 : UInt64).toNat = 72 := rfl
      have ⟨hLPLo0, hBV⟩ := hLPDisj vp hRV ndV; have ⟨_, hBLT⟩ := hLPDisj liqTok hRLT ndLT
      exact hMidHdr liqPfl hLPLo0 hNotR12B0
        (fun h => by unfold inSpanNat at h; rw [hV64, hVData] at h; rcases hBV with rfl | d | d <;> omega)
        (fun h => by unfold inSpanNat at h; rw [hLT64, hLTData] at h; rcases hBLT with rfl | d | d <;> omega)
        (fun h => by unfold inSpanNat at h; rw [hV72] at h; rcases hBV with rfl | d | d <;> omega)
        (fun h => by unfold inSpanNat at h; rw [hLT72] at h; rcases hBLT with rfl | d | d <;> omega)
    have ndLP : s.mem liqPfl = ABI.nonDupMarker := hLpByte0.symm.trans ndLPm
    have ⟨hLPLo, hLPHi⟩ := (hWf n dex ix pid h0).1 liqPfl hRLP ndLP
    have hLPLen : s.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
      have h80 := u64_add_toNat_noWrap (a := liqPfl) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have h72 := u64_add_toNat_noWrap (a := liqPfl) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
      have hEq := readU64_eq_of_memEqRange (s1 := sMid) (s2 := s) (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
        hMidSlot88 liqPfl hRLP ndLP x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; rw [h72]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (72 : UInt64).toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      exact hEq.symm.trans hLPLenM
    have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [ChainLift.dataPtr_toNat (a := liqPfl) (by omega)]; rw [hLPLen] at hLPHi; omega
    let lData := AccountView.dataPtr liqPfl
    let R12_1 : UInt64 → Prop := fun x => R12 x ∨ PflMutSpan lData x
    have ⟨_, _, _, mM1⟩ := op12_mode1_ms (R := R12_1) hDNW hMNW hPNW hLPNW hLt8
      (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h)))
      (fun _ h => Or.inl (Or.inr (Or.inr h))) (fun _ => Or.inr) sMid _ s' (by omega) hSpMHi kv10
    refine ⟨n, dex, mkt, pfl, liqTok, vp, ix, pid, some liqPfl, h0, hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV, hDLen, hMLen, hMMag, hPLen,
      fun lp hEq => by cases hEq; exact ⟨hRLP, ndLP, hLPLen⟩, ?_⟩
    rcases hMidCase with hNoFee | ⟨hVpO, hLTO, hFeeFr⟩
    · left; intro x hxLo hND hNM hNP hNLP
      have hNR1 : ¬ R12_1 x := fun h => h.elim (fun h1 => h1.elim hND fun h2 => h2.elim hNM hNP) (hNLP liqPfl rfl)
      exact (mM1 x hxLo hNR1).trans (hNoFee x hxLo fun h => hNR1 (Or.inl h))
    · right; refine ⟨hVpO, hLTO, fun x hxLo hND hNM hNP hNLP hNV hNLT => ?_⟩
      have hNR1 : ¬ R12_1 x := fun h => h.elim (fun h1 => h1.elim hND fun h2 => h2.elim hNM hNP) (hNLP liqPfl rfl)
      exact (mM1 x hxLo hNR1).trans (hFeeFr x hxLo (fun h => hNR1 (Or.inl h)) hNV hNLT)
  · -- `mode == 0`: pure ADL fallback + victim tail
    have ⟨_, _, _, mM0⟩ := op12_mode0_ms (R := R12) hMNW hPNW hLt8
      (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h)) sMid _ s' (by omega) hSpMHi hM0
    refine ⟨n, dex, mkt, pfl, liqTok, vp, ix, pid, none, h0, hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV, hDLen, hMLen, hMMag, hPLen,
      (fun _ h => by cases h), ?_⟩
    rcases hMidCase with hNoFee | ⟨hVpO, hLTO, hFeeFr⟩
    · left; intro x hxLo hND hNM hNP _
      exact (mM0 x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNP).trans (hNoFee x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNP)
    · right; refine ⟨hVpO, hLTO, fun x hxLo hND hNM hNP _ hNV hNLT => ?_⟩
      exact (mM0 x hxLo fun h => h.elim hND fun h' => h'.elim hNM hNP).trans (hFeeFr x hxLo (fun h => h.elim hND fun h' => h'.elim hNM hNP) hNV hNLT)

private theorem op12_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSD := serializeTx_slotDisj c metas signers ix progId hB
  obtain ⟨_, dex, mkt, pfl, lt, vp, _, _, mLp, hP0, hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV, hDLen, hMLen, hMMag, hPLen, hLpInfo, hCase⟩ :=
    op12_mem_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hSD hCall
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjp hndP hPLen
  have hNotLp : ∀ j hj hnd x, ProtectedByte c metas signers progId j hj hnd x →
      ∀ lp, mLp = some lp → ¬ PflMutSpan (AccountView.dataPtr lp) x := fun j hj hnd x hP lp hEq => by
    have ⟨hRLP, ndLP, hLPLen⟩ := hLpInfo lp hEq
    obtain ⟨jlp, hjlp, rfl, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLP
    have hndLP := hndLPFn ndLP
    have hLPSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjlp hndLP hLPLen
    exact prot_not_pflMut hB hndLP hLPSz hP
  rcases hCase with hNoFee | ⟨hVpO, hLTO, hFr⟩
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hNoFee x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (prot_not_pflMut hB hndP hPSz hP) (hNotLp j hj hnd x hP)
  · exact dispatchSlotPres_of_prot fun j hj hnd x hP =>
      hFr x (prot_in_slot hB hP).1 (prot_not_dex hB hndD hDSz hP) (prot_not_mktMut hB hndM hMSz hMMag hP)
        (prot_not_pflMut hB hndP hPSz hP) (hNotLp j hj hnd x hP)
        (prot_not_spl (hjs := hjv) hB hNeSpl hndV (Or.inl hVpO) hP) (prot_not_spl (hjs := hjlt) hB hNeSpl hndLT (Or.inl hLTO) hP)

/-! ===========================================================================
    SECTION 4b: OP 23 (`handleTradeWithMatcher`) UNDER `AgaveMatcherCpiLaw`
    & COMPLETE 24-OPCODE `Program.dispatch` SLOT-PRESERVATION THEOREMS
    =========================================================================== -/

/-- Lightweight stack-cleanliness specification above a fixed stack boundary `lo`:
    every byte in `[lo, ACC_MEM_LO)` is untouched and `stackSp` drops by at most `d`. -/
private def SC (lo : Nat) (d : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ lo → lo ≤ STACK_MEM_HI.toNat → m s = .ok a s' →
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    (∀ x : UInt64, lo ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x)

private theorem sc_le {lo d1 d2 : Nat} {α : Type} {m : SolanaM α} (hd : d1 ≤ d2) (hm : SC lo d1 m) : SC lo d2 m :=
  fun s a s' hLo hSp hHi hOk =>
    let ⟨hLe, hDr, hM⟩ := hm s a s' (Nat.le_trans hd hLo) hSp hHi hOk; ⟨hLe, by omega, hM⟩

private theorem sc_pure_eq {lo : Nat} {α : Type} {m : SolanaM α}
    (h : ∀ s a s', m s = .ok a s' → s' = s) : SC lo 0 m :=
  fun s a s' _ _ _ hOk => by rw [h s a s' hOk]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem sc_pure {lo : Nat} {α : Type} (v : α) : SC lo 0 (pure v) :=
  sc_pure_eq fun _ _ _ h => by cases h; rfl

private theorem sc_fail {lo : Nat} {α : Type} (e : UInt64) : SC lo 0 (SolanaM.fail e : SolanaM α) :=
  sc_pure_eq fun _ _ _ h => by cases h

private theorem sc_have {lo d : Nat} {α β : Type} {v : α} {f : α → SolanaM β}
    (h : SC lo d (f v)) : SC lo d (have x := v; f x) := h

private theorem sc_jp1 {lo d d2 : Nat} {α β : Type} {jp : α → SolanaM β} {body : (α → SolanaM β) → SolanaM β}
    (hjp : ∀ x, SC lo d2 (jp x)) (hb : ∀ f : α → SolanaM β, (∀ x, SC lo d2 (f x)) → SC lo d (body f)) :
    SC lo d (have f := jp; body f) := hb jp hjp

private theorem sc_bind {lo d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SC lo d1 m) (hf : ∀ a, SC lo d2 (f a)) : SC lo (d1 + d2) (m >>= f) :=
  fun s b s'' hLo hSp hHi hOk => by
    obtain ⟨a, s', h1, h2⟩ := bind_ok_elim hOk
    have ⟨le1, dr1, m1⟩ := hm s a s' (by omega) hSp hHi h1
    have ⟨le2, dr2, m2⟩ := hf a s' b s'' (by omega) (Nat.le_trans le1 hSp) hHi h2
    exact ⟨Nat.le_trans le2 le1, by omega, fun x hx1 hx2 => (m2 x hx1 hx2).trans (m1 x hx1 hx2)⟩

private theorem sc_bind0 {lo d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SC lo 0 m) (hf : ∀ a, SC lo d (f a)) : SC lo d (m >>= f) := by simpa using sc_bind hm hf

private theorem sc_bind_r0 {lo d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SC lo d m) (hf : ∀ a, SC lo 0 (f a)) : SC lo d (m >>= f) := by simpa using sc_bind hm hf

private theorem sc_bind_le {lo d d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hsum : d1 + d2 ≤ d) (hm : SC lo d1 m) (hf : ∀ a, SC lo d2 (f a)) : SC lo d (m >>= f) :=
  sc_le hsum (sc_bind hm hf)

private theorem sc_req_bind {lo d : Nat} {α : Type} (c : Bool) (e : UInt64) {k : SolanaM α}
    (hk : c = true → SC lo d k) : SC lo d (SolanaM.require c e >>= fun _ => k) :=
  fun s a s' hLo hSp hHi hOk => by
    obtain ⟨_, s1, h1, h2⟩ := bind_ok_elim hOk
    have ⟨hc, hs1⟩ := UserSecurity.require_ok_elim h1; rw [hs1] at h2
    exact hk hc s a s' hLo hSp hHi h2

private theorem sc_ite {lo d : Nat} {α : Type} {c : Prop} [Decidable c]
    {m1 m2 : SolanaM α} (h1 : c → SC lo d m1) (h2 : ¬ c → SC lo d m2) : SC lo d (if c then m1 else m2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

private theorem sc_stackAlloc_bind {lo d : Nat} {α : Type} (n : UInt64) {f : Ptr → SolanaM α}
    (hf : ∀ p : Ptr, p.toNat + ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ lo → SC lo d (f p)) :
    SC lo (((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat + d) (stackAlloc n >>= f) :=
  fun s v s'' hLo hSp hHi hOk => by
    obtain ⟨p, s1, h1, h2⟩ := bind_ok_elim hOk
    unfold stackAlloc rawStackAlloc at h1; cases h1
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := (n + 7) &&& 0xFFFFFFFFFFFFFFF8) (by omega)
    have ⟨le2, dr2, m2⟩ := hf _ (by rw [hSub]; omega) { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } v s''
      (by dsimp only; rw [hSub]; omega) (by dsimp only; rw [hSub]; omega) hHi h2
    exact ⟨by dsimp only at le2; rw [hSub] at le2; omega, by dsimp only at dr2; rw [hSub] at dr2; omega, m2⟩

private theorem sc_loadU8 {lo : Nat} (p off : Ptr) : SC lo 0 (loadU8 p off) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.loadU8_ok_pure h).2

private theorem sc_loadU16 {lo : Nat} (p off : Ptr) : SC lo 0 (loadU16 p off) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.loadU16_ok_pure h).2

private theorem sc_loadU32 {lo : Nat} (p off : Ptr) : SC lo 0 (loadU32 p off) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.loadU32_ok_pure h).2

private theorem sc_loadU64 {lo : Nat} (p off : Ptr) : SC lo 0 (loadU64 p off) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.loadU64_ok_pure h).2

private theorem sc_rawLoadU8 {lo : Nat} (p : Ptr) : SC lo 0 (rawLoadU8 p) :=
  sc_pure_eq fun _ _ _ h => by unfold rawLoadU8 at h; cases h; rfl

private theorem sc_rawLoadU64 {lo : Nat} (p : Ptr) : SC lo 0 (rawLoadU64 p) :=
  sc_pure_eq fun _ _ _ h => by unfold rawLoadU64 at h; cases h; rfl

private theorem sc_dataLen {lo : Nat} (a : AccountView) : SC lo 0 (AccountView.dataLen a) :=
  sc_pure_eq fun _ _ _ h => by unfold AccountView.dataLen rawLoadU64 at h; cases h; rfl

private theorem sc_nextCursor {lo : Nat} (a : AccountView) : SC lo 0 (AccountView.nextCursor a) :=
  sc_pure_eq fun _ _ _ h => UserSecurity.nextCursor_ok_pure h

private theorem sc_checkedAdd64 {lo : Nat} (a b : UInt64) : SC lo 0 (checkedAdd64 a b) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.checkedAdd64_ok_pure h).2.2.2

private theorem sc_checkedSub64 {lo : Nat} (a b e : UInt64) : SC lo 0 (checkedSub64 a b e) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.checkedSub64_ok_pure h).2.2.2

private theorem sc_pubkeyEq {lo : Nat} (a b : Ptr) : SC lo 0 (pubkeyEq a b) :=
  sc_pure_eq fun _ _ _ h => (UserSecurity.pubkeyEq_ok_pure h).1

private theorem sc_requireKeyEq {lo : Nat} (a b e : Ptr) : SC lo 0 (Program.requireKeyEq a b e) :=
  sc_pure_eq fun _ _ _ h => (requireKeyEq_ok h).1

private theorem sc_checkOracleFresh {lo : Nat} (m cur : Ptr) : SC lo 0 (checkOracleFresh m cur) :=
  sc_pure_eq fun _ _ _ h => by
    unfold checkOracleFresh at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
    exact (UserSecurity.require_ok_elim k2).2

private theorem sc_log64 {lo : Nat} (a b c d e : UInt64) : SC lo 0 (log64 a b c d e) :=
  fun _ _ _ _ _ _ h => let ⟨hM, hSp, _, _⟩ := UserSecurity.log64_ok_pure h
    ⟨by rw [hSp]; exact Nat.le_refl _, by rw [hSp]; exact Nat.le_refl _, fun x _ _ => by rw [hM]⟩

private theorem sc_rawStoreU64_acc {lo : Nat} {p v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 < 2 ^ 64) : SC lo 0 (rawStoreU64 p v) :=
  fun _ _ _ _ _ _ h => by
    unfold rawStoreU64 at h; cases h
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi =>
      UserSecurity.mem_writeU64_outside_pure _ _ x v hNW (fun ⟨h1, _⟩ => by omega)⟩

private theorem sc_storeU8_acc {lo : Nat} {p off : Ptr} {v : UInt8}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat < 2 ^ 64) : SC lo 0 (storeU8 p off v) :=
  fun _ _ _ _ _ _ h => by
    unfold storeU8 rawStoreU8 at h; cases h
    have hbo := u64_add_toNat_noWrap (a := p) (b := off) hNW
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi =>
      mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩

private theorem sc_storeU64_acc {lo : Nat} {p off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) : SC lo 0 (storeU64 p off v) :=
  fun _ _ _ _ _ _ h => by
    unfold storeU64 rawStoreU64 at h; cases h
    have hbo := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi =>
      UserSecurity.mem_writeU64_outside_pure _ _ x v (by rw [hbo]; omega) (fun ⟨h1, _⟩ => by rw [hbo] at h1; omega)⟩

private theorem sc_storeU8_below {lo : Nat} {p off : Ptr} {v : UInt8}
    (hHi : p.toNat + off.toNat < lo) (hLoHi : lo ≤ STACK_MEM_HI.toNat) : SC lo 0 (storeU8 p off v) :=
  fun _ _ _ _ _ _ h => by
    unfold storeU8 rawStoreU8 at h; cases h
    have hbo := u64_add_toNat_noWrap (a := p) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun x hxLo _ =>
      mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩

private theorem sc_storeU64_below {lo : Nat} {p off v : Ptr}
    (hHi : p.toNat + off.toNat + 8 ≤ lo) (hLoHi : lo ≤ STACK_MEM_HI.toNat) : SC lo 0 (storeU64 p off v) :=
  fun _ _ _ _ _ _ h => by
    unfold storeU64 rawStoreU64 at h; cases h
    have hbo := u64_add_toNat_noWrap (a := p) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun x hxLo _ =>
      UserSecurity.mem_writeU64_outside_pure _ _ x v (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; rw [hbo]; omega) (fun ⟨_, h2⟩ => by rw [hbo] at h2; omega)⟩

private theorem sc_addU64At_acc {lo : Nat} {p off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) : SC lo 0 (addU64At p off v) :=
  sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_checkedAdd64 _ _) fun _ => sc_storeU64_acc hAcc hNW

private theorem sc_subU64At_acc {lo : Nat} {p off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) : SC lo 0 (subU64At p off v) :=
  sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_checkedSub64 _ _ _) fun _ => sc_storeU64_acc hAcc hNW

private theorem sc_pubkeyCopy_acc {lo : Nat} {dst src : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ dst.toNat) (hNW : dst.toNat + 32 < 2 ^ 64) : SC lo 0 (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  have h8 := u64_add_toNat_noWrap (a := dst) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h16 := u64_add_toNat_noWrap (a := dst) (b := 16) (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have h24 := u64_add_toNat_noWrap (a := dst) (b := 24) (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have : (8 : UInt64).toNat = 8 := rfl; have : (16 : UInt64).toNat = 16 := rfl; have : (24 : UInt64).toNat = 24 := rfl
  exact sc_bind0 (sc_rawLoadU64 _) fun _ => sc_bind0 (sc_rawStoreU64_acc hAcc (by omega)) fun _ =>
    sc_bind0 (sc_rawLoadU64 _) fun _ => sc_bind0 (sc_rawStoreU64_acc (by rw [h8]; omega) (by rw [h8]; omega)) fun _ =>
    sc_bind0 (sc_rawLoadU64 _) fun _ => sc_bind0 (sc_rawStoreU64_acc (by rw [h16]; omega) (by rw [h16]; omega)) fun _ =>
    sc_bind0 (sc_rawLoadU64 _) fun _ => sc_rawStoreU64_acc (by rw [h24]; omega) (by rw [h24]; omega)

private theorem sc_zeroWordsLoop_acc {lo : Nat} {base : Ptr} (n : Nat) (off nw : UInt64)
    (hn : nw.toNat = n) (hAcc : ACC_MEM_LO.toNat ≤ base.toNat)
    (hNW : base.toNat + off.toNat + n * 8 < 2 ^ 64) : SC lo 0 (zeroWordsLoop base off nw) := by
  induction n generalizing off nw with
  | zero =>
    have h0 : nw = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    subst h0; unfold zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]; exact sc_pure ()
  | succ k ih =>
    have hne : (nw == 0) = false := by simp [beq_eq_false_iff_ne]; intro h; rw [h] at hn; cases hn
    unfold zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    have h8 := u64_add_toNat_noWrap (a := off) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hSub := u64_sub_toNat_noWrap (a := nw) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact sc_bind0 (sc_storeU64_acc hAcc (by omega)) fun _ =>
      ih (off + 8) (nw - 1) (by rw [hSub]; have : (1 : UInt64).toNat = 1 := rfl; omega)
        (by rw [h8]; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem sc_mulDiv64 {lo : Nat} (a b d : UInt64) : SC lo 8 (mulDiv64 a b d) :=
  fun s q s' hLo hSp _ h => by
    have ⟨_, _, hsp, hmem⟩ := mulDiv64_ok_spec a b d q s s' hLo h
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)
    exact ⟨by rcases hsp with h1 | h1 <;> rw [h1]; exact Nat.le_refl _; rw [hSub]; omega,
           by rcases hsp with h1 | h1 <;> rw [h1]; omega; rw [hSub]; omega,
           fun x hx _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem sc_mulDiv64Ceil {lo : Nat} (a b d : UInt64) : SC lo 8 (mulDiv64Ceil a b d) :=
  fun s q s' hLo hSp _ h => by
    have ⟨_, _, hsp, hmem⟩ := mulDiv64Ceil_ok_spec a b d q s s' hLo h
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)
    exact ⟨by rcases hsp with h1 | h1 <;> rw [h1]; exact Nat.le_refl _; rw [hSub]; omega,
           by rcases hsp with h1 | h1 <;> rw [h1]; omega; rw [hSub]; omega,
           fun x hx _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem sc_mulDiv64Sat {lo : Nat} (a b d : UInt64) : SC lo 8 (Program.mulDiv64Sat a b d) := by
  unfold Program.mulDiv64Sat; exact sc_ite (fun _ => sc_le (by omega) (sc_pure _)) (fun _ => sc_mulDiv64 a b d)

private theorem sc_mulDiv64CeilSat {lo : Nat} (a b d : UInt64) : SC lo 8 (Program.mulDiv64CeilSat a b d) := by
  unfold Program.mulDiv64CeilSat
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ =>
    sc_bind_r0 (sc_mulDiv64 a b d) fun _ => sc_ite (fun _ => sc_pure _) fun _ =>
      sc_ite (fun _ => sc_ite (fun _ => sc_pure _) fun _ => sc_pure _)
        (fun _ => sc_ite (fun _ => sc_pure _) fun _ => sc_pure _)

private theorem sc_getClockSlot {lo : Nat} : SC lo 40 getClockSlot :=
  fun s slot s' hLo hSp hHi h => by
    unfold getClockSlot at h
    obtain ⟨buf, s1, hAl, k1⟩ := bind_ok_elim h; unfold stackAlloc rawStackAlloc at hAl; cases hAl
    obtain ⟨rc, s2, hClk, k2⟩ := bind_ok_elim k1
    obtain ⟨_, s3, hReq, k3⟩ := bind_ok_elim k2; have ⟨hRc0, hs3⟩ := UserSecurity.require_ok_elim hReq; rw [hs3] at k3
    have ⟨_, hs'⟩ := UserSecurity.loadU64_ok_pure k3; rw [hs']
    have hAl40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
    have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := (40 + 7) &&& 0xFFFFFFFFFFFFFFF8) (by rw [hAl40]; omega)
    unfold sysGetClock at hClk
    by_cases hb0 : (s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) == 0) = true
    · simp only [hb0, ↓reduceIte] at hClk; cases hClk; exact absurd hRc0 (by decide)
    · have hb0f : (s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hClk; cases hClk
      let b := s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8)
      have hbN : b.toNat = s.stackSp.toNat - 40 := by dsimp only [b]; rw [hSub, hAl40]
      have hHiB : STACK_MEM_HI.toNat = 0x300000000 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
      have hb8 := u64_add_toNat_noWrap (a := b) (b := 8) (by omega)
      have hb16 := u64_add_toNat_noWrap (a := b) (b := 16) (by omega)
      have hb24 := u64_add_toNat_noWrap (a := b) (b := 24) (by omega)
      have hb32 := u64_add_toNat_noWrap (a := b) (b := 32) (by omega)
      refine ⟨by change b.toNat ≤ s.stackSp.toNat; omega, by change s.stackSp.toNat ≤ b.toNat + 40; omega, fun x hxLo _ => ?_⟩
      show (((((s.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64
        (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem x = s.mem x
      rw [UserSecurity.mem_writeU64_outside_pure _ (b + 32) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ (b + 24) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ (b + 16) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ (b + 8)  x _ (by omega) (fun ⟨_, h2⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ b        x _ (by omega) (fun ⟨_, h2⟩ => by omega)]

private theorem sc_computeMarginReq {lo : Nat} (e m b : UInt64) : SC lo 16 (computeMarginReq e m b) := by
  unfold computeMarginReq
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure 0)) fun _ =>
    sc_bind (sc_mulDiv64Ceil e m POS_SCALE) fun _ => sc_mulDiv64Ceil _ b BPS_DEN

private theorem sc_computeMarginWithFloor {lo : Nat} (e m b fl : UInt64) : SC lo 16 (computeMarginWithFloor e m b fl) := by
  unfold computeMarginWithFloor
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure 0)) fun _ => sc_bind_r0 (sc_computeMarginReq e m b) fun _ => sc_pure _

private theorem sc_legEffectiveQty {lo : Nat} (m lp : Ptr) : SC lo 8 (legEffectiveQty m lp) := by
  unfold legEffectiveQty
  exact sc_bind0 (sc_loadU8 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_ite (fun _ => sc_le (by omega) (sc_pure 0)) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_mulDiv64 _ _ _

private theorem sc_deriveAdlU64 {lo : Nat} (oi rawB : UInt64) : SC lo 8 (deriveAdlU64 oi rawB) := by
  unfold deriveAdlU64
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ => sc_mulDiv64 ADL_ONE oi rawB

private theorem sc_haircutPayoutU64 {lo : Nat} (p r t : UInt64) : SC lo 8 (haircutPayoutU64 p r t) := by
  unfold haircutPayoutU64
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure 0)) fun _ => sc_mulDiv64 p _ t

private theorem sc_proportionalRawRedU64 {lo : Nat} (q rl rs ois : UInt64) : SC lo 8 (proportionalRawRedU64 q rl rs ois) := by
  unfold proportionalRawRedU64
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ =>
    sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ => sc_bind_r0 (sc_mulDiv64Ceil q rs ois) fun _ => sc_pure _

private theorem sc_postAdlRawAddU64 {lo : Nat} (q ois rs : UInt64) : SC lo 8 (postAdlRawAddU64 q ois rs) := by
  unfold postAdlRawAddU64
  exact sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ => sc_req_bind _ _ fun _ =>
    sc_ite (fun _ => sc_le (by omega) (sc_pure _)) fun _ => sc_bind_r0 (sc_mulDiv64Ceil q rs ois) fun _ => sc_pure _

private theorem sc_findLegLoop {lo : Nat} (p mid : Ptr) (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) :
    SC lo 0 (findLegLoop p mid i) := by
  induction rem generalizing i with
  | zero =>
    have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold findLegLoop; simp only [hge, ↓reduceDIte]; exact sc_pure _
  | succ k ih =>
    have hlt : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    unfold findLegLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_toNat_noWrap (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact sc_bind0 (sc_loadU8 _ _) fun _ => sc_ite (fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
      sc_ite (fun _ => sc_pure _) fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega))
      (fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega))

private theorem sc_findEmptySlotLoop {lo : Nat} (p : Ptr) (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) :
    SC lo 0 (findEmptySlotLoop p i) := by
  induction rem generalizing i with
  | zero =>
    have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold findEmptySlotLoop; simp only [hge, ↓reduceDIte]; exact sc_pure _
  | succ k ih =>
    have hlt : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    unfold findEmptySlotLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_toNat_noWrap (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact sc_bind0 (sc_loadU8 _ _) fun _ =>
      sc_ite (fun _ => sc_pure _) fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)

private theorem sc_findMktInArrLoop {lo : Nat} (arr lpKey : Ptr) (rem : Nat) (i cnt : UInt64) (hrem : cnt.toNat - i.toNat = rem) :
    SC lo 0 (findMktInArrLoop arr lpKey i cnt) := by
  induction rem generalizing i with
  | zero =>
    have hge : ¬ (i < cnt) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    unfold findMktInArrLoop; simp only [hge, ↓reduceDIte]; exact sc_pure 0
  | succ k ih =>
    have hlt : i < cnt := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold findMktInArrLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_toNat_noWrap (a := i) (b := 1) (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_pubkeyEq _ _) fun _ =>
      sc_ite (fun _ => sc_pure _) fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)

private theorem sc_findMktInTrailLoop {lo : Nat} (lpKey : Ptr) (n : Nat) (cur rem : UInt64) (hn : rem.toNat = n) :
    SC lo 0 (findMktInTrailLoop cur lpKey rem) := by
  induction n generalizing cur rem with
  | zero =>
    have h0 : ¬ (rem > 0) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; have : (0 : UInt64).toNat = 0 := rfl; omega
    unfold findMktInTrailLoop; simp only [h0, ↓reduceDIte]; exact sc_pure 0
  | succ k ih =>
    have hpos : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by have : (0 : UInt64).toNat = 0 := rfl; omega)
    unfold findMktInTrailLoop; simp only [hpos, ↓reduceDIte]
    have hSub := u64_sub_toNat_noWrap (a := rem) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    have hStep : SC lo 0 (do let nxt ← AccountView.nextCursor cur; findMktInTrailLoop nxt lpKey (rem - 1)) :=
      sc_bind0 (sc_nextCursor _) fun nxt => ih nxt (rem - 1) (by rw [hSub]; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact sc_bind0 (sc_rawLoadU8 _) fun _ => sc_ite (fun _ => sc_bind0 (sc_pubkeyEq _ _) fun _ => sc_ite (fun _ => sc_pure _) fun _ => hStep) (fun _ => hStep)

private theorem sc_verifyLegFreshAgainstMkt {lo : Nat} (pflData lp mkt progId curSlot : UInt64) (reqL : Bool) :
    SC lo 24 (verifyLegFreshAgainstMkt pflData lp mkt progId curSlot reqL) := by
  unfold verifyLegFreshAgainstMkt
  apply sc_bind0 (sc_requireKeyEq _ _ _); intro _
  apply sc_bind0 (sc_dataLen _); intro _; apply sc_req_bind _ _; intro _
  apply sc_bind0 (sc_loadU32 _ _); intro _; apply sc_req_bind _ _; intro _
  apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU8 _ _); intro _
  apply sc_ite
  · intro _
    apply sc_req_bind _ _; intro _; apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind_le (d1 := 8) (d2 := 16) (by omega) (sc_mulDiv64 _ _ _); intro _
    apply sc_bind_r0 (sc_computeMarginWithFloor _ _ _ _); intro _
    exact sc_bind0 (sc_loadU64 _ _) fun _ => sc_pure_eq fun _ _ _ h => (UserSecurity.require_ok_elim h).2
  · intro _
    apply sc_req_bind _ _; intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_le (d1 := 8) (d2 := 24) (by omega)
    apply sc_bind_r0 (sc_mulDiv64CeilSat _ _ _); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_checkedAdd64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_checkedAdd64 _ _); intro _
    exact sc_pure_eq fun _ _ _ h => (UserSecurity.require_ok_elim h).2

private theorem sc_verifyLegMktFresh {lo : Nat} (pflData lp freshCtx curSlot : UInt64) (reqL : Bool) :
    SC lo 24 (verifyLegMktFresh pflData lp freshCtx curSlot reqL) := by
  unfold verifyLegMktFresh
  apply sc_bind0 (sc_loadU64 _ _); intro progId; apply sc_bind0 (sc_loadU64 _ _); intro mktArr
  apply sc_bind0 (sc_loadU64 _ _); intro k; apply sc_bind0 (sc_loadU64 _ _); intro afterMkts
  apply sc_bind0 (sc_loadU64 _ _); intro trailCnt
  dsimp only
  have hTail : ∀ mFound : UInt64, SC lo 24 (do
      SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
      verifyLegFreshAgainstMkt pflData lp mFound progId curSlot reqL) := fun mFound =>
    sc_req_bind _ _ fun _ => sc_verifyLegFreshAgainstMkt _ _ _ _ _ _
  have hCont : ∀ m1 : UInt64, SC lo 24 (
      if (m1 != 0) = true then do let mFound ← pure m1; SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; verifyLegFreshAgainstMkt pflData lp mFound progId curSlot reqL
      else if trailCnt > 0 then do let mFound ← findMktInTrailLoop afterMkts (lp + LegOff.market) trailCnt; SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; verifyLegFreshAgainstMkt pflData lp mFound progId curSlot reqL
      else do let mFound ← pure 0; SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; verifyLegFreshAgainstMkt pflData lp mFound progId curSlot reqL) := fun m1 =>
    sc_ite (fun _ => sc_bind0 (sc_pure m1) hTail)
      (fun _ => sc_ite (fun _ => sc_bind0 (sc_findMktInTrailLoop _ _ _ _ rfl) hTail) (fun _ => sc_bind0 (sc_pure 0) hTail))
  exact sc_ite (fun _ => sc_bind0 (sc_findMktInArrLoop mktArr (lp + LegOff.market) k.toNat 0 k (by simp)) hCont)
    (fun _ => sc_bind0 (sc_pure 0) hCont)

private theorem sc_checkAllLegsFreshLoop {lo : Nat} (pflData freshCtx curSlot : UInt64) (reqL : Bool)
    (rem : Nat) (idx : UInt64) (hrem : MAX_LEGS.toNat - idx.toNat = rem) :
    SC lo (rem * 24) (checkAllLegsFreshLoop pflData freshCtx curSlot idx reqL) := by
  induction rem generalizing idx with
  | zero =>
    have hge : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold checkAllLegsFreshLoop; simp only [hge, ↓reduceDIte]; exact sc_pure ()
  | succ k ih =>
    have hlt : ¬ (idx ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    unfold checkAllLegsFreshLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_toNat_noWrap (a := idx) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    have hNext := ih (idx + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)
    have hAfter : SC lo ((k + 1) * 24) (do
        if freshCtx != 0 then verifyLegMktFresh pflData (legPtrAt pflData idx) freshCtx curSlot reqL
        checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) reqL) :=
      sc_ite (fun _ => sc_bind_le (d1 := 24) (d2 := k * 24) (by omega) (sc_verifyLegMktFresh _ _ _ _ _) fun _ => hNext)
        (fun _ => sc_le (by omega) hNext)
    apply sc_bind0 (sc_loadU8 _ _); intro _
    apply sc_ite _ (fun _ => sc_le (by omega) hNext); intro _
    apply sc_bind0 (sc_loadU8 _ _); intro _
    apply sc_ite _ (fun _ => sc_le (by omega) hNext); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_req_bind _ _; intro _
    exact sc_ite (fun _ => sc_bind0 (sc_loadU8 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
      sc_bind0 (sc_loadU64 _ _) fun _ => sc_req_bind _ _ fun _ => hAfter) (fun _ => hAfter)

private theorem sc_requirePortfolioIm {lo : Nat} (p fc cur : Ptr) : SC lo 192 (requirePortfolioIm p fc cur) := by
  unfold requirePortfolioIm
  exact sc_bind_r0 (sc_checkAllLegsFreshLoop p fc cur true 8 0 (by decide)) fun _ =>
    sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_bind0 (sc_checkedAdd64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_pure_eq fun _ _ _ h => (UserSecurity.require_ok_elim h).2

private theorem sc_legCloseCapU64 {lo : Nat} (m p mid : Ptr) (side : UInt8) : SC lo 8 (legCloseCapU64 m p mid side) := by
  unfold legCloseCapU64
  apply sc_bind0 (sc_findLegLoop p mid 8 0 (by decide)); intro _
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure 0)); intro _
  apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_ite (fun _ => sc_le (by omega) (sc_pure 0)); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_ite (fun _ => sc_le (by omega) (sc_pure 0)); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure 0)); intro _
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure _)); intro _
  exact sc_bind_r0 (sc_mulDiv64Ceil _ _ _) fun _ => sc_pure _

private theorem sc_legPtrAt_bounds {p slot : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) :
    ACC_MEM_LO.toNat ≤ (legPtrAt p slot).toNat ∧ (legPtrAt p slot).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
  have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl
  have h976 : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
  have hMul : (slot * PflOff.legStride).toNat = slot.toNat * 104 := by
    rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
  have h1 := u64_add_toNat_noWrap (a := p) (b := PflOff.headerSize) (by omega)
  have h2 := u64_add_toNat_noWrap (a := p + PflOff.headerSize) (b := slot * PflOff.legStride) (by rw [h1, hMul]; omega)
  have hLP : (legPtrAt p slot).toNat = p.toNat + 144 + slot.toNat * 104 := by unfold legPtrAt; rw [h2, h1, h144, hMul]
  exact ⟨by omega, by omega⟩

private theorem sc_leg_storeU8 {lo : Nat} {p slot off : Ptr} {v : UInt8}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) (hOff : off.toNat < PflOff.legStride.toNat) :
    SC lo 0 (storeU8 (legPtrAt p slot) off v) :=
  let ⟨h1, h2⟩ := sc_legPtrAt_bounds hAcc hNW hLt; sc_storeU8_acc h1 (by omega)

private theorem sc_leg_storeU64 {lo : Nat} {p slot off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat) :
    SC lo 0 (storeU64 (legPtrAt p slot) off v) :=
  let ⟨h1, h2⟩ := sc_legPtrAt_bounds hAcc hNW hLt; sc_storeU64_acc h1 (by omega)

private theorem sc_leg_addU64At {lo : Nat} {p slot off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat) :
    SC lo 0 (addU64At (legPtrAt p slot) off v) :=
  sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_checkedAdd64 _ _) fun _ => sc_leg_storeU64 hAcc hNW hLt hOff

private theorem sc_leg_subU64At {lo : Nat} {p slot off v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat) :
    SC lo 0 (subU64At (legPtrAt p slot) off v) :=
  sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_checkedSub64 _ _ _) fun _ => sc_leg_storeU64 hAcc hNW hLt hOff

private theorem sc_dex_add {lo : Nat} {d : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hNW : d.toNat + DexOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ DexOff.size.toNat := by decide) : SC lo 0 (addU64At d off v) :=
  sc_addU64At_acc hAcc (by omega)

private theorem sc_dex_sub {lo : Nat} {d : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hNW : d.toNat + DexOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ DexOff.size.toNat := by decide) : SC lo 0 (subU64At d off v) :=
  sc_subU64At_acc hAcc (by omega)

private theorem sc_mkt_u8 {lo : Nat} {m : Ptr} (off : Ptr) {v : UInt8}
    (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat < MktOff.size.toNat := by decide) : SC lo 0 (storeU8 m off v) :=
  sc_storeU8_acc hAcc (by omega)

private theorem sc_mkt_u64 {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SC lo 0 (storeU64 m off v) :=
  sc_storeU64_acc hAcc (by omega)

private theorem sc_mkt_add {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SC lo 0 (addU64At m off v) :=
  sc_addU64At_acc hAcc (by omega)

private theorem sc_mkt_sub {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SC lo 0 (subU64At m off v) :=
  sc_subU64At_acc hAcc (by omega)

private theorem sc_pfl_u8 {lo : Nat} {p : Ptr} (off : Ptr) {v : UInt8}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat < PflOff.size.toNat := by decide) : SC lo 0 (storeU8 p off v) :=
  sc_storeU8_acc hAcc (by omega)

private theorem sc_pfl_u64 {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SC lo 0 (storeU64 p off v) :=
  sc_storeU64_acc hAcc (by omega)

private theorem sc_pfl_add {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SC lo 0 (addU64At p off v) :=
  sc_addU64At_acc hAcc (by omega)

private theorem sc_pfl_sub {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SC lo 0 (subU64At p off v) :=
  sc_subU64At_acc hAcc (by omega)

private theorem sc_freeLegIfEmpty {lo : Nat} {p slot : Ptr}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) : SC lo 0 (freeLegIfEmpty p slot) := by
  unfold freeLegIfEmpty
  have ⟨hLpLo, hLpHi⟩ := sc_legPtrAt_bounds hAcc hNW hLt
  apply sc_bind0 (sc_loadU8 _ _); intro _
  apply sc_ite _ (fun _ => sc_pure ()); intro _
  apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_ite _ (fun _ => sc_pure ()); intro _
  have hZW : (legPtrAt p slot).toNat + (0 : UInt64).toNat + (PflOff.legStride >>> 3).toNat * 8 < 2 ^ 64 := by
    have : (PflOff.legStride >>> 3).toNat = 13 := by decide
    have : (0 : UInt64).toNat = 0 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega
  apply sc_bind0 (sc_zeroWordsLoop_acc (PflOff.legStride >>> 3).toNat 0 _ rfl hLpLo hZW); intro _
  apply sc_bind0 (sc_loadU8 _ _); intro _
  exact sc_pfl_u8 PflOff.legCount hAcc hNW

private theorem sc_findAllocBind {lo d : Nat} {α : Type} {p mktKey mid : Ptr} {f : Ptr → SolanaM α}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hf : ∀ slot, slot.toNat < MAX_LEGS.toNat → SC lo d (f slot)) :
    SC lo d (findOrAllocLegSlot p mktKey mid >>= f) :=
  fun s v s'' hLo hSp hHi hOk => by
    obtain ⟨slot, s1, h1, h2⟩ := bind_ok_elim hOk
    unfold findOrAllocLegSlot at h1
    obtain ⟨ex, a1, ha1, ka1⟩ := bind_ok_elim h1
    have ⟨le1, dr1, m1⟩ := sc_findLegLoop (lo := lo) p mid 8 0 (by decide) s ex a1 (Nat.zero_le _) hSp hHi ha1
    by_cases hEx : ex < MAX_LEGS
    · simp only [hEx, ↓reduceIte] at ka1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(requireKeyEq_ok ha2).1] at ka2; cases ka2
      have ⟨le2, dr2, m2⟩ := hf slot (UInt64.lt_iff_toNat_lt.mp hEx) s1 v s'' (by omega) (Nat.le_trans le1 hSp) hHi h2
      exact ⟨Nat.le_trans le2 le1, by omega, fun x hx1 hx2 => (m2 x hx1 hx2).trans (m1 x hx1 hx2)⟩
    · simp only [hEx, ↓reduceIte] at ka1
      obtain ⟨cnt, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(UserSecurity.loadU8_ok_pure ha2).2] at ka2
      obtain ⟨em, a3, ha3, ka3⟩ := bind_ok_elim ka2
      have ⟨le3, dr3, m3⟩ := sc_findEmptySlotLoop (lo := lo) p 8 0 (by decide) a1 em a3 (Nat.zero_le _) (Nat.le_trans le1 hSp) hHi ha3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hEmB, hsa4⟩ := UserSecurity.require_ok_elim ha4; rw [hsa4] at ka4
      have hLt : em.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmB)
      have ⟨hLpLo, hLpHi⟩ := sc_legPtrAt_bounds hAcc hNW hLt
      have h16 := u64_add_toNat_noWrap (a := legPtrAt p em) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have hW : SC lo 0 (do
          let lp := legPtrAt p em
          storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.marketId mid
          pubkeyCopy (lp + LegOff.market) mktKey; storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0; storeU64 lp LegOff.cachedIm 0
          storeU64 lp LegOff.lastRefreshSlot 0; storeU64 lp LegOff.lockedMm 0
          storeU8 p PflOff.legCount (cnt + 1); return em) :=
        sc_bind0 (sc_leg_storeU8 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU8 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_pubkeyCopy_acc (by rw [h16]; omega) (by rw [h16]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_leg_storeU64 hAcc hNW hLt (by decide)) fun _ =>
        sc_bind0 (sc_pfl_u8 PflOff.legCount hAcc hNW) fun _ => sc_pure em
      have ⟨le4, dr4, m4⟩ := hW a3 slot s1 (Nat.zero_le _) (Nat.le_trans le3 (Nat.le_trans le1 hSp)) hHi ka4
      have hSlotEq : slot = em := by
        obtain ⟨_, _, _, k⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
        obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
        obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
        obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
        cases k; rfl
      rw [hSlotEq] at h2
      have ⟨le5, dr5, m5⟩ := hf em hLt s1 v s'' (by omega) (Nat.le_trans le4 (Nat.le_trans le3 (Nat.le_trans le1 hSp))) hHi h2
      exact ⟨Nat.le_trans le5 (Nat.le_trans le4 (Nat.le_trans le3 le1)), by omega,
        fun x hx1 hx2 => (m5 x hx1 hx2).trans ((m4 x hx1 hx2).trans ((m3 x hx1 hx2).trans (m1 x hx1 hx2)))⟩

private theorem sc_syncLegMargins {lo : Nat} {m p slot cur : Ptr}
    (hPAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hPNW : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLt : slot.toNat < MAX_LEGS.toNat) : SC lo 40 (syncLegMargins m p slot cur) := by
  unfold syncLegMargins
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind_le (d1 := 8) (d2 := 32) (by omega) (sc_legEffectiveQty m _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind_le (d1 := 16) (d2 := 16) (by omega) (sc_computeMarginWithFloor _ _ _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind_r0 (sc_computeMarginWithFloor _ _ _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_have; apply sc_have
  apply sc_bind0 (sc_checkedAdd64 _ _); intro _; apply sc_bind0 (sc_checkedAdd64 _ _); intro _
  apply sc_bind0 (sc_pfl_u64 PflOff.totalMm hPAcc hPNW); intro _
  apply sc_bind0 (sc_pfl_u64 PflOff.totalIm hPAcc hPNW); intro _
  apply sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)); intro _
  apply sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)); intro _
  apply sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)); intro _
  apply sc_bind0 (sc_leg_storeU8 hPAcc hPNW hLt (by decide)); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind0 (sc_leg_storeU8 hPAcc hPNW hLt (by decide)); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  exact sc_ite (fun _ =>
    sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)) fun _ =>
    sc_bind0 (sc_pfl_sub PflOff.totalLockedMm hPAcc hPNW) fun _ =>
    sc_pfl_add PflOff.capital hPAcc hPNW)
    fun _ => sc_ite (fun _ =>
      sc_bind0 (sc_loadU64 _ _) fun _ => sc_ite (fun _ =>
        sc_bind0 (sc_pfl_u64 PflOff.capital hPAcc hPNW) fun _ =>
        sc_bind0 (sc_pfl_add PflOff.totalLockedMm hPAcc hPNW) fun _ =>
        sc_leg_storeU64 hPAcc hPNW hLt (by decide)) (fun _ => sc_pure ())) (fun _ => sc_pure ())

private theorem sc_creditMarketFromLoser {lo : Nat} {d m cap : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    SC lo 0 (creditMarketFromLoser d m cap) := by
  unfold creditMarketFromLoser
  apply sc_bind0 (sc_loadU64 _ _); intro fronted
  have hAfter : SC lo 0 (do if cap - (if cap < fronted then cap else fronted) > 0 then addU64At m MktOff.realizedPool (cap - (if cap < fronted then cap else fronted)); addU64At d DexOff.totalResidual (cap - (if cap < fronted then cap else fronted))) :=
    sc_ite (fun _ => sc_bind0 (sc_mkt_add MktOff.realizedPool hMAcc hMNW) fun _ =>
      sc_dex_add DexOff.totalResidual hDAcc hDNW) (fun _ => sc_pure ())
  exact sc_ite (fun _ =>
    sc_bind0 (sc_mkt_sub MktOff.insFronted hMAcc hMNW) fun _ =>
    sc_bind0 (sc_mkt_add MktOff.insurance hMAcc hMNW) fun _ =>
    sc_bind0 (sc_dex_add DexOff.totalInsurance hDAcc hDNW) fun _ => hAfter) (fun _ => hAfter)

private theorem sc_realizeFrontedPnl {lo : Nat} {d m f pp rp tp ai : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hPAcc : ACC_MEM_LO.toNat ≤ f.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPNW : f.toNat + PflOff.size.toNat < 2 ^ 64) :
    SC lo 0 (realizeFrontedPnl d m f pp rp tp ai) := by
  unfold realizeFrontedPnl
  refine sc_bind0 (sc_checkedAdd64 _ _) fun _ => sc_ite (fun _ => ?_) (fun _ => sc_pure pp)
  exact sc_have <| sc_have <| sc_jp1 (d2 := 0) (fun _ =>
    sc_jp1 (d2 := 0) (fun _ =>
      sc_bind0 (sc_pfl_add PflOff.capital hPAcc hPNW) fun _ =>
      sc_bind0 (sc_dex_add DexOff.totalCapital hDAcc hDNW) fun _ =>
      sc_bind0 (sc_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ => sc_pure 0) fun _ hjp2 =>
    sc_ite (fun _ =>
      sc_bind0 (sc_mkt_sub MktOff.insurance hMAcc hMNW) fun _ =>
      sc_bind0 (sc_dex_sub DexOff.totalInsurance hDAcc hDNW) fun _ =>
      sc_bind0 (sc_mkt_add MktOff.insFronted hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    sc_ite (fun _ =>
      sc_bind0 (sc_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ =>
      sc_bind0 (sc_dex_sub DexOff.totalResidual hDAcc hDNW) hjp1) fun _ => hjp1 ()

private theorem sc_realizeWinnerPnl {lo : Nat} {d m f posPnl cur : Ptr} (fh : Bool)
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hPAcc : ACC_MEM_LO.toNat ≤ f.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPNW : f.toNat + PflOff.size.toNat < 2 ^ 64) :
    SC lo 8 (Program.realizeWinnerPnl d m f posPnl cur fh) := by
  unfold Program.realizeWinnerPnl
  refine sc_ite (fun _ => sc_le (by omega) (sc_pure 0)) fun _ =>
    sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_bind0 (sc_loadU8 _ _) fun _ => sc_ite (fun _ => ?_) (fun _ => ?_)
  · exact sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_have <|
      sc_ite (fun _ => sc_le (by omega) (sc_pure posPnl)) fun _ =>
        sc_bind_r0 (sc_haircutPayoutU64 _ _ _) fun _ =>
        sc_jp1 (d2 := 0) (fun _ =>
          sc_bind0 (sc_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ =>
          sc_bind0 (sc_loadU64 _ _) fun _ =>
          sc_jp1 (d2 := 0) (fun _ => sc_pure 0) fun _ hjp2 =>
            sc_ite (fun _ => sc_bind0 (sc_mkt_u8 MktOff.deficitMode hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
        sc_ite (fun _ =>
          sc_bind0 (sc_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ =>
          sc_bind0 (sc_dex_sub DexOff.totalResidual hDAcc hDNW) fun _ =>
          sc_bind0 (sc_pfl_add PflOff.capital hPAcc hPNW) fun _ =>
          sc_bind0 (sc_dex_add DexOff.totalCapital hDAcc hDNW) hjp1) fun _ => hjp1 ()
  · refine sc_ite (fun _ => ?_) (fun _ => ?_)
    · exact sc_bind_r0 (sc_haircutPayoutU64 _ _ _) fun _ =>
        sc_jp1 (d2 := 0) (fun _ => sc_bind0 (sc_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ => sc_pure 0) fun _ hjp1 =>
        sc_ite (fun _ =>
          sc_bind0 (sc_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ =>
          sc_bind0 (sc_dex_sub DexOff.totalResidual hDAcc hDNW) fun _ =>
          sc_bind0 (sc_pfl_add PflOff.capital hPAcc hPNW) fun _ =>
          sc_bind0 (sc_dex_add DexOff.totalCapital hDAcc hDNW) hjp1) fun _ => hjp1 ()
    · exact sc_bind0 (sc_loadU16 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
        sc_have <| sc_bind0 (sc_loadU8 _ _) fun _ =>
        sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
        sc_ite (fun _ =>
          sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ =>
          sc_bind0 (sc_checkedAdd64 _ _) fun _ =>
          sc_jp1 (d2 := 0) (fun _ => sc_have (sc_realizeFrontedPnl hDAcc hMAcc hPAcc hDNW hMNW hPNW)) fun _ hjp =>
          sc_ite (fun _ => sc_le (by omega) (sc_bind0 (sc_pure _) hjp)) fun _ =>
            sc_bind_r0 (sc_mulDiv64 _ _ _) hjp)
          fun _ => sc_le (by omega) (sc_pure posPnl)

private theorem sc_writeOffShortfall {lo : Nat} {m sf : Ptr} (ab : Bool)
    (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    SC lo 0 (Program.writeOffShortfall m sf ab) := by
  unfold Program.writeOffShortfall
  exact sc_ite (fun _ => sc_pure 0) fun _ =>
    sc_jp1 (d2 := 0) (fun _ =>
      sc_bind0 (sc_loadU64 _ _) fun _ =>
      sc_have <| sc_jp1 (d2 := 0) (fun _ =>
        sc_have <| sc_jp1 (d2 := 0) (fun _ => sc_pure _) fun _ hjp3 =>
          sc_ite (fun _ => sc_bind0 (sc_mkt_u8 MktOff.deficitMode hMAcc hMNW) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
        sc_ite (fun _ => sc_bind0 (sc_mkt_sub MktOff.insFronted hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    sc_ite (fun _ => sc_bind0 (sc_fail _) hjp1) fun _ => hjp1 ()

private theorem sc_creditSatGain {lo : Nat} {m posPnl rawGain : Ptr}
    (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    SC lo 0 (Program.creditSatGain m posPnl rawGain) := by
  unfold Program.creditSatGain
  exact sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_have <| sc_bind0 (sc_mkt_u64 MktOff.totalPosPnl hMAcc hMNW) fun _ => sc_pure _

private theorem sc_settleFirewallLoss {lo : Nat} {d m p slot posPnl loss : Ptr} (ab : Bool)
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hPAcc : ACC_MEM_LO.toNat ≤ p.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : slot.toNat < MAX_LEGS.toNat) :
    SC lo 0 (Program.settleFirewallLoss d m p (legPtrAt p slot) posPnl loss ab) := by
  unfold Program.settleFirewallLoss
  exact sc_have <| sc_have <| sc_jp1 (d2 := 0) (fun _ =>
    sc_have <| sc_bind0 (sc_loadU64 _ _) fun _ =>
    sc_have <| sc_jp1 (d2 := 0) (fun _ =>
      sc_have <| sc_bind0 (sc_loadU64 _ _) fun _ =>
      sc_have <| sc_jp1 (d2 := 0) (fun _ =>
        sc_bind0 (sc_writeOffShortfall ab hMAcc hMNW) fun _ =>
        sc_have <| sc_jp1 (d2 := 0) (fun _ => sc_pure _) fun _ hjp4 =>
          sc_ite (fun _ =>
            sc_bind0 (sc_dex_sub DexOff.totalCapital hDAcc hDNW) fun _ =>
            sc_bind0 (sc_creditMarketFromLoser hDAcc hMAcc hDNW hMNW) hjp4) fun _ => hjp4 ()) fun _ hjp3 =>
        sc_ite (fun _ =>
          sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)) fun _ =>
          sc_bind0 (sc_pfl_sub PflOff.totalLockedMm hPAcc hPNW) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
      sc_ite (fun _ => sc_bind0 (sc_pfl_u64 PflOff.capital hPAcc hPNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
    sc_ite (fun _ => sc_bind0 (sc_mkt_sub MktOff.totalPosPnl hMAcc hMNW) hjp1) fun _ => hjp1 ()

private theorem sc_settleAndRefreshLeg {lo : Nat} {d m p slot cur : Ptr} (fh ab : Bool)
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hPAcc : ACC_MEM_LO.toNat ≤ p.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : slot.toNat < MAX_LEGS.toNat) :
    SC lo 56 (settleAndRefreshLeg d m p slot cur fh ab) := by
  unfold Program.settleAndRefreshLeg
  apply sc_have
  apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro posPnl0
  have hTail : ∀ (pp sf : UInt64), SC lo 48 (do
      let __x ← Program.realizeWinnerPnl d m p pp cur fh
      have posPnl : UInt64 := __x
      storeU64 (legPtrAt p slot) LegOff.posPnl posPnl
      Program.syncLegMargins m p slot cur
      pure sf) := fun pp sf =>
    sc_bind_le (d1 := 8) (d2 := 40) (by omega) (sc_realizeWinnerPnl fh hDAcc hMAcc hPAcc hDNW hMNW hPNW) fun _ =>
    sc_have <| sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)) fun _ =>
    sc_bind_r0 (sc_syncLegMargins hPAcc hPNW hLt) fun _ => sc_pure sf
  apply sc_have; apply sc_ite _ (fun _ => sc_le (by omega) (hTail posPnl0 0)); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro kSide; apply sc_bind0 (sc_loadU64 _ _); intro _
  have hInner : ∀ (pp sf : UInt64), SC lo 48 (do
      let __r ← storeU64 (legPtrAt p slot) LegOff.entryK kSide
      (fun __r posPnl shortfall => do
        let __x ← Program.realizeWinnerPnl d m p posPnl cur fh
        have posPnl : UInt64 := __x
        storeU64 (legPtrAt p slot) LegOff.posPnl posPnl
        Program.syncLegMargins m p slot cur
        pure shortfall) __r pp sf) := fun pp sf =>
    sc_bind0 (sc_leg_storeU64 hPAcc hPNW hLt (by decide)) fun _ => hTail pp sf
  apply sc_have; apply sc_ite
  · intro _
    apply sc_bind_le (d1 := 8) (d2 := 48) (by omega) (sc_mulDiv64Sat _ _ _); intro _
    apply sc_bind0 (sc_creditSatGain hMAcc hMNW); intro p'; apply sc_have; exact hInner p' 0
  · intro _; apply sc_ite _ (fun _ => sc_le (by omega) (hInner posPnl0 0)); intro _
    apply sc_bind_le (d1 := 8) (d2 := 48) (by omega) (sc_mulDiv64CeilSat _ _ _); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_settleFirewallLoss ab hDAcc hMAcc hPAcc hDNW hMNW hPNW hLt); intro pr
    apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_have; apply sc_ite
    · intro _; apply sc_bind0 (sc_mkt_u64 MktOff.lastRampSlot hMAcc hMNW); intro _; apply sc_have; apply sc_have; exact hInner pr.1 pr.2
    · intro _; apply sc_have; apply sc_have; exact hInner pr.1 pr.2

private theorem sc_creditTradeFee {lo : Nat} {d m totalFee : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    SC lo 8 (creditTradeFee d m totalFee) := by
  unfold creditTradeFee
  apply sc_bind0 (sc_dex_sub DexOff.totalCapital hDAcc hDNW); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  dsimp only
  have hAfterRew : ∀ rewFee : UInt64, SC lo 0 (do
      let remFee := totalFee - rewFee
      if remFee > 0 then do
        if (← loadU64 m MktOff.fundingCfg) != 0 then
          addU64At d DexOff.totalSurplus remFee
        else do
          addU64At m MktOff.insurance remFee
          addU64At d DexOff.totalInsurance remFee
      if rewFee > 0 then do
        addU64At m MktOff.rewardAccrued rewFee
        addU64At d DexOff.totalRewards rewFee) := fun rewFee => by
    dsimp only
    have hRew : SC lo 0 (if rewFee > 0 then do addU64At m MktOff.rewardAccrued rewFee; addU64At d DexOff.totalRewards rewFee else pure ()) :=
      sc_ite (fun _ => sc_bind0 (sc_mkt_add MktOff.rewardAccrued hMAcc hMNW) fun _ => sc_dex_add DexOff.totalRewards hDAcc hDNW) (fun _ => sc_pure ())
    apply sc_ite _ (fun _ => hRew); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _
    exact sc_ite (fun _ => sc_bind0 (sc_dex_add DexOff.totalSurplus hDAcc hDNW) fun _ => hRew)
      (fun _ => sc_bind0 (sc_mkt_add MktOff.insurance hMAcc hMNW) fun _ => sc_bind0 (sc_dex_add DexOff.totalInsurance hDAcc hDNW) fun _ => hRew)
  exact sc_ite (fun _ => sc_le (by omega) (sc_bind0 (sc_pure 0) hAfterRew)) (fun _ => sc_bind_r0 (sc_mulDiv64 _ _ _) hAfterRew)

private theorem sc_updatePremiumEwma {lo : Nat} {m qty ep mp oiRef fee : Ptr}
    (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    SC lo 24 (updatePremiumEwma m qty ep mp oiRef fee) := by
  unfold updatePremiumEwma
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure ())); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure ())); intro _
  let isPos := ep >= mp
  let pDiff := if isPos then ep - mp else mp - ep
  change SC lo 24 (do
    let rawSample ← mulDiv64 pDiff POS_SCALE mp
    let maxPremE6 := (← loadU64 m MktOff.maxMoveBps) * 100
    let sampleMag := if rawSample < maxPremE6 then rawSample else maxPremE6
    let sampleBiased := if isPos then PREM_ZERO + sampleMag else PREM_ZERO - sampleMag
    let rawW ← mulDiv64 qty POS_SCALE oiRef
    let wE6 := if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6
    if wE6 == 0 then return ()
    let curBiased ← loadU64 m MktOff.premiumEwma
    let cur := if curBiased == 0 then PREM_ZERO else curBiased
    let nextBiased ←
      if sampleBiased >= cur then do
        let step ← mulDiv64 (sampleBiased - cur) wE6 POS_SCALE; pure (cur + step)
      else do
        let step ← mulDiv64 (cur - sampleBiased) wE6 POS_SCALE; pure (cur - step)
    storeU64 m MktOff.premiumEwma nextBiased)
  apply sc_bind_le (d1 := 8) (d2 := 16) (by omega) (sc_mulDiv64 _ _ _); intro rawSample
  apply sc_bind0 (sc_loadU64 _ _); intro mmBps
  let sampleMag := if rawSample < mmBps * 100 then rawSample else mmBps * 100
  let sampleBiased := if isPos then PREM_ZERO + sampleMag else PREM_ZERO - sampleMag
  apply sc_bind_le (d1 := 8) (d2 := 8) (by omega) (sc_mulDiv64 _ _ _); intro rawW
  let wE6 := if rawW < MAX_PREM_WEIGHT_E6 then rawW else MAX_PREM_WEIGHT_E6
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure ())); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro curBiased
  let cur := if curBiased == 0 then PREM_ZERO else curBiased
  change SC lo 8 (if sampleBiased >= cur then
      (mulDiv64 (sampleBiased - cur) wE6 POS_SCALE >>= fun step => pure (cur + step) >>= fun nb => storeU64 m MktOff.premiumEwma nb)
    else
      (mulDiv64 (cur - sampleBiased) wE6 POS_SCALE >>= fun step => pure (cur - step) >>= fun nb => storeU64 m MktOff.premiumEwma nb))
  exact sc_ite
    (fun _ => sc_bind_r0 (sc_mulDiv64 _ _ _) fun _ => sc_bind0 (sc_pure _) fun _ => sc_mkt_u64 MktOff.premiumEwma hMAcc hMNW)
    (fun _ => sc_bind_r0 (sc_mulDiv64 _ _ _) fun _ => sc_bind0 (sc_pure _) fun _ => sc_mkt_u64 MktOff.premiumEwma hMAcc hMNW)

private theorem sc_applyExecSpread {lo : Nat} {m fB fS qty ep : Ptr} (cs : Bool)
    (hBAcc : ACC_MEM_LO.toNat ≤ fB.toNat) (hSAcc : ACC_MEM_LO.toNat ≤ fS.toNat)
    (hBNW : fB.toNat + PflOff.size.toNat < 2 ^ 64) (hSNW : fS.toNat + PflOff.size.toNat < 2 ^ 64) :
    SC lo 16 (applyExecSpread m fB fS qty ep cs) := by
  unfold applyExecSpread
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure ())); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro markP
  apply sc_ite (fun _ => sc_le (by omega) (sc_pure ())); intro _
  dsimp only
  have hTail : SC lo 8 (do
      let spread ← mulDiv64Ceil qty (if ep > markP then ep - markP else markP - ep) POS_SCALE
      if spread > 0 then
        if ep > markP then do
          let cL ← loadU64 fB PflOff.capital
          SolanaM.require (decide (cL ≥ spread)) PErr.insufficientFunds
          storeU64 fB PflOff.capital (cL - spread)
          addU64At fS PflOff.capital spread
        else do
          let cS ← loadU64 fS PflOff.capital
          SolanaM.require (decide (cS ≥ spread)) PErr.insufficientFunds
          storeU64 fS PflOff.capital (cS - spread)
          addU64At fB PflOff.capital spread
      else pure ()) :=
    sc_bind_r0 (sc_mulDiv64Ceil _ _ _) fun _ => sc_ite (fun _ =>
      sc_ite
        (fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_req_bind _ _ fun _ =>
          sc_bind0 (sc_pfl_u64 PflOff.capital hBAcc hBNW) fun _ => sc_pfl_add PflOff.capital hSAcc hSNW)
        (fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_req_bind _ _ fun _ =>
          sc_bind0 (sc_pfl_u64 PflOff.capital hSAcc hSNW) fun _ => sc_pfl_add PflOff.capital hBAcc hBNW))
      (fun _ => sc_pure ())
  apply sc_ite _ (fun _ => sc_le (by omega) hTail); intro _
  apply sc_bind0 (sc_loadU64 _ _); intro _
  apply sc_bind_le (d1 := 8) (d2 := 8) (by omega) (sc_mulDiv64 _ _ _); intro _
  apply sc_req_bind _ _; intro _
  exact hTail

private theorem sc_tradeCore {lo : Nat} {dData mData fLData fSData argsPtr : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat)
    (hLAcc : ACC_MEM_LO.toNat ≤ fLData.toNat) (hSAcc : ACC_MEM_LO.toNat ≤ fSData.toNat)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64) (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64) :
    SC lo 1024 (tradeCore dData mData fLData fSData argsPtr) := by
  unfold tradeCore
  apply sc_bind0 (sc_loadU64 _ _); intro mktKeyPtr
  apply sc_bind0 (sc_loadU8 _ _); intro mode
  apply sc_bind0 (sc_loadU8 _ _); intro allowWideClose
  apply sc_bind0 (sc_loadU64 _ _); intro qty
  apply sc_bind0 (sc_loadU64 _ _); intro execPrice
  apply sc_bind0 (sc_loadU64 _ _); intro freshCtx
  apply sc_req_bind _ _; intro _
  apply sc_bind0 (sc_loadU8 _ _); intro status
  apply sc_bind_le (d1 := 40) (d2 := 984) (by omega) sc_getClockSlot; intro curSlot
  apply sc_bind0 (sc_loadU64 _ _); intro mid
  have hLog : SC lo 0 (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    sc_bind0 (sc_loadU64 _ _) fun _ => sc_log64 _ _ _ _ _
  apply sc_ite
  · intro _
    apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_loadU8 _ _); intro _
    apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_checkOracleFresh _ _); intro _
    apply sc_findAllocBind hLAcc hLNW; intro slotL hLtL
    apply sc_findAllocBind hSAcc hSNW; intro slotS hLtS
    apply sc_bind0 (sc_loadU8 _ _); intro sL; apply sc_bind0 (sc_loadU8 _ _); intro sS
    apply sc_req_bind _ _; intro _; apply sc_req_bind _ _; intro _
    apply sc_bind_le (d1 := 56) (d2 := 928) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtL); intro _
    apply sc_bind_le (d1 := 56) (d2 := 872) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtS); intro _
    apply sc_bind_le (d1 := 16) (d2 := 856) (by omega) (sc_applyExecSpread true hLAcc hSAcc hLNW hSNW); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _; apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind0 (sc_checkedAdd64 _ _); intro oiL'; apply sc_bind0 (sc_checkedAdd64 _ _); intro oiS'
    apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_loadU64 _ _); intro markP
    apply sc_bind_le (d1 := 8) (d2 := 848) (by omega) (sc_mulDiv64Ceil _ _ _); intro _
    apply sc_req_bind _ _; intro _
    apply sc_bind_le (d1 := 8) (d2 := 840) (by omega) (sc_postAdlRawAddU64 _ _ _); intro rawAddL
    apply sc_bind_le (d1 := 8) (d2 := 832) (by omega) (sc_postAdlRawAddU64 _ _ _); intro rawAddS
    apply sc_bind0 (sc_checkedAdd64 _ _); intro rL'; apply sc_bind0 (sc_checkedAdd64 _ _); intro rS'
    apply sc_req_bind _ _; intro _
    apply sc_bind0 (sc_loadU64 _ _); intro _
    apply sc_bind_le (d1 := 16) (d2 := 816) (by omega) (sc_computeMarginReq _ _ _); intro fee
    have hAfterFee : SC lo 784 (do
        if sL == SIDE_FLAT then
          storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_LONG
          storeU64 (legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong)
          addU64At mData MktOff.activeLegs 1
        if sS == SIDE_FLAT then
          storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_SHORT
          storeU64 (legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
          addU64At mData MktOff.activeLegs 1
        addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL; addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
        syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
        requirePortfolioIm fLData freshCtx curSlot; requirePortfolioIm fSData freshCtx curSlot
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
      have hRest : SC lo 784 (do
          addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL; addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
          requirePortfolioIm fLData freshCtx curSlot; requirePortfolioIm fSData freshCtx curSlot
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
        sc_bind0 (sc_leg_addU64At hLAcc hLNW hLtL (by decide)) fun _ =>
        sc_bind0 (sc_leg_addU64At hSAcc hSNW hLtS (by decide)) fun _ =>
        sc_bind0 (sc_mkt_u64 MktOff.oiLong hMAcc hMNW) fun _ => sc_bind0 (sc_mkt_u64 MktOff.oiShort hMAcc hMNW) fun _ =>
        sc_bind0 (sc_mkt_u64 MktOff.rawBasisLong hMAcc hMNW) fun _ => sc_bind0 (sc_mkt_u64 MktOff.rawBasisShort hMAcc hMNW) fun _ =>
        sc_bind_le (d1 := 8) (d2 := 776) (by omega) (sc_deriveAdlU64 _ _) fun _ => sc_bind0 (sc_mkt_u64 MktOff.adlLong hMAcc hMNW) fun _ =>
        sc_bind_le (d1 := 8) (d2 := 768) (by omega) (sc_deriveAdlU64 _ _) fun _ => sc_bind0 (sc_mkt_u64 MktOff.adlShort hMAcc hMNW) fun _ =>
        sc_bind_le (d1 := 40) (d2 := 728) (by omega) (sc_syncLegMargins hLAcc hLNW hLtL) fun _ =>
        sc_bind_le (d1 := 40) (d2 := 688) (by omega) (sc_syncLegMargins hSAcc hSNW hLtS) fun _ =>
        sc_bind_le (d1 := 192) (d2 := 496) (by omega) (sc_requirePortfolioIm _ _ _) fun _ =>
        sc_bind_le (d1 := 192) (d2 := 304) (by omega) (sc_requirePortfolioIm _ _ _) fun _ => sc_le (by omega) hLog
      have hAfterL : SC lo 784 (do
          if sS == SIDE_FLAT then
            storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            storeU64 (legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
            addU64At mData MktOff.activeLegs 1
          addU64At (legPtrAt fLData slotL) LegOff.rawBasis rawAddL; addU64At (legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rS')
          syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
          requirePortfolioIm fLData freshCtx curSlot; requirePortfolioIm fSData freshCtx curSlot
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
        sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hSAcc hSNW hLtS (by decide)) fun _ =>
          sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_leg_storeU64 hSAcc hSNW hLtS (by decide)) fun _ =>
          sc_bind0 (sc_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hRest) (fun _ => hRest)
      sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hLAcc hLNW hLtL (by decide)) fun _ =>
        sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_leg_storeU64 hLAcc hLNW hLtL (by decide)) fun _ =>
        sc_bind0 (sc_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hAfterL) (fun _ => hAfterL)
    exact sc_ite (fun _ =>
      sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_req_bind _ _ fun _ =>
      sc_bind0 (sc_pfl_u64 PflOff.capital hLAcc hLNW) fun _ => sc_bind0 (sc_pfl_u64 PflOff.capital hSAcc hSNW) fun _ =>
      sc_bind0 (sc_checkedAdd64 _ _) fun _ =>
      sc_bind_le (d1 := 8) (d2 := 808) (by omega) (sc_creditTradeFee hDAcc hMAcc hDNW hMNW) fun _ =>
      sc_bind_le (d1 := 24) (d2 := 784) (by omega) (sc_updatePremiumEwma hMAcc hMNW) fun _ => hAfterFee) (fun _ => sc_le (by omega) hAfterFee)
  · intro _; apply sc_ite
    · intro _
      apply sc_req_bind _ _; intro _
      apply sc_bind0 (sc_findLegLoop fLData mid 8 0 (by decide)); intro slotL
      apply sc_bind0 (sc_findLegLoop fSData mid 8 0 (by decide)); intro slotS
      apply sc_req_bind _ _; intro hLts
      have ⟨hLtL, hLtS⟩ : slotL.toNat < 8 ∧ slotS.toNat < 8 :=
        ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hLts).1),
         UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hLts).2)⟩
      apply sc_bind0 (sc_requireKeyEq _ _ _); intro _; apply sc_bind0 (sc_requireKeyEq _ _ _); intro _
      apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_req_bind _ _; intro _
      apply sc_bind_le (d1 := 56) (d2 := 928) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtL); intro _
      apply sc_bind_le (d1 := 56) (d2 := 872) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtS); intro _
      apply sc_bind0 (sc_loadU64 _ _); intro oiL; apply sc_bind0 (sc_loadU64 _ _); intro oiS
      apply sc_bind0 (sc_loadU64 _ _); intro rLegL; apply sc_bind0 (sc_loadU64 _ _); intro rLegS
      apply sc_bind0 (sc_loadU64 _ _); intro rMktL; apply sc_bind0 (sc_loadU64 _ _); intro rMktS; apply sc_req_bind _ _; intro _
      have hCaps : ∀ cL cS : UInt64, SC lo 856 (do
          SolanaM.require (qty <= cL && qty <= cS) PErr.invalidParams
          let redL ← proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← proportionalRawRedU64 qty rLegS rMktS oiS
          SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
          let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
          SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
          let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
          storeU64 (legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (legPtrAt fSData slotS) LegOff.rawBasis rLegS'
          if rLegL' == 0 then storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          if rLegS' == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
          applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot else requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun _ _ => by
        apply sc_req_bind _ _; intro _
        apply sc_bind_le (d1 := 8) (d2 := 848) (by omega) (sc_proportionalRawRedU64 _ _ _ _); intro redL
        apply sc_bind_le (d1 := 8) (d2 := 840) (by omega) (sc_proportionalRawRedU64 _ _ _ _); intro redS
        apply sc_req_bind _ _; intro _; apply sc_req_bind _ _; intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.oiLong hMAcc hMNW); intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.oiShort hMAcc hMNW); intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.rawBasisLong hMAcc hMNW); intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.rawBasisShort hMAcc hMNW); intro _
        apply sc_bind_le (d1 := 8) (d2 := 832) (by omega) (sc_deriveAdlU64 _ _); intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.adlLong hMAcc hMNW); intro _
        apply sc_bind_le (d1 := 8) (d2 := 824) (by omega) (sc_deriveAdlU64 _ _); intro _
        apply sc_bind0 (sc_mkt_u64 MktOff.adlShort hMAcc hMNW); intro _
        apply sc_bind0 (sc_leg_storeU64 hLAcc hLNW hLtL (by decide)); intro _
        apply sc_bind0 (sc_leg_storeU64 hSAcc hSNW hLtS (by decide)); intro _
        have hEnd1 : SC lo 824 (do
            syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
            applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
            let markP ← loadU64 mData MktOff.markPrice
            if execPrice != 0 && execPrice != markP then
              if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot else requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
          sc_bind_le (d1 := 40) (d2 := 784) (by omega) (sc_syncLegMargins hLAcc hLNW hLtL) fun _ =>
          sc_bind_le (d1 := 40) (d2 := 744) (by omega) (sc_syncLegMargins hSAcc hSNW hLtS) fun _ =>
          sc_bind_le (d1 := 16) (d2 := 728) (by omega) (sc_applyExecSpread _ hSAcc hLAcc hSNW hLNW) fun _ =>
          sc_bind0 (sc_loadU64 _ _) fun _ =>
          have hFr : SC lo 0 (do freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
            sc_bind0 (sc_freeLegIfEmpty hLAcc hLNW hLtL) fun _ => sc_bind0 (sc_freeLegIfEmpty hSAcc hSNW hLtS) fun _ => hLog
          sc_ite (fun _ => sc_ite (fun _ => sc_le (by omega) (sc_bind_r0 (sc_requirePortfolioIm _ _ _) fun _ => hFr))
            (fun _ => sc_le (by omega) (sc_bind_r0 (sc_requirePortfolioIm _ _ _) fun _ => hFr))) (fun _ => sc_le (by omega) hFr)
        have hAfterRL : SC lo 824 (do
            if rLegS - redS == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
            applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
            let markP ← loadU64 mData MktOff.markPrice
            if execPrice != 0 && execPrice != markP then
              if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot else requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
          sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hSAcc hSNW hLtS (by decide)) fun _ =>
            sc_bind0 (sc_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => hEnd1) (fun _ => hEnd1)
        exact sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hLAcc hLNW hLtL (by decide)) fun _ =>
          sc_bind0 (sc_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => hAfterRL) (fun _ => hAfterRL)
      have hAfterCapL : ∀ cL : UInt64, SC lo 864 (do
          let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
            else do let q ← mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
          SolanaM.require (qty <= cL && qty <= capS) PErr.invalidParams
          let redL ← proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← proportionalRawRedU64 qty rLegS rMktS oiS
          SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
          let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
          SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
          storeU64 mData MktOff.adlLong (← deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← deriveAdlU64 oiS' rMktS')
          let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
          storeU64 (legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (legPtrAt fSData slotS) LegOff.rawBasis rLegS'
          if rLegL' == 0 then storeU8 (legPtrAt fLData slotL) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          if rLegS' == 0 then storeU8 (legPtrAt fSData slotS) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotL curSlot; syncLegMargins mData fSData slotS curSlot
          applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then requirePortfolioIm fSData freshCtx curSlot else requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotL; freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun cL =>
        sc_ite (fun _ => sc_le (by omega) (sc_bind0 (sc_pure _) (hCaps cL)))
          (fun _ => sc_bind_le (d1 := 8) (d2 := 856) (by omega) (sc_mulDiv64Ceil _ _ _) fun _ => sc_bind0 (sc_pure _) (hCaps cL))
      exact sc_ite (fun _ => sc_le (by omega) (sc_bind0 (sc_pure _) hAfterCapL))
        (fun _ => sc_bind_le (d1 := 8) (d2 := 864) (by omega) (sc_mulDiv64Ceil _ _ _) fun _ => sc_bind0 (sc_pure _) hAfterCapL)
    · intro _; apply sc_ite _ (fun _ => sc_le (by omega) (sc_bind0 (sc_fail _) fun _ => hLog))
      intro _; apply sc_req_bind _ _; intro _
      have hOrac2 : SC lo 984 (do
          let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
          let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
          let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
          SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
          let slotSell ← findLegLoop fLData mid 0; SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
          let lpSell := legPtrAt fLData slotSell
          Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
          SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
          let slotBuy ← findOrAllocLegSlot fSData mktKeyPtr mid; let lpBuy := legPtrAt fSData slotBuy
          let sBuy ← loadU8 lpBuy LegOff.side; SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
          let _ ← settleAndRefreshLeg dData mData fLData slotSell curSlot false false
          let _ ← settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
          let rSell ← loadU64 lpSell LegOff.rawBasis; SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
          let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide)
            else do let q ← mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
          SolanaM.require (qty <= capSell) PErr.invalidParams
          let rawXfer ← proportionalRawRedU64 qty rSell rMktSide oiSide
          SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
          let rSell' := rSell - rawXfer
          storeU64 lpSell LegOff.rawBasis rSell'
          if rSell' == 0 then storeU8 lpSell LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
          syncLegMargins mData fLData slotSell curSlot
          if mode == 2 then applyExecSpread mData fSData fLData qty execPrice else applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice
          let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then
            let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee); creditTradeFee dData mData fee
            updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then
            storeU8 lpBuy LegOff.side targetSide
            storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
            addU64At mData MktOff.activeLegs 1
          addU64At lpBuy LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
          requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then
            let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
            if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
          freeLegIfEmpty fLData slotSell
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        apply sc_bind0 (sc_loadU64 _ _); intro oiSide; apply sc_bind0 (sc_loadU64 _ _); intro rMktSide; apply sc_req_bind _ _; intro _
        apply sc_bind0 (sc_findLegLoop fLData mid 8 0 (by decide)); intro slotSell
        apply sc_req_bind _ _; intro hLtSB; have hLtSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtSB)
        apply sc_bind0 (sc_requireKeyEq _ _ _); intro _; apply sc_bind0 (sc_loadU8 _ _); intro _; apply sc_req_bind _ _; intro _
        apply sc_findAllocBind hSAcc hSNW; intro slotBuy hLtBuy
        apply sc_bind0 (sc_loadU8 _ _); intro sBuy; apply sc_req_bind _ _; intro _
        apply sc_bind_le (d1 := 56) (d2 := 928) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtSell); intro _
        apply sc_bind_le (d1 := 56) (d2 := 872) (by omega) (sc_settleAndRefreshLeg false false hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtBuy); intro _
        apply sc_bind0 (sc_loadU64 _ _); intro rSell; apply sc_req_bind _ _; intro _
        have hAfterCapSell : ∀ capSell : UInt64, SC lo 864 (do
            SolanaM.require (qty <= capSell) PErr.invalidParams
            let rawXfer ← proportionalRawRedU64 qty rSell rMktSide oiSide
            SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
            let rSell' := rSell - rawXfer
            storeU64 (legPtrAt fLData slotSell) LegOff.rawBasis rSell'
            if rSell' == 0 then storeU8 (legPtrAt fLData slotSell) LegOff.side SIDE_FLAT; subU64At mData MktOff.activeLegs 1
            syncLegMargins mData fLData slotSell curSlot
            if mode == 2 then applyExecSpread mData fSData fLData qty execPrice else applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
            if fee > 0 then
              let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee); creditTradeFee dData mData fee
              updatePremiumEwma mData qty execPrice markP oiSide fee
            if sBuy == SIDE_FLAT then
              storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
              storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
              addU64At mData MktOff.activeLegs 1
            addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
            requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then
              let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
              if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
            freeLegIfEmpty fLData slotSell
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun _ => by
          apply sc_req_bind _ _; intro _
          apply sc_bind_le (d1 := 8) (d2 := 856) (by omega) (sc_proportionalRawRedU64 _ _ _ _); intro rawXfer
          apply sc_req_bind _ _; intro _
          apply sc_bind0 (sc_leg_storeU64 hLAcc hLNW hLtSell (by decide)); intro _
          have hEnd2 : SC lo 856 (do
              syncLegMargins mData fLData slotSell curSlot
              if mode == 2 then applyExecSpread mData fSData fLData qty execPrice else applyExecSpread mData fLData fSData qty execPrice
              let markP ← loadU64 mData MktOff.markPrice
              let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
              if fee > 0 then
                let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee); creditTradeFee dData mData fee
                updatePremiumEwma mData qty execPrice markP oiSide fee
              if sBuy == SIDE_FLAT then
                storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                addU64At mData MktOff.activeLegs 1
              addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
              requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then
                let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
              freeLegIfEmpty fLData slotSell
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
            apply sc_bind_le (d1 := 40) (d2 := 816) (by omega) (sc_syncLegMargins hLAcc hLNW hLtSell); intro _
            have hAfterSpr : SC lo 800 (do
                let markP ← loadU64 mData MktOff.markPrice
                let fee ← computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
                if fee > 0 then
                  let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee); creditTradeFee dData mData fee
                  updatePremiumEwma mData qty execPrice markP oiSide fee
                if sBuy == SIDE_FLAT then
                  storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                  storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                  addU64At mData MktOff.activeLegs 1
                addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
                requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                freeLegIfEmpty fLData slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
              apply sc_bind0 (sc_loadU64 _ _); intro markP
              apply sc_bind0 (sc_loadU64 _ _); intro _
              apply sc_bind_le (d1 := 16) (d2 := 784) (by omega) (sc_computeMarginReq _ _ _); intro _
              have hAfterBuy : SC lo 432 (do
                  addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
                  requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != markP then
                    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                    if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                  freeLegIfEmpty fLData slotSell
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
                sc_bind0 (sc_leg_addU64At hSAcc hSNW hLtBuy (by decide)) fun _ =>
                sc_bind_le (d1 := 40) (d2 := 392) (by omega) (sc_syncLegMargins hSAcc hSNW hLtBuy) fun _ =>
                sc_bind_le (d1 := 192) (d2 := 200) (by omega) (sc_requirePortfolioIm _ _ _) fun _ =>
                have hFr2 : SC lo 0 (do freeLegIfEmpty fLData slotSell; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
                  sc_bind0 (sc_freeLegIfEmpty hLAcc hLNW hLtSell) fun _ => hLog
                sc_ite (fun _ => sc_ite (fun _ => sc_le (by omega) (sc_bind_r0 (sc_requirePortfolioIm _ _ _) fun _ => hFr2)) (fun _ => sc_le (by omega) hFr2)) (fun _ => sc_le (by omega) hFr2)
              have hFlatBuy : SC lo 432 (do
                  if sBuy == SIDE_FLAT then
                    storeU8 (legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                    storeU64 (legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                    addU64At mData MktOff.activeLegs 1
                  addU64At (legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; syncLegMargins mData fSData slotBuy curSlot
                  requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != markP then
                    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                    if sellerPaid then requirePortfolioIm fLData freshCtx curSlot
                  freeLegIfEmpty fLData slotSell
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
                sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hSAcc hSNW hLtBuy (by decide)) fun _ =>
                  sc_bind0 (sc_loadU64 _ _) fun _ => sc_bind0 (sc_leg_storeU64 hSAcc hSNW hLtBuy (by decide)) fun _ =>
                  sc_bind0 (sc_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hAfterBuy) (fun _ => hAfterBuy)
              exact sc_ite (fun _ => sc_bind0 (sc_loadU64 _ _) fun _ => sc_req_bind _ _ fun _ =>
                sc_bind0 (sc_pfl_u64 PflOff.capital hSAcc hSNW) fun _ =>
                sc_bind_le (d1 := 8) (d2 := 776) (by omega) (sc_creditTradeFee hDAcc hMAcc hDNW hMNW) fun _ =>
                sc_bind_le (d1 := 24) (d2 := 752) (by omega) (sc_updatePremiumEwma hMAcc hMNW) fun _ => sc_le (by omega) hFlatBuy) (fun _ => sc_le (by omega) hFlatBuy)
            exact sc_ite (fun _ => sc_bind_le (d1 := 16) (d2 := 800) (by omega) (sc_applyExecSpread _ hSAcc hLAcc hSNW hLNW) fun _ => hAfterSpr)
              (fun _ => sc_bind_le (d1 := 16) (d2 := 800) (by omega) (sc_applyExecSpread _ hLAcc hSAcc hLNW hSNW) fun _ => hAfterSpr)
          exact sc_ite (fun _ => sc_bind0 (sc_leg_storeU8 hLAcc hLNW hLtSell (by decide)) fun _ =>
            sc_bind0 (sc_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => hEnd2) (fun _ => hEnd2)
        exact sc_ite (fun _ => sc_le (by omega) (sc_bind0 (sc_pure _) hAfterCapSell))
          (fun _ => sc_bind_le (d1 := 8) (d2 := 864) (by omega) (sc_mulDiv64Ceil _ _ _) fun _ => sc_bind0 (sc_pure _) hAfterCapSell)
      exact sc_ite (fun _ => sc_bind0 (sc_checkOracleFresh _ _) fun _ => hOrac2) (fun _ => hOrac2)

private theorem sc_tradeNettedCore {lo : Nat} {dData mData fBData fSData argsPtr : Ptr}
    (hLoHi : lo ≤ STACK_MEM_HI.toNat)
    (hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat)
    (hBAcc : ACC_MEM_LO.toNat ≤ fBData.toNat) (hSAcc : ACC_MEM_LO.toNat ≤ fSData.toNat)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hBNW : fBData.toNat + PflOff.size.toNat < 2 ^ 64) (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64) :
    SC lo 3200 (tradeNettedCore dData mData fBData fSData argsPtr) := by
  unfold tradeNettedCore
  apply sc_bind0 (sc_loadU64 _ _); intro mktKeyPtr; apply sc_bind0 (sc_loadU8 _ _); intro allowWideClose
  apply sc_bind0 (sc_loadU64 _ _); intro qty; apply sc_bind0 (sc_loadU64 _ _); intro execPrice
  apply sc_bind0 (sc_loadU64 _ _); intro freshCtx; apply sc_req_bind _ _; intro _
  apply sc_bind0 (sc_loadU64 _ _); intro mid
  apply sc_bind_le (d1 := 8) (d2 := 3192) (by omega) (sc_legCloseCapU64 _ _ _ _); intro closeB
  apply sc_bind_le (d1 := 8) (d2 := 3184) (by omega) (sc_legCloseCapU64 _ _ _ _); intro closeS
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let rem1 := qty - cBoth
  have hAl40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
  apply sc_le (d1 := ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat + 3144) (by rw [hAl40]; omega)
  apply sc_stackAlloc_bind 40; intro sa hsa; rw [hAl40] at hsa
  apply sc_bind0 (sc_storeU64_below (by have : (0 : UInt64).toNat = 0 := rfl; omega) hLoHi); intro _
  apply sc_bind0 (sc_storeU64_below (by have : (24 : UInt64).toNat = 24 := rfl; omega) hLoHi); intro _
  apply sc_bind0 (sc_storeU64_below (by have : (32 : UInt64).toNat = 32 := rfl; omega) hLoHi); intro _
  have hStep3 : ∀ r2 : UInt64, SC lo 1024 (if r2 > 0 then do storeU64 sa 8 0; storeU64 sa 16 r2; tradeCore dData mData fBData fSData sa else pure ()) := fun _ =>
    sc_ite (fun _ => sc_bind0 (sc_storeU64_below (by have : (8 : UInt64).toNat = 8 := rfl; omega) hLoHi) fun _ =>
      sc_bind0 (sc_storeU64_below (by have : (16 : UInt64).toNat = 16 := rfl; omega) hLoHi) fun _ =>
      sc_tradeCore hDAcc hMAcc hBAcc hSAcc hDNW hMNW hBNW hSNW) (fun _ => sc_le (by omega) (sc_pure ()))
  have hStep2 : SC lo 2120 (do
      let mut rem2 := rem1
      if rem1 > 0 then
        let remS ← legCloseCapU64 mData fSData mid SIDE_LONG; let remB ← legCloseCapU64 mData fBData mid SIDE_SHORT
        if remS > 0 then
          let cHo := if rem1 < remS then rem1 else remS; storeU64 sa 8 2; storeU64 sa 16 cHo; tradeCore dData mData fSData fBData sa; rem2 := rem1 - cHo
        else if remB > 0 then
          let cHo := if rem1 < remB then rem1 else remB; storeU64 sa 8 3; storeU64 sa 16 cHo; tradeCore dData mData fBData fSData sa; rem2 := rem1 - cHo
      if rem2 > 0 then storeU64 sa 8 0; storeU64 sa 16 rem2; tradeCore dData mData fBData fSData sa) :=
    sc_ite (fun _ =>
      sc_bind_le (d1 := 8) (d2 := 2112) (by omega) (sc_legCloseCapU64 _ _ _ _) fun remS =>
      sc_bind_le (d1 := 8) (d2 := 2104) (by omega) (sc_legCloseCapU64 _ _ _ _) fun remB =>
      sc_ite (fun _ => sc_bind0 (sc_storeU64_below (by have : (8 : UInt64).toNat = 8 := rfl; omega) hLoHi) fun _ =>
        sc_bind0 (sc_storeU64_below (by have : (16 : UInt64).toNat = 16 := rfl; omega) hLoHi) fun _ =>
        sc_bind_le (d1 := 1024) (d2 := 1080) (by omega) (sc_tradeCore hDAcc hMAcc hSAcc hBAcc hDNW hMNW hSNW hBNW) fun _ => sc_le (by omega) (hStep3 _))
        (fun _ => sc_ite (fun _ => sc_bind0 (sc_storeU64_below (by have : (8 : UInt64).toNat = 8 := rfl; omega) hLoHi) fun _ =>
          sc_bind0 (sc_storeU64_below (by have : (16 : UInt64).toNat = 16 := rfl; omega) hLoHi) fun _ =>
          sc_bind_le (d1 := 1024) (d2 := 1080) (by omega) (sc_tradeCore hDAcc hMAcc hBAcc hSAcc hDNW hMNW hBNW hSNW) fun _ => sc_le (by omega) (hStep3 _))
          (fun _ => sc_le (by omega) (hStep3 rem1)))) (fun _ => sc_le (by omega) (hStep3 rem1))
  exact sc_ite (fun _ =>
    sc_bind0 (sc_storeU64_below (by have : (8 : UInt64).toNat = 8 := rfl; omega) hLoHi) fun _ =>
    sc_bind0 (sc_storeU8_below (by have : (9 : UInt64).toNat = 9 := rfl; omega) hLoHi) fun _ =>
    sc_bind0 (sc_storeU64_below (by have : (16 : UInt64).toNat = 16 := rfl; omega) hLoHi) fun _ =>
    sc_bind_le (d1 := 1024) (d2 := 2120) (by omega) (sc_tradeCore hDAcc hMAcc hSAcc hBAcc hDNW hMNW hSNW hBNW) fun _ => hStep2)
    (fun _ => sc_le (by omega) hStep2)

private theorem checkDistinctMarketIdLoop_pure (arr mid : Ptr) (rem : Nat) (j cnt : UInt64) (hrem : cnt.toNat - j.toNat = rem)
    {s s' : SvmState} (h : Program.checkDistinctMarketIdLoop arr mid j cnt s = .ok () s') : s' = s := by
  induction rem generalizing j s with
  | zero =>
    have hge : ¬ (j < cnt) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    unfold Program.checkDistinctMarketIdLoop at h; simp only [hge, ↓reduceDIte] at h; cases h; rfl
  | succ k ih =>
    have hlt : j < cnt := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold Program.checkDistinctMarketIdLoop at h; simp only [hlt, ↓reduceDIte] at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
    obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [(UserSecurity.require_ok_elim h3).2] at k3
    have h1' := u64_add_toNat_noWrap (a := j) (b := 1) (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact ih (j + 1) (by rw [h1']; have : (1 : UInt64).toNat = 1 := rfl; omega) k3

private theorem validateMatcherHeader_pure {mc reqSeq : Ptr} {s s' : SvmState}
    (h : Program.validateMatcherHeader mc reqSeq s = .ok () s') : s' = s := by
  unfold Program.validateMatcherHeader at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU32_ok_pure h1).2] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU32_ok_pure h2).2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [(UserSecurity.loadU64_ok_pure h3).2] at k3
  exact (UserSecurity.require_ok_elim k3).2

private theorem validateMatcherLeg_pure {p mq lp : Ptr} {tib : UInt8} {r : UInt64 × UInt64} {s s' : SvmState}
    (h : Program.validateMatcherLeg p mq lp tib s = .ok r s') : s' = s := by
  unfold Program.validateMatcherLeg at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [(UserSecurity.require_ok_elim h3).2] at k3
  rcases ite_ok_elim k3 with ⟨_, hT⟩ | ⟨_, hF⟩
  · rcases ite_ok_elim hT with ⟨_, hA⟩ | ⟨_, hB⟩
    · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim hA; rw [(UserSecurity.require_ok_elim h4).2] at k4; cases k4; rfl
    · obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim hB; rw [(UserSecurity.require_ok_elim h4).2] at k4; cases k4; rfl
  · cases hF; rfl

private theorem prepMatcherOffersLoop_mem
    {n : UInt64} {dex mktArr reqBuf ctxBuf k : Ptr} {s0 : SvmState}
    (hAllLo : ∀ a, UserSecurity.AccInTx n dex s0 a → ACC_MEM_LO.toNat ≤ a.toNat)
    (hWf0 : ∀ a, UserSecurity.AccInTx n dex s0 a → s0.mem a = ABI.nonDupMarker →
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hkLe : k.toNat ≤ MAX_LEGS.toNat) (h6k : 6 + k.toNat ≤ n.toNat)
    (hCtxReq : ctxBuf.toNat + 56 ≤ reqBuf.toNat) (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) (hiLe : i.toNat ≤ k.toNat)
    (curMkt afterMkts : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (hReach : UserSecurity.CursorReachableN dex s0 (6 + i.toNat) curMkt)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr) (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCall : Program.prepMatcherOffersLoop curMkt ctxBuf i s = .ok afterMkts s') :
    ∃ (mkts : List AccountView),
      mkts.length = k.toNat - i.toNat ∧
      s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat ctxBuf 56 x → s'.mem x = s.mem x) ∧
      s'.mem reqBuf = s.mem reqBuf ∧
      UserSecurity.CursorReachableN dex s0 (6 + k.toNat) afterMkts ∧
      (∀ l, l < i.toNat → s'.readU64 (mktArr + UInt64.ofNat l * 8) = s.readU64 (mktArr + UInt64.ofNat l * 8)) ∧
      (∀ (l : Nat) (hl : l < mkts.length), s'.readU64 (mktArr + UInt64.ofNat (i.toNat + l) * 8) = mkts[l]'hl) ∧
      (∀ m ∈ mkts, UserSecurity.AccInTx n dex s0 m ∧ s0.mem m = ABI.nonDupMarker ∧
        s0.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ s0.readU32 (AccountView.dataPtr m) = MAGIC_MARKET) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  induction rem generalizing i curMkt s with
  | zero =>
    have hge : ¬ (i < MAX_LEGS) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    unfold Program.prepMatcherOffersLoop at hCall; simp only [hge, ↓reduceDIte] at hCall; cases hCall
    have hikEq : i.toNat = k.toNat := by have : MAX_LEGS.toNat = 8 := rfl; omega
    exact ⟨[], by simp; omega, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, hikEq ▸ hReach, fun _ _ => rfl, (fun _ hl => by cases hl), (fun _ hm => by cases hm)⟩
  | succ r ih =>
    have hlt8 : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold Program.prepMatcherOffersLoop at hCall; simp only [hlt8, ↓reduceDIte] at hCall
    obtain ⟨kL, s1, h1, k1⟩ := bind_ok_elim hCall; have ⟨hkL, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k1
    rw [hCtx40] at hkL; rw [hkL] at k1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte] at k1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha1).2] at ka1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(UserSecurity.loadU64_ok_pure ha2).2] at ka2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [(UserSecurity.loadU64_ok_pure ha3).2] at ka3
      obtain ⟨maL, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hmaL, hsa4⟩ := UserSecurity.loadU64_ok_pure ha4; rw [hsa4] at ka4; rw [hCtx24] at hmaL; rw [hmaL] at ka4
      obtain ⟨rbL, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hrbL, hsa5⟩ := UserSecurity.loadU64_ok_pure ha5; rw [hsa5] at ka5; rw [hCtx32] at hrbL; rw [hrbL] at ka5
      obtain ⟨b0, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hb0, hsa6⟩ : b0 = s.mem curMkt ∧ a6 = s := by unfold rawLoadU8 at ha6; cases ha6; exact ⟨rfl, rfl⟩
      rw [hsa6] at ka6
      obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hndB, hsa7⟩ := UserSecurity.require_ok_elim ha7; rw [hsa7] at ka7
      have hndS : s.mem curMkt = ABI.nonDupMarker := by rw [← hb0]; exact beq_iff_eq.mp hndB
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; rw [UserSecurity.requireWritable_ok_pure ha8] at ka8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, _, hMLenS, hMMagS⟩ := UserSecurity.checkOwnedMagic_ok_pure ha9; rw [hsa9] at ka9
      obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [(requireKeyEq_ok ha10).1] at ka10
      obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; rw [(UserSecurity.loadU64_ok_pure ha11).2] at ka11
      obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; rw [checkDistinctMarketIdLoop_pure _ _ i.toNat 0 i (by have : (0 : UInt64).toNat = 0 := rfl; omega) ha12] at ka12
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka12
      have hi8N : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul]; have : (8 : UInt64).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
      have hMaI := u64_add_toNat_noWrap (a := mktArr) (b := i * 8) (by rw [hi8N]; have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hB1Eq : b1 = s.writeU64 (mktArr + i * 8) curMkt := by unfold storeU64 rawStoreU64 at hb1; cases hb1; rfl
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [(UserSecurity.loadU8_ok_pure hb2).2] at kb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; rw [(UserSecurity.loadU8_ok_pure hb3).2] at kb3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; rw [(UserSecurity.loadU64_ok_pure hb4).2] at kb4
      obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; rw [(UserSecurity.loadU64_ok_pure hb5).2] at kb5
      obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; rw [(UserSecurity.require_ok_elim hb6).2] at kb6
      obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; rw [(UserSecurity.loadU64_ok_pure hb7).2] at kb7
      obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; rw [(UserSecurity.loadU64_ok_pure hb8).2] at kb8
      obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; rw [(UserSecurity.loadU64_ok_pure hb9).2] at kb9
      obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; rw [(UserSecurity.loadU64_ok_pure hb10).2] at kb10
      let rOff := reqBuf + 32 + i * 48
      have hROffN : rOff.toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        dsimp only [rOff]
        have h32 := u64_add_toNat_noWrap (a := reqBuf) (b := 32) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul]; have : (48 : UInt64).toNat = 48 := rfl; rw [this, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
        have hAdd := u64_add_toNat_noWrap (a := reqBuf + 32) (b := i * 48) (by rw [h32, hi48]; have : (32 : UInt64).toNat = 32 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
        rw [hAdd, h32, hi48]; rfl
      have hW8 : ∀ (off : UInt64) (v : UInt8) (u1 u2 : SvmState), off.toNat < 48 → storeU8 rOff off v u1 = .ok () u2 →
          u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧ (∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → u2.mem x = u1.mem x) := fun off v u1 u2 hO hu => by
        unfold storeU8 rawStoreU8 at hu; cases hu
        have hbo := u64_add_toNat_noWrap (a := rOff) (b := off) (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hW64 : ∀ (off v : UInt64) (u1 u2 : SvmState), off.toNat + 8 ≤ 48 → storeU64 rOff off v u1 = .ok () u2 →
          u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧ (∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → u2.mem x = u1.mem x) := fun off v u1 u2 hO hu => by
        unfold storeU64 rawStoreU64 at hu; cases hu
        have hbo := u64_add_toNat_noWrap (a := rOff) (b := off) (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact ⟨rfl, rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun ⟨h1, h2⟩ => by omega⟩
      obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb10; have ⟨cp1, sp1, m1⟩ := hW8 0 _ _ _ (by decide) hc1
      obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨cp2, sp2, m2⟩ := hW8 1 _ _ _ (by decide) hc2
      obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨cp3, sp3, m3⟩ := hW8 2 _ _ _ (by decide) hc3
      obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨cp4, sp4, m4⟩ := hW64 8 _ _ _ (by decide) hc4
      obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨cp5, sp5, m5⟩ := hW64 16 _ _ _ (by decide) hc5
      obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have ⟨cp6, sp6, m6⟩ := hW64 24 _ _ _ (by decide) hc6
      obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; rw [(UserSecurity.loadU64_ok_pure hc7).2] at kc7
      obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨cp8, sp8, m8⟩ := hW64 32 _ _ _ (by decide) hc8
      obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc8; rw [(UserSecurity.loadU64_ok_pure hc9).2] at kc9
      obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have ⟨cp10, sp10, m10⟩ := hW64 40 _ _ _ (by decide) hc10
      obtain ⟨nxt, c11, hc11, kc11⟩ := bind_ok_elim kc10; have hc11Eq := UserSecurity.nextCursor_ok_pure hc11; rw [hc11Eq] at hc11 kc11
      have hM10 : ∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → c10.mem x = b1.mem x := fun x hx =>
        (m10 x hx).trans ((m8 x hx).trans ((m6 x hx).trans ((m5 x hx).trans ((m4 x hx).trans ((m3 x hx).trans ((m2 x hx).trans (m1 x hx)))))))
      have hCpi10 : c10.cpiHandler = s.cpiHandler := by rw [cp10, cp8, cp6, cp5, cp4, cp3, cp2, cp1, hB1Eq]; rfl
      have hSp10 : c10.stackSp = s.stackSp := by rw [sp10, sp8, sp6, sp5, sp4, sp3, sp2, sp1, hB1Eq]; rfl
      have hStepAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → c10.mem x = s.mem x := fun x hx =>
        (hM10 x (Or.inr (by have : MAX_LEGS.toNat = 8 := rfl; omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨_, h2⟩ => by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hStepCtx : ∀ x, inSpanNat ctxBuf 56 x → c10.mem x = s.mem x := fun x hx =>
        (hM10 x (Or.inl (by unfold inSpanNat at hx; omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨h1, _⟩ => by unfold inSpanNat at hx; omega)
      have hCtxRd : ∀ off : UInt64, off.toNat + 8 ≤ 56 → c10.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hO => by
        have hbo := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hStepCtx x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hCurIn : UserSecurity.AccInTx n dex s0 curMkt := ⟨6 + i.toNat, by omega, hReach⟩
      have hCurLo := hAllLo curMkt hCurIn
      have hnd0 : s0.mem curMkt = ABI.nonDupMarker := (hAccEq curMkt hCurLo).symm.trans hndS
      have ⟨_, hCurHi⟩ := hWf0 curMkt hCurIn hnd0
      have h80 := u64_add_toNat_noWrap (a := curMkt) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hCurLen0 : s0.readU64 (curMkt + ABI.accDataLenOffset) = MktOff.size := by
        have hEq := readU64_eq_of_memEqRange (s1 := s) (s2 := s0) (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          fun x hx => hAccEq x (by unfold inSpan at hx; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        exact hEq.symm.trans hMLenS
      have hCurDp := ChainLift.dataPtr_toNat (a := curMkt) (by omega)
      have hCurMag0 : s0.readU32 (AccountView.dataPtr curMkt) = MAGIC_MARKET := by
        have hEq := readU32_eq_of_memEqRange (s1 := s) (s2 := s0) (by rw [hCurDp]; rw [hCurLen0] at hCurHi; have : MktOff.size.toNat = 416 := rfl; omega)
          fun x hx => hAccEq x (by unfold inSpan at hx; rw [hCurDp] at hx; omega)
        exact hEq.symm.trans hMMagS
      have hNC0 : AccountView.nextCursor curMkt s0 = .ok nxt s0 := by
        have hDup10 : c10.mem curMkt = ABI.nonDupMarker := (hStepAcc curMkt hCurLo).trans hndS
        have hLen10 : c10.readU64 (curMkt + ABI.accDataLenOffset) = s0.readU64 (curMkt + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
            (hStepAcc x (by unfold inSpan at hx; rw [h80] at hx; omega)).trans (hAccEq x (by unfold inSpan at hx; rw [h80] at hx; omega))
        have hCondC : (c10.readU8 curMkt == ABI.nonDupMarker) = true := by simp [SvmState.readU8, hDup10]
        have hCond0 : (s0.readU8 curMkt == ABI.nonDupMarker) = true := by simp [SvmState.readU8, hnd0]
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hc11 ⊢
        simp only [Bind.bind, SolanaM.bind, Pure.pure, hCondC, hCond0, ↓reduceIte, hLen10] at hc11 ⊢
        cases hc11; rfl
      have h1N : (i + 1).toNat = i.toNat + 1 := by
        rw [u64_add_toNat_noWrap (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
      have hStepReq : c10.mem reqBuf = s.mem reqBuf :=
        (hM10 reqBuf (Or.inl (by omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ reqBuf _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨h1, _⟩ => by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hReachNxt : UserSecurity.CursorReachableN dex s0 (6 + (i + 1).toNat) nxt := by
        rw [h1N, show 6 + (i.toNat + 1) = (6 + i.toNat) + 1 by omega]; exact .next hReach hNC0
      obtain ⟨rest, hRLen, hRCpi, hRSp, hRAcc, hRCtx, hRReq, hRAfter, hROld, hRNew, hRMem⟩ :=
        ih (i + 1) (by omega) (by omega) nxt c10 (fun x hx => (hStepAcc x hx).trans (hAccEq x hx)) hReachNxt
          ((hCtxRd 24 (by decide)).trans hCtx24) ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40) kc11
      have hB1ReadI : b1.readU64 (mktArr + i * 8) = curMkt := by
        rw [hB1Eq]; exact SvmState.readU64_writeU64_same s (mktArr + i * 8) curMkt
      have hC10ReadI : c10.readU64 (mktArr + i * 8) = curMkt :=
        (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          hM10 x (Or.inr (by unfold inSpan at hx; have : MAX_LEGS.toNat = 8 := rfl; omega))).trans hB1ReadI
      have hC10ReadLt : ∀ l, l < i.toNat → c10.readU64 (mktArr + UInt64.ofNat l * 8) = s.readU64 (mktArr + UInt64.ofNat l * 8) := fun l hl => by
        have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          have h8N : (8 : UInt64).toNat = 8 := rfl
          rw [UInt64.toNat_mul, hlN, h8N]; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        have hMl := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          (hM10 x (Or.inr (by unfold inSpan at hx; have : MAX_LEGS.toNat = 8 := rfl; omega))).trans <| by
            rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega)
              (fun ⟨h1, _⟩ => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      refine ⟨curMkt :: rest, by simp only [List.length_cons, hRLen]; omega, hRCpi.trans hCpi10, hRSp.trans hSp10,
        fun x hx => (hRAcc x hx).trans (hStepAcc x hx), fun x hx => (hRCtx x hx).trans (hStepCtx x hx),
        hRReq.trans hStepReq, hRAfter,
        fun l hl => (hROld l (by omega)).trans (hC10ReadLt l hl), fun l hl => ?_, fun m hm => ?_⟩
      · cases l with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          have hEqI : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
          have hStep := hROld i.toNat (by omega)
          rw [hEqI] at hStep ⊢; exact hStep.trans hC10ReadI
        | succ l' =>
          simp only [List.getElem_cons_succ]
          have hIdx : i.toNat + (l' + 1) = (i + 1).toNat + l' := by omega
          rw [hIdx]; exact hRNew l' (by simp only [List.length_cons] at hl; omega)
      · rcases List.mem_cons.mp hm with rfl | hInR
        · exact ⟨hCurIn, hnd0, hCurLen0, hCurMag0⟩
        · exact hRMem m hInR
    · simp only [hik, ↓reduceIte] at k1; cases k1
      have hikEq : i.toNat = k.toNat := by have : ¬ (i.toNat < k.toNat) := fun h => hik (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨[], by simp; omega,
        rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, hikEq ▸ hReach, fun _ _ => rfl, (fun _ hl => by cases hl), (fun _ hm => by cases hm)⟩

private theorem settleMatcherOffersLoop_mem
    {dData takerData lpData ctxBuf mktArr argsBuf k : Ptr} {mkts : List AccountView}
    {R : UInt64 → Prop}
    (hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hTAcc : ACC_MEM_LO.toNat ≤ takerData.toNat) (hLAcc : ACC_MEM_LO.toNat ≤ lpData.toNat)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hTNW : takerData.toNat + PflOff.size.toNat < 2 ^ 64) (hLNW : lpData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hT : ∀ x, PflMutSpan takerData x → R x) (hL : ∀ x, PflMutSpan lpData x → R x)
    (hMktsOk : ∀ m ∈ mkts, ACC_MEM_LO.toNat ≤ (AccountView.dataPtr m).toNat ∧
      (AccountView.dataPtr m).toNat + MktOff.size.toNat < 2 ^ 64 ∧ ∀ x, MktMutSpan (AccountView.dataPtr m) x → R x)
    (hkLe : k.toNat ≤ MAX_LEGS.toNat) (hLen : mkts.length = k.toNat)
    (hArgsCtx : argsBuf.toNat + 40 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem)
    (s s' : SvmState)
    (hSpLo : rem * 3200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hCtx8 : s.readU64 (ctxBuf + 8) = mktArr) (hCtx24 : s.readU64 (ctxBuf + 24) = k)
    (hCtx32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hArr : ∀ (l : Nat) (hl : l < k.toNat), s.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl))
    (hCall : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  induction rem generalizing i s with
  | zero =>
    have hge : ¬ (i < MAX_LEGS) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    unfold Program.settleMatcherOffersLoop at hCall; simp only [hge, ↓reduceDIte] at hCall; cases hCall; exact fun _ _ _ => rfl
  | succ r ih =>
    have hlt8 : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold Program.settleMatcherOffersLoop at hCall; simp only [hlt8, ↓reduceDIte] at hCall
    obtain ⟨kL, s1, h1, k1⟩ := bind_ok_elim hCall; have ⟨hkL, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k1
    rw [hCtx24] at hkL; rw [hkL] at k1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte] at k1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha1).2] at ka1
      obtain ⟨maL, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hmaL, hsa2⟩ := UserSecurity.loadU64_ok_pure ha2; rw [hsa2] at ka2; rw [hCtx8] at hmaL; rw [hmaL] at ka2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [(UserSecurity.loadU64_ok_pure ha3).2] at ka3
      obtain ⟨abL, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨habL, hsa4⟩ := UserSecurity.loadU64_ok_pure ha4; rw [hsa4] at ka4; rw [hCtx32] at habL; rw [habL] at ka4
      obtain ⟨mkt, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hmkt, hsa5⟩ := UserSecurity.loadU64_ok_pure ha5; rw [hsa5] at ka5
      have hMktIn : mkt ∈ mkts := by
        have hEqI : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
        have hAi := hArr i.toNat hikN; rw [hEqI] at hAi; rw [hmkt, hAi]; exact List.getElem_mem ..
      have ⟨hMAcc, hMNW, hMR⟩ := hMktsOk mkt hMktIn
      obtain ⟨mode, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [(UserSecurity.loadU8_ok_pure ha6).2] at ka6
      obtain ⟨tl, a7, ha7, ka7⟩ := bind_ok_elim ka6; rw [(UserSecurity.loadU8_ok_pure ha7).2] at ka7
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; rw [(UserSecurity.loadU64_ok_pure ha8).2] at ka8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; rw [(UserSecurity.loadU64_ok_pure ha9).2] at ka9
      obtain ⟨⟨ep, fq⟩, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [validateMatcherLeg_pure ha10] at ka10
      -- 5 stores into `argsBuf[0..32]` (`< ctxBuf`)
      have hAbW64 : ∀ (off v : UInt64) (u1 u2 : SvmState), off.toNat + 8 ≤ 40 → storeU64 argsBuf off v u1 = .ok () u2 →
          u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun off v u1 u2 hO hu => by
        unfold storeU64 rawStoreU64 at hu; cases hu
        have hbo := u64_add_toNat_noWrap (a := argsBuf) (b := off) (by omega)
        exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) (fun ⟨_, h2⟩ => by omega)⟩
      have hAbW8 : ∀ (off : UInt64) (v : UInt8) (u1 u2 : SvmState), off.toNat < 40 → storeU8 argsBuf off v u1 = .ok () u2 →
          u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun off v u1 u2 hO hu => by
        unfold storeU8 rawStoreU8 at hu; cases hu
        have hbo := u64_add_toNat_noWrap (a := argsBuf) (b := off) (by omega)
        exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨sp1, mb1⟩ := hAbW64 0 _ _ _ (by decide) hb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨sp2, mb2⟩ := hAbW64 8 _ _ _ (by decide) hb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨sp3, mb3⟩ := hAbW8 9 _ _ _ (by decide) hb3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨sp4, mb4⟩ := hAbW64 16 _ _ _ (by decide) hb4
      obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨sp5, mb5⟩ := hAbW64 24 _ _ _ (by decide) hb5
      have hSp5 : b5.stackSp = s.stackSp := by rw [sp5, sp4, sp3, sp2, sp1]
      have hMb5 : ∀ x, ctxBuf.toNat ≤ x.toNat → b5.mem x = s.mem x := fun x hx =>
        (mb5 x hx).trans ((mb4 x hx).trans ((mb3 x hx).trans ((mb2 x hx).trans (mb1 x hx))))
      have hLAcc' : ACC_MEM_LO.toNat ≤ (if tl != 0 then takerData else lpData).toNat := by split <;> assumption
      have hSAcc' : ACC_MEM_LO.toNat ≤ (if tl != 0 then lpData else takerData).toNat := by split <;> assumption
      have hLNW' : (if tl != 0 then takerData else lpData).toNat + PflOff.size.toNat < 2 ^ 64 := by split <;> assumption
      have hSNW' : (if tl != 0 then lpData else takerData).toNat + PflOff.size.toNat < 2 ^ 64 := by split <;> assumption
      have hPL' : ∀ x, PflMutSpan (if tl != 0 then takerData else lpData) x → R x := by split <;> assumption
      have hPS' : ∀ x, PflMutSpan (if tl != 0 then lpData else takerData) x → R x := by split <;> assumption
      obtain ⟨b6, hSp6Le, hSp6Dr, hStk6, hMem6, kb6⟩ : ∃ b6 : SvmState,
          b6.stackSp.toNat ≤ b5.stackSp.toNat ∧ b5.stackSp.toNat ≤ b6.stackSp.toNat + 3200 ∧
          (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → b6.mem x = b5.mem x) ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → b6.mem x = b5.mem x) ∧
          Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) b6 = .ok () s' := by
        rcases ite_ok_elim kb5 with ⟨_, hM4⟩ | ⟨_, hNM4⟩
        · obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim hM4
          have ⟨le, dr, hStk⟩ := sc_tradeNettedCore (lo := ctxBuf.toNat) (by omega) hDAcc hMAcc hLAcc' hSAcc' hDNW hMNW hLNW' hSNW'
            b5 () b6 (by rw [hSp5]; omega) (by rw [hSp5]; exact hSpHi) (by omega) hb6
          have ⟨_, _, _, hMem⟩ := ms_tradeNettedCore (R := R) (Nat.le_of_lt hDNW) (Nat.le_of_lt hMNW) hLNW' hSNW' hD hMR hPL' hPS'
            b5 () b6 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hb6
          exact ⟨b6, le, dr, hStk, hMem, kb6⟩
        · obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim hNM4
          have ⟨le, dr, hStk⟩ := sc_tradeCore (lo := ctxBuf.toNat) hDAcc hMAcc hLAcc' hSAcc' hDNW hMNW hLNW' hSNW'
            b5 () b6 (by rw [hSp5]; omega) (by rw [hSp5]; exact hSpHi) (by omega) hb6
          have ⟨_, _, _, hMem⟩ := ms_tradeCore (R := R) (Nat.le_of_lt hDNW) (Nat.le_of_lt hMNW) hLNW' hSNW' hD hMR hPL' hPS'
            b5 () b6 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hb6
          exact ⟨b6, le, by omega, hStk, hMem, kb6⟩
      have hStkEq : ∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → b6.mem x = s.mem x := fun x h1 h2 =>
        (hStk6 x h1 h2).trans (hMb5 x h1)
      have hCtxRd6 : ∀ off : UInt64, off.toNat + 8 ≤ 40 → b6.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hO => by
        have hbo := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hStkEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hArr6 : ∀ (l : Nat) (hl : l < k.toNat), b6.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl) := fun l hl => by
        have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          have h8N : (8 : UInt64).toNat = 8 := rfl
          rw [UInt64.toNat_mul, hlN, h8N]; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        have hMl := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          hStkEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)).trans (hArr l hl)
      have h1N := u64_add_toNat_noWrap (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hRemN : MAX_LEGS.toNat - (i + 1).toNat = r := by rw [h1N]; have : (1 : UInt64).toNat = 1 := rfl; omega
      have hSp6Lo : r * 3200 ≤ b6.stackSp.toNat := by
        rw [hSp5] at hSp6Dr
        have hMul : r * 3200 + 3200 ≤ b6.stackSp.toNat + 3200 := by
          rw [← Nat.succ_mul]; exact Nat.le_trans hSpLo hSp6Dr
        exact Nat.le_of_add_le_add_right hMul
      have hSp6Hi : b6.stackSp.toNat ≤ ctxBuf.toNat := by rw [hSp5] at hSp6Le; exact Nat.le_trans hSp6Le hSpHi
      have hRest := ih (i + 1) hRemN b6 hSp6Lo hSp6Hi
        ((hCtxRd6 8 (by decide)).trans hCtx8) ((hCtxRd6 24 (by decide)).trans hCtx24) ((hCtxRd6 32 (by decide)).trans hCtx32) hArr6 kb6
      exact fun x hx hNR => (hRest x hx hNR).trans ((hMem6 x hx hNR).trans (hMb5 x (by omega)))
    · simp only [hik, ↓reduceIte] at k1; cases k1; exact fun _ _ _ => rfl

private theorem stackAlloc_ok {n : UInt64} {p : Ptr} {s s' : SvmState}
    (h : stackAlloc n s = .ok p s') :
    p = s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧
    s'.stackSp = p ∧ s'.mem = s.mem ∧ s'.cpiHandler = s.cpiHandler := by
  unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Post-CPI settle tail of Op 23 (`validateMatcherHeader` + `freshCtx`/`argsBuf`/`ctxBuf` + `settleMatcherOffersLoop`). -/
private theorem op23_postCpi_mem {R : UInt64 → Prop}
    {dData takerData lpData mcData ctxBuf mktArr ixPtr pid afterMkts k n reqSeq : Ptr}
    {mkts : List AccountView} {sCpi s' : SvmState}
    (hCtxMkt : ctxBuf.toNat + 56 ≤ mktArr.toNat) (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : 25680 ≤ sCpi.stackSp.toNat) (hSpLe : sCpi.stackSp.toNat ≤ ctxBuf.toNat)
    (hkLe : k.toNat ≤ MAX_LEGS.toNat) (hLen : mkts.length = k.toNat)
    (hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hTAcc : ACC_MEM_LO.toNat ≤ takerData.toNat)
    (hLAcc : ACC_MEM_LO.toNat ≤ lpData.toNat)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hTNW : takerData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hLNW : lpData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hT : ∀ x, PflMutSpan takerData x → R x)
    (hL : ∀ x, PflMutSpan lpData x → R x)
    (hMktsOk : ∀ m ∈ mkts, ACC_MEM_LO.toNat ≤ (AccountView.dataPtr m).toNat ∧
      (AccountView.dataPtr m).toNat + MktOff.size.toNat < 2 ^ 64 ∧
      ∀ x, MktMutSpan (AccountView.dataPtr m) x → R x)
    (hArr : ∀ (l : Nat) (hl : l < k.toNat), sCpi.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl))
    (hCall : (do
      validateMatcherHeader mcData reqSeq
      let trailCnt := if n > 6 + k then n - (6 + k) else 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k; storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 mcData; storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
      settleMatcherOffersLoop dData takerData lpData ctxBuf 0) sCpi = .ok () s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = sCpi.mem x := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hAlign40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have h0N : (0 : UInt64).toNat = 0 := rfl; have h8N : (8 : UInt64).toNat = 8 := rfl
  have h16N : (16 : UInt64).toNat = 16 := rfl; have h24N : (24 : UInt64).toNat = 24 := rfl
  have h32N : (32 : UInt64).toNat = 32 := rfl; have h40N : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨_, v1, hv1, kv1⟩ := bind_ok_elim hCall; rw [validateMatcherHeader_pure hv1] at kv1
  obtain ⟨freshCtx, f0, hf0, kf0⟩ := bind_ok_elim kv1
  have ⟨hfreshCtx, hf0Sp, hf0Mem, _⟩ := stackAlloc_ok hf0
  rw [hAlign40] at hfreshCtx
  have hFreshN : freshCtx.toNat = sCpi.stackSp.toNat - 40 := by rw [hfreshCtx]; exact u64_sub_toNat_noWrap (by omega)
  have hStBelowMkt : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ mktArr.toNat →
      storeU64 base off v u1 = .ok () u2 →
      u2.stackSp = u1.stackSp ∧ (∀ x, mktArr.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧ u2 = u1.writeU64 (base + off) v := fun base off v u1 u2 hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu
    have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨_, h2⟩ => by omega, rfl⟩
  obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim kf0; have ⟨fsp1, fm1, _⟩ := hStBelowMkt freshCtx 0 _ _ _ (by omega) hf1
  obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨fsp2, fm2, _⟩ := hStBelowMkt freshCtx 8 _ _ _ (by omega) hf2
  obtain ⟨_, f3, hf3, kf3⟩ := bind_ok_elim kf2; have ⟨fsp3, fm3, _⟩ := hStBelowMkt freshCtx 16 _ _ _ (by omega) hf3
  obtain ⟨_, f4, hf4, kf4⟩ := bind_ok_elim kf3; have ⟨fsp4, fm4, _⟩ := hStBelowMkt freshCtx 24 _ _ _ (by omega) hf4
  obtain ⟨_, f5, hf5, kf5⟩ := bind_ok_elim kf4; have ⟨fsp5, fm5, _⟩ := hStBelowMkt freshCtx 32 _ _ _ (by omega) hf5
  obtain ⟨argsBuf, g0, hg0, kg0⟩ := bind_ok_elim kf5
  have ⟨hargsBuf, hg0Sp, hg0Mem, _⟩ := stackAlloc_ok hg0
  have hF5Sp : f5.stackSp = freshCtx := by rw [fsp5, fsp4, fsp3, fsp2, fsp1, hf0Sp]
  rw [hAlign40, hF5Sp] at hargsBuf
  have hArgsN : argsBuf.toNat = freshCtx.toNat - 40 := by rw [hargsBuf]; exact u64_sub_toNat_noWrap (by omega)
  obtain ⟨_, g1, hg1, kg1⟩ := bind_ok_elim kg0; have ⟨gsp1, gm1, _⟩ := hStBelowMkt argsBuf 32 _ _ _ (by omega) hg1
  obtain ⟨_, w1, hw1, kw1⟩ := bind_ok_elim kg1; have ⟨wsp1, wm1, _⟩ := hStBelowMkt ctxBuf 0 _ _ _ (by omega) hw1
  obtain ⟨_, w2, hw2, kw2⟩ := bind_ok_elim kw1; have ⟨wsp2, wm2, weq2⟩ := hStBelowMkt ctxBuf 8 _ _ _ (by omega) hw2
  obtain ⟨_, w3, hw3, kw3⟩ := bind_ok_elim kw2; have ⟨wsp3, wm3, weq3⟩ := hStBelowMkt ctxBuf 16 _ _ _ (by omega) hw3
  obtain ⟨_, w4, hw4, kw4⟩ := bind_ok_elim kw3; have ⟨wsp4, wm4, weq4⟩ := hStBelowMkt ctxBuf 24 _ _ _ (by omega) hw4
  obtain ⟨_, w5, hw5, kw5⟩ := bind_ok_elim kw4; have ⟨wsp5, wm5, weq5⟩ := hStBelowMkt ctxBuf 32 _ _ _ (by omega) hw5
  have hW5Sp : w5.stackSp = argsBuf := by rw [wsp5, wsp4, wsp3, wsp2, wsp1, gsp1, hg0Sp]
  have hW5GeMkt : ∀ x, mktArr.toNat ≤ x.toNat → w5.mem x = sCpi.mem x := fun x hx =>
    (wm5 x hx).trans ((wm4 x hx).trans ((wm3 x hx).trans ((wm2 x hx).trans ((wm1 x hx).trans
      ((gm1 x hx).trans (by rw [hg0Mem]; exact (fm5 x hx).trans ((fm4 x hx).trans ((fm3 x hx).trans ((fm2 x hx).trans ((fm1 x hx).trans (by rw [hf0Mem])))))))))))
  have hC8 := u64_add_toNat_noWrap (a := ctxBuf) (b := 8) (by omega)
  have hC16 := u64_add_toNat_noWrap (a := ctxBuf) (b := 16) (by omega)
  have hC24 := u64_add_toNat_noWrap (a := ctxBuf) (b := 24) (by omega)
  have hC32 := u64_add_toNat_noWrap (a := ctxBuf) (b := 32) (by omega)
  have hW5Rd8 : w5.readU64 (ctxBuf + 8) = mktArr := by
    rw [weq5, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        weq4, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        weq3, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        weq2, SvmState.readU64_writeU64_same]
  have hW5Rd24 : w5.readU64 (ctxBuf + 24) = k := by
    rw [weq5, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        weq4, SvmState.readU64_writeU64_same]
  have hW5Rd32 : w5.readU64 (ctxBuf + 32) = argsBuf := by rw [weq5, SvmState.readU64_writeU64_same]
  have hW5Arr : ∀ (l : Nat) (hl : l < k.toNat), w5.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl) := fun l hl => by
    have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
      have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
      rw [UInt64.toNat_mul, hlN, h8N]; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hMl := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
    exact (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
      hW5GeMkt x (by unfold inSpan at hx; omega)).trans (hArr l hl)
  have hSettle := settleMatcherOffersLoop_mem (R := R) (dData := dData) (takerData := takerData) (lpData := lpData)
    (ctxBuf := ctxBuf) (mktArr := mktArr) (argsBuf := argsBuf) (k := k) (mkts := mkts)
    hDAcc hTAcc hLAcc hDNW hTNW hLNW hD hT hL hMktsOk hkLe hLen (by omega) (by omega) (by omega)
    8 0 (by decide) w5 s' (by rw [hW5Sp]; omega) (by rw [hW5Sp]; omega) hW5Rd8 hW5Rd24 hW5Rd32 hW5Arr kw5
  exact fun x hx hNR => (hSettle x hx hNR).trans (hW5GeMkt x (by omega))

/-- Complete fine-grained memory frame for Op 23 (`handleTradeWithMatcher`) on ANY external matcher
    satisfying `AgaveMatcherCpiLaw` — ZERO `rewardBps ≤ BPS_DEN`, ZERO `ValidLayout2`, ZERO `hNoDup`! -/
private theorem op23_mem_frame {input : Ptr} {s s' : SvmState} {percProg : UserSecurity.Pubkey}
    (hMatcherLaw : UserSecurity.AgaveMatcherCpiLaw percProg UserSecurity.ACC_MEM_LO s.cpiHandler)
    (hSpLo : 32768 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hAllLo : ∀ n acc0 ix pid, Input.parseIxOnly input s = .ok (n, acc0, ix, pid) s →
      ∀ a, UserSecurity.AccInTx n acc0 s a → ACC_MEM_LO.toNat ≤ a.toNat)
    (hPidEq : ∀ n acc0 ix pid, Input.parseIxOnly input s = .ok (n, acc0, ix, pid) s →
      UserSecurity.readPubkey s pid = percProg)
    (hReachNe : ∀ n acc0 ix pid, Input.parseIxOnly input s = .ok (n, acc0, ix, pid) s →
      ∀ i j a b, i < n.toNat → j < n.toNat → i ≠ j →
        UserSecurity.CursorReachableN acc0 s i a → UserSecurity.CursorReachableN acc0 s j b → a ≠ b)
    (hCall : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr) (mkts : List AccountView),
      Input.parseIxOnly input s = .ok (n, dex, ix, pid) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      6 ≤ n.toNat ∧
      s.mem dex = ABI.nonDupMarker ∧ s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.mem takerPfl = ABI.nonDupMarker ∧ s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.mem lpPfl = ABI.nonDupMarker ∧ s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.mem matcherProg = ABI.nonDupMarker ∧ s.mem matcherCtx = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ≠ LeanSVM.Verify.readPubkey s pid ∧
      (∀ m ∈ mkts, UserSecurity.AccInTx n dex s m ∧ s.mem m = ABI.nonDupMarker ∧
        s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ PflMutSpan (AccountView.dataPtr takerPfl) x →
        ¬ PflMutSpan (AccountView.dataPtr lpPfl) x →
        (∀ m ∈ mkts, ¬ MktMutSpan (AccountView.dataPtr m) x) →
        ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
        s'.mem x = s.mem x) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ix, pid⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hn7, hs1⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨k8, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hkB, hs3⟩ := UserSecurity.require_ok_elim h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hn6kB, hs4⟩ := UserSecurity.require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, hs5⟩ := UserSecurity.require_ok_elim h5; subst s5
  let k : UInt64 := k8.toUInt64
  have hk1 : 1 ≤ k.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).1)
  have hk8 : k.toNat ≤ MAX_LEGS.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).2)
  have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (a := 6) (b := k) (by have : (6 : UInt64).toNat = 6 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hn6k : 6 + k.toNat ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn6kB); rw [h6k] at this; exact this
  obtain ⟨takerPfl, s6, h6, k6⟩ := bind_ok_elim k5; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨takerOwner, s7, h7, k7⟩ := bind_ok_elim k6; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨lpPfl, s8, h8, k8'⟩ := bind_ok_elim k7; have _ := UserSecurity.nextCursor_ok_pure h8; subst s8
  obtain ⟨matcherProg, s9, h9, k9⟩ := bind_ok_elim k8'; have _ := UserSecurity.nextCursor_ok_pure h9; subst s9
  obtain ⟨matcherCtx, s10, h10, k10⟩ := bind_ok_elim k9; have _ := UserSecurity.nextCursor_ok_pure h10; subst s10
  obtain ⟨mkt0, s11, h11, k11⟩ := bind_ok_elim k10; have _ := UserSecurity.nextCursor_ok_pure h11; subst s11
  obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim k11; have ⟨hNdDex, _⟩ := ChainLift.perc_requireNonDup_ok ht1; subst t1
  obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hNdTp, _⟩ := ChainLift.perc_requireNonDup_ok ht2; subst t2
  obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨_, _⟩ := ChainLift.perc_requireNonDup_ok ht3; subst t3
  obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨hNdLp, _⟩ := ChainLift.perc_requireNonDup_ok ht4; subst t4
  obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨hNdMp, _⟩ := ChainLift.perc_requireNonDup_ok ht5; subst t5
  obtain ⟨_, t6, ht6, kt6⟩ := bind_ok_elim kt5; have ⟨hNdMc, _⟩ := ChainLift.perc_requireNonDup_ok ht6; subst t6
  obtain ⟨_, t7, ht7, kt7⟩ := bind_ok_elim kt6; have _ := (UserSecurity.requireSigner_ok_pure ht7).1; subst t7
  obtain ⟨_, t8, ht8, kt8⟩ := bind_ok_elim kt7; have _ := UserSecurity.requireWritable_ok_pure ht8; subst t8
  obtain ⟨_, t9, ht9, kt9⟩ := bind_ok_elim kt8; have _ := UserSecurity.requireWritable_ok_pure ht9; subst t9
  obtain ⟨_, t10, ht10, kt10⟩ := bind_ok_elim kt9; have _ := UserSecurity.requireWritable_ok_pure ht10; subst t10
  obtain ⟨_, t11, ht11, kt11⟩ := bind_ok_elim kt10; have _ := UserSecurity.requireWritable_ok_pure ht11; subst t11
  obtain ⟨_, t12, ht12, kt12⟩ := bind_ok_elim kt11; have _ := (requireKeyNe_ok ht12).1; subst t12
  obtain ⟨_, t13, ht13, kt13⟩ := bind_ok_elim kt12; have ⟨ht13S, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ht13; rw [ht13S] at kt13
  obtain ⟨_, t14, ht14, kt14⟩ := bind_ok_elim kt13; have ⟨ht14S, _, hTpLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ht14; rw [ht14S] at kt14
  obtain ⟨_, t15, ht15, kt15⟩ := bind_ok_elim kt14; have ⟨ht15S, _, hLpLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ht15; rw [ht15S] at kt15
  obtain ⟨_, t16, ht16, kt16⟩ := bind_ok_elim kt15; have _ := (requireKeyEq_ok ht16).1; subst t16
  obtain ⟨_, t17, ht17, kt17⟩ := bind_ok_elim kt16; have _ := (requireKeyEq_ok ht17).1; subst t17
  obtain ⟨_, t18, ht18, kt18⟩ := bind_ok_elim kt17; have _ := (requireKeyEq_ok ht18).1; subst t18
  obtain ⟨_, t19, ht19, kt19⟩ := bind_ok_elim kt18
  have ht19S : t19 = s := by
    unfold pubkeyIsZero at ht19
    obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim ht19; rw [(UserSecurity.loadU64_ok_pure hq1).2] at kq1
    obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; rw [(UserSecurity.loadU64_ok_pure hq2).2] at kq2
    obtain ⟨_, q3, hq3, kq3⟩ := bind_ok_elim kq2; rw [(UserSecurity.loadU64_ok_pure hq3).2] at kq3
    obtain ⟨_, q4, hq4, kq4⟩ := bind_ok_elim kq3; rw [(UserSecurity.loadU64_ok_pure hq4).2] at kq4
    cases kq4; rfl
  subst t19
  obtain ⟨_, t20, ht20, kt20⟩ := bind_ok_elim kt19; have _ := (UserSecurity.require_ok_elim ht20).2; subst t20
  obtain ⟨_, t21, ht21, kt21⟩ := bind_ok_elim kt20; have _ := (requireKeyEq_ok ht21).1; subst t21
  obtain ⟨_, t22, ht22, kt22⟩ := bind_ok_elim kt21
  have ht22S : t22 = s := by
    unfold AccountView.isExecutable at ht22
    obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim ht22; rw [(UserSecurity.loadU8_ok_pure hq1).2] at kq1; cases kq1; rfl
  subst t22
  obtain ⟨_, t23, ht23, kt23⟩ := bind_ok_elim kt22; have _ := (UserSecurity.require_ok_elim ht23).2; subst t23
  obtain ⟨_, t24, ht24, kt24⟩ := bind_ok_elim kt23; have ⟨_, hMpNePid⟩ := requireKeyNe_ok ht24; subst t24
  obtain ⟨_, t25, ht25, kt25⟩ := bind_ok_elim kt24; have ⟨_, hMcOwnMp⟩ := requireKeyEq_ok ht25; subst t25
  obtain ⟨mcLen, t26, ht26, kt26⟩ := bind_ok_elim kt25
  have ⟨hmcLen, ht26S⟩ : mcLen = s.readU64 (matcherCtx + ABI.accDataLenOffset) ∧ t26 = s := by
    unfold AccountView.dataLen rawLoadU64 at ht26; cases ht26; exact ⟨rfl, rfl⟩
  subst t26
  obtain ⟨_, t27, ht27, kt27⟩ := bind_ok_elim kt26; have _ := (UserSecurity.require_ok_elim ht27).2; subst t27
  obtain ⟨preSeq, t28, ht28, kt28⟩ := bind_ok_elim kt27; have _ := (UserSecurity.loadU64_ok_pure ht28).2; subst t28
  obtain ⟨curSlot, t29, ht29, kt29⟩ := bind_ok_elim kt28
  have ⟨h29Cpi, h29SpLe, h29SpDr, h29Mem⟩ := ms_of_cfs (R := fun _ => False) cfs_getClockSlot s curSlot t29 (by omega) hSpHi ht29
  have hWf1 := (hWf n dex ix pid h0).1
  -- Stack allocations: mktArr (64), reqBuf (416), ctxBuf (56) — zero record-literal blowup!
  obtain ⟨mktArr, a1, ha1, ka1⟩ := bind_ok_elim kt29
  have ⟨hmktArr, ha1Sp, ha1Mem, ha1Cpi⟩ := stackAlloc_ok ha1
  obtain ⟨reqBuf, a2, ha2, ka2⟩ := bind_ok_elim ka1
  have ⟨hreqBuf, ha2Sp, ha2Mem, ha2Cpi⟩ := stackAlloc_ok ha2
  obtain ⟨ctxBuf, a3, ha3, ka3⟩ := bind_ok_elim ka2
  have ⟨hctxBuf, ha3Sp, ha3Mem, ha3Cpi⟩ := stackAlloc_ok ha3
  have hAlign64 : ((64 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 64 := by decide
  have hAlign416 : ((416 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 416 := by decide
  have hAlign56 : ((56 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 56 := by decide
  have hAlign40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have h0N : (0 : UInt64).toNat = 0 := rfl
  rw [hAlign64] at hmktArr; rw [hAlign416, ha1Sp] at hreqBuf; rw [hAlign56, ha2Sp] at hctxBuf
  have hMktArrN : mktArr.toNat = t29.stackSp.toNat - 64 := by
    have h64 : (64 : UInt64).toNat = 64 := rfl
    rw [hmktArr, u64_sub_toNat_noWrap (by omega), h64]
  have hReqBufN : reqBuf.toNat = t29.stackSp.toNat - 480 := by
    have h416 : (416 : UInt64).toNat = 416 := rfl
    rw [hreqBuf, u64_sub_toNat_noWrap (a := mktArr) (b := 416) (by omega), hMktArrN, h416]; omega
  have hCtxBufN : ctxBuf.toNat = t29.stackSp.toNat - 536 := by
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [hctxBuf, u64_sub_toNat_noWrap (a := reqBuf) (b := 56) (by omega), hReqBufN, h56]; omega
  -- Helper for stores below STACK_MEM_HI
  have hSt8 : ∀ (base off : Ptr) (v : UInt8) (u1 u2 : SvmState), base.toNat + off.toNat < STACK_MEM_HI.toNat →
      storeU8 base off v u1 = .ok () u2 →
      u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun base off v u1 u2 hHi hu => by
    unfold storeU8 rawStoreU8 at hu; cases hu
    have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hSt64 : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 →
      u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧
      u2 = u1.writeU64 (base + off) v := fun base off v u1 u2 hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu
    have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    exact ⟨rfl, rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨_, h2⟩ => by omega, rfl⟩
  -- Peel stores into reqBuf & ctxBuf
  have hReqOut64 : ∀ (base off v : Ptr) (u1 u2 : SvmState),
      base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      (base.toNat + off.toNat + 8 ≤ reqBuf.toNat ∨ reqBuf.toNat < base.toNat + off.toNat) →
      storeU64 base off v u1 = .ok () u2 → u2.mem reqBuf = u1.mem reqBuf := fun base off v u1 u2 hHi hDisj hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu
    have hbo := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    exact UserSecurity.mem_writeU64_outside_pure _ _ reqBuf v (by omega) fun ⟨h1, h2⟩ => by omega
  obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim ka3; have ⟨rcp1, rsp1, rm1⟩ := hSt8 reqBuf 0 _ _ _ (by omega) hr1
  have hR1Req : r1.mem reqBuf = 2 := by
    unfold storeU8 rawStoreU8 at hr1; cases hr1
    simp only [u64_add_0, SvmState.writeU8, beq_self_eq_true, ↓reduceIte]
  obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; have ⟨rcp2, rsp2, rm2⟩ := hSt8 reqBuf 1 _ _ _ (by have : (1 : UInt64).toNat = 1 := rfl; omega) hr2
  have hR2Req : r2.mem reqBuf = r1.mem reqBuf := by
    unfold storeU8 rawStoreU8 at hr2; cases hr2
    have h1 := u64_add_toNat_noWrap (a := reqBuf) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact mem_writeU8_outside _ _ reqBuf _ fun hIn => by unfold inSpan at hIn; rw [h1] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega
  obtain ⟨_, r3, hr3, kr3⟩ := bind_ok_elim kr2; rw [(UserSecurity.loadU64_ok_pure hr3).2] at kr3
  obtain ⟨_, r4, hr4, kr4⟩ := bind_ok_elim kr3; have ⟨rcp4, rsp4, rm4, _⟩ := hSt64 reqBuf 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hr4
  obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4; have ⟨rcp5, rsp5, rm5, _⟩ := hSt64 reqBuf 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hr5
  obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; have ⟨rcp6, rsp6, rm6, _⟩ := hSt64 reqBuf 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hr6
  obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim kr6; have ⟨ucp1, usp1, um1, _⟩ := hSt64 ctxBuf 0 _ _ _ (by omega) hu1
  obtain ⟨_, u2, hu2, ku2⟩ := bind_ok_elim ku1; have ⟨ucp2, usp2, um2, _⟩ := hSt64 ctxBuf 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hu2
  obtain ⟨_, u3, hu3, ku3⟩ := bind_ok_elim ku2; have ⟨ucp3, usp3, um3, _⟩ := hSt64 ctxBuf 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hu3
  obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3; have ⟨ucp4, usp4, um4, heq4⟩ := hSt64 ctxBuf 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hu4
  obtain ⟨_, u5, hu5, ku5⟩ := bind_ok_elim ku4; have ⟨ucp5, usp5, um5, heq5⟩ := hSt64 ctxBuf 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hu5
  obtain ⟨_, u6, hu6, ku6⟩ := bind_ok_elim ku5; have ⟨ucp6, usp6, um6, heq6⟩ := hSt64 ctxBuf 40 _ _ _ (by have : (40 : UInt64).toNat = 40 := rfl; omega) hu6
  obtain ⟨_, u7, hu7, ku7⟩ := bind_ok_elim ku6; have ⟨ucp7, usp7, um7, heq7⟩ := hSt64 ctxBuf 48 _ _ _ (by have : (48 : UInt64).toNat = 48 := rfl; omega) hu7
  have hU7Req : u7.mem reqBuf = 2 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [hReqOut64 ctxBuf 48 _ _ _ (by omega) (Or.inl (by omega)) hu7,
        hReqOut64 ctxBuf 40 _ _ _ (by omega) (Or.inl (by omega)) hu6,
        hReqOut64 ctxBuf 32 _ _ _ (by omega) (Or.inl (by omega)) hu5,
        hReqOut64 ctxBuf 24 _ _ _ (by omega) (Or.inl (by omega)) hu4,
        hReqOut64 ctxBuf 16 _ _ _ (by omega) (Or.inl (by omega)) hu3,
        hReqOut64 ctxBuf 8  _ _ _ (by omega) (Or.inl (by omega)) hu2,
        hReqOut64 ctxBuf 0  _ _ _ (by omega) (Or.inl (by omega)) hu1,
        hReqOut64 reqBuf 24 _ _ _ (by omega) (Or.inr (by omega)) hr6,
        hReqOut64 reqBuf 16 _ _ _ (by omega) (Or.inr (by omega)) hr5,
        hReqOut64 reqBuf 8  _ _ _ (by omega) (Or.inr (by omega)) hr4,
        hR2Req, hR1Req]
  have hU7Cpi : u7.cpiHandler = s.cpiHandler := by
    rw [ucp7, ucp6, ucp5, ucp4, ucp3, ucp2, ucp1, rcp6, rcp5, rcp4, rcp2, rcp1, ha3Cpi, ha2Cpi, ha1Cpi]; exact h29Cpi
  have hU7Sp : u7.stackSp = ctxBuf := by
    rw [usp7, usp6, usp5, usp4, usp3, usp2, usp1, rsp6, rsp5, rsp4, rsp2, rsp1, ha3Sp]
  have hU7Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u7.mem x = s.mem x := fun x hx =>
    (um7 x hx).trans ((um6 x hx).trans ((um5 x hx).trans ((um4 x hx).trans ((um3 x hx).trans ((um2 x hx).trans ((um1 x hx).trans
      ((rm6 x hx).trans ((rm5 x hx).trans ((rm4 x hx).trans ((rm2 x hx).trans ((rm1 x hx).trans
        (by rw [ha3Mem, ha2Mem, ha1Mem]; exact h29Mem x hx id))))))))))))
  have hC24 := u64_add_toNat_noWrap (a := ctxBuf) (b := 24) (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have hC32 := u64_add_toNat_noWrap (a := ctxBuf) (b := 32) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hC40 := u64_add_toNat_noWrap (a := ctxBuf) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hC48 := u64_add_toNat_noWrap (a := ctxBuf) (b := 48) (by have : (48 : UInt64).toNat = 48 := rfl; omega)
  have hU7Rd24 : u7.readU64 (ctxBuf + 24) = mktArr := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [heq7, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq6, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq5, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq4, SvmState.readU64_writeU64_same]
  have hU7Rd32 : u7.readU64 (ctxBuf + 32) = reqBuf := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [heq7, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq6, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq5, SvmState.readU64_writeU64_same]
  have hU7Rd40 : u7.readU64 (ctxBuf + 40) = k := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [heq7, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        heq6, SvmState.readU64_writeU64_same]
  -- Reachability of mkt0 at index 6
  have hR6 : UserSecurity.CursorReachableN dex s 6 mkt0 :=
    .next (.next (.next (.next (.next (.next .zero h6) h7) h8) h9) h10) h11
  -- Peel prepMatcherOffersLoop
  obtain ⟨afterMkts, sPrep, hPrep, kPrep⟩ := bind_ok_elim ku7
  obtain ⟨mkts, hMktsLen, hPrepCpi, hPrepSp, hPrepAcc, _, hPrepReq, hAfReach, _, hPrepArr, hMktsValid⟩ :=
    prepMatcherOffersLoop_mem (s0 := s) (n := n) (dex := dex) (ctxBuf := ctxBuf) (reqBuf := reqBuf) (mktArr := mktArr) (k := k)
      (hAllLo n dex ix pid h0) hWf1 hk8 hn6k (by omega) (by omega) (by omega) 8 0 (by decide) (by omega) mkt0 afterMkts u7 sPrep hU7Acc hR6 hU7Rd24 hU7Rd32 hU7Rd40 hPrep
  -- Peel `if n >= 7 + k then ... else ...` and apply `hMatcherLaw`
  have hR3 : UserSecurity.CursorReachableN dex s 3 lpPfl := .next (.next (.next .zero h6) h7) h8
  have hR5 : UserSecurity.CursorReachableN dex s 5 matcherCtx := .next (.next (.next (.next (.next .zero h6) h7) h8) h9) h10
  have hLpIn : UserSecurity.AccInTx n dex s lpPfl := ⟨3, by omega, hR3⟩
  have hMcIn : UserSecurity.AccInTx n dex s matcherCtx := ⟨5, by omega, hR5⟩
  have ⟨hAccMc, hWfMc⟩ := hWf1 matcherCtx hMcIn hNdMc
  have ⟨hAccMp, hWfMp⟩ := hWf1 matcherProg ⟨4, by omega, .next (.next (.next (.next .zero h6) h7) h8) h9⟩ hNdMp
  have hPrepAccS : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepAcc x hx).trans (hU7Acc x hx)
  have hKeyU_eq : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      UserSecurity.readPubkey sPrep p = UserSecurity.readPubkey s p := fun p hLo hHi => by
    have hL := readPubkey_eq_of_mem_agree hLo hHi fun x hx _ => hPrepAccS x hx
    have h0' := congrArg Pubkey.w0 hL; have h1' := congrArg Pubkey.w1 hL
    have h2' := congrArg Pubkey.w2 hL; have h3' := congrArg Pubkey.w3 hL
    unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at h0' h1' h2' h3'
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3']
  have hUserNeOfLean : ∀ {s1 : SvmState} {p1 p2 : Ptr},
      LeanSVM.Verify.readPubkey s1 p1 ≠ LeanSVM.Verify.readPubkey s1 p2 →
      UserSecurity.readPubkey s1 p1 ≠ UserSecurity.readPubkey s1 p2 := fun hNe hEq => hNe (by
    have h0' := congrArg UserSecurity.Pubkey.w0 hEq; have h1' := congrArg UserSecurity.Pubkey.w1 hEq
    have h2' := congrArg UserSecurity.Pubkey.w2 hEq; have h3' := congrArg UserSecurity.Pubkey.w3 hEq
    unfold LeanSVM.Verify.readPubkey; unfold UserSecurity.readPubkey at h0' h1' h2' h3'
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3'])
  have hMpKP := keyPtr_toNat (a := matcherProg) (by omega)
  have hPrepOwnMp : UserSecurity.readPubkey sPrep (AccountView.ownerPtr matcherCtx) = UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherProg) := by
    have hOwnEq : LeanSVM.Verify.readPubkey sPrep (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr matcherCtx) :=
      readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat (by omega)]; omega) (by rw [ownerPtr_toNat (by omega)]; omega) fun x hx _ => hPrepAccS x hx
    have hKeyEq : LeanSVM.Verify.readPubkey sPrep (AccountView.keyPtr matcherProg) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) :=
      readPubkey_eq_of_mem_agree (by rw [hMpKP]; omega) (by rw [hMpKP]; omega) fun x hx _ => hPrepAccS x hx
    have hEqL : LeanSVM.Verify.readPubkey sPrep (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey sPrep (AccountView.keyPtr matcherProg) :=
      hOwnEq.trans (hMcOwnMp.trans hKeyEq.symm)
    have h0' := congrArg Pubkey.w0 hEqL; have h1' := congrArg Pubkey.w1 hEqL
    have h2' := congrArg Pubkey.w2 hEqL; have h3' := congrArg Pubkey.w3 hEqL
    unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at h0' h1' h2' h3'
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3']
  have hPrepMpNe : UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherProg) ≠ percProg := by
    rw [hKeyU_eq _ (by rw [hMpKP]; omega) (by rw [hMpKP]; omega), ← hPidEq n dex ix pid h0]
    exact hUserNeOfLean hMpNePid
  have hPrepMcLen : sPrep.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen := by
    have hP80 := u64_add_toNat_noWrap (a := matcherCtx) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hPrepAccS x (by unfold inSpan at hx; omega)).trans hmcLen.symm
  have hPrepReq2 : sPrep.mem reqBuf = 2 := hPrepReq.trans hU7Req
  have hPmMask : (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 ∧ (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 := by
    have hkC : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
               k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by
      have : MAX_LEGS.toNat = 8 := rfl; omega
    rcases hkC with h | h | h | h | h | h | h | h
    · rw [show k = 1 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 2 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 3 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 4 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 5 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 6 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 7 from UInt64.toNat_inj.mp h]; decide
    · rw [show k = 8 from UInt64.toNat_inj.mp h]; decide
  have hCpiStep : ∃ sCpi, sCpi.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat - 256 ≤ sCpi.stackSp.toNat ∧
      (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sCpi.mem x = sPrep.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
        sCpi.mem x = sPrep.mem x) ∧
      (do
        validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
        let trailCnt := if n > 6 + k then n - (6 + k) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k; storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ix.ptr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx); storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
        settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0) sCpi = .ok () s' := by
    have hLawUse : ∀ (ea lp pm : UInt64) (sCpi : SvmState),
        (pm &&& 3 = 1 ∨
          (pm &&& 3 = 3 ∧
            UserSecurity.ACC_MEM_LO.toNat ≤ (AccountView.keyPtr ea).toNat ∧
            (AccountView.keyPtr ea).toNat + 32 ≤ 2 ^ 64 ∧
            UserSecurity.ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lp).toNat ∧
            (AccountView.keyPtr lp).toNat + 32 ≤ 2 ^ 64 ∧
            UserSecurity.readPubkey sPrep (AccountView.keyPtr ea) ≠ UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherCtx) ∧
            UserSecurity.readPubkey sPrep (AccountView.keyPtr lp) ≠ UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherCtx))) →
        Program.cpiCallMatcher matcherProg matcherCtx ea lp reqBuf pm sPrep = .ok () sCpi →
        sCpi.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat - 256 ≤ sCpi.stackSp.toNat ∧
        (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sCpi.mem x = sPrep.mem x) ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
          sCpi.mem x = sPrep.mem x) := fun ea lp pm sCpi hPm hC => by
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      have hSHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
      have ⟨_, hLe, hDr, hStk, hAcc⟩ := hMatcherLaw matcherProg matcherCtx ea lp reqBuf pm sPrep sCpi
        (hPrepCpi.trans hU7Cpi) (by rw [hPrepSp, hU7Sp]; omega) (by rw [hPrepSp, hU7Sp, hSHiEq]; omega)
        (by rw [hPrepSp, hU7Sp]; omega) hPrepReq2 hPm
        (by rw [hLoEq, hMpKP]; omega) (by rw [hMpKP]; omega)
        (by rw [hLoEq]; exact hAccMc) (by rw [hPrepMcLen, hmcLen]; exact hWfMc)
        hPrepMpNe hPrepOwnMp hC
      rw [hPrepSp, hU7Sp] at hLe hDr hStk
      exact ⟨hLe, hDr, hStk, fun x hx hNot => hAcc x (by rw [hLoEq]; exact hx) fun dlen hd => by
        rw [hPrepMcLen] at hd; subst hd; exact hNot⟩
    rcases ite_ok_elim kPrep with ⟨hge, hBr⟩ | ⟨_, hBr⟩
    · have h7k : (7 + k).toNat = 7 + k.toNat :=
        u64_add_toNat_noWrap (a := 7) (b := k) (by have : (7 : UInt64).toNat = 7 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hgeN : 7 + k.toNat ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp hge; rw [h7k] at this; exact this
      obtain ⟨eb, q1, hq1, kq1⟩ := bind_ok_elim hBr
      have ⟨heb, hsq1⟩ : eb = sPrep.mem afterMkts ∧ q1 = sPrep := by unfold rawLoadU8 at hq1; cases hq1; exact ⟨rfl, rfl⟩
      subst q1
      obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨hebEq, hsq2⟩ := UserSecurity.require_ok_elim hq2; subst q2
      have hAfNdPrep : sPrep.mem afterMkts = ABI.nonDupMarker := by rw [← heb]; exact beq_iff_eq.mp hebEq
      have hAfIn : UserSecurity.AccInTx n dex s afterMkts := ⟨6 + k.toNat, by omega, hAfReach⟩
      have hAfLo := hAllLo n dex ix pid h0 afterMkts hAfIn
      have hNdAf : s.mem afterMkts = ABI.nonDupMarker := (hPrepAccS afterMkts hAfLo).symm.trans hAfNdPrep
      have ⟨hAccAf, hWfAf⟩ := hWf1 afterMkts hAfIn hNdAf
      have ⟨hAccLp, hWfLp⟩ := hWf1 lpPfl hLpIn hNdLp
      have hAfNeMc : afterMkts ≠ matcherCtx := hReachNe n dex ix pid h0 (6 + k.toNat) 5 afterMkts matcherCtx (by omega) (by omega) (by omega) hAfReach hR5
      have hLpNeMc : lpPfl ≠ matcherCtx := hReachNe n dex ix pid h0 3 5 lpPfl matcherCtx (by omega) (by omega) (by decide) hR3 hR5
      have hAfKeyNe := hUserNeOfLean ((hWf n dex ix pid h0).2 afterMkts matcherCtx hAfIn hMcIn hNdAf hNdMc hAfNeMc).1
      have hLpKeyNe := hUserNeOfLean ((hWf n dex ix pid h0).2 lpPfl matcherCtx hLpIn hMcIn hNdLp hNdMc hLpNeMc).1
      have hAfKP := keyPtr_toNat (a := afterMkts) (by omega)
      have hLpKP := keyPtr_toNat (a := lpPfl) (by omega)
      have hMcKP := keyPtr_toNat (a := matcherCtx) (by omega)
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      obtain ⟨_, sCpi, hCpi, kCpi⟩ := bind_ok_elim kq2
      have ⟨a, b, c, d⟩ := hLawUse afterMkts lpPfl _ sCpi (Or.inr ⟨hPmMask.1,
        by rw [hLoEq, hAfKP]; omega, by rw [hAfKP]; omega, by rw [hLoEq, hLpKP]; omega, by rw [hLpKP]; omega,
        by rw [hKeyU_eq _ (by rw [hAfKP]; omega) (by rw [hAfKP]; omega), hKeyU_eq _ (by rw [hMcKP]; omega) (by rw [hMcKP]; omega)]; exact hAfKeyNe,
        by rw [hKeyU_eq _ (by rw [hLpKP]; omega) (by rw [hLpKP]; omega), hKeyU_eq _ (by rw [hMcKP]; omega) (by rw [hMcKP]; omega)]; exact hLpKeyNe⟩) hCpi
      exact ⟨sCpi, a, b, c, d, kCpi⟩
    · obtain ⟨_, sCpi, hCpi, kCpi⟩ := bind_ok_elim hBr
      have ⟨a, b, c, d⟩ := hLawUse 0 0 _ sCpi (Or.inl hPmMask.2) hCpi; exact ⟨sCpi, a, b, c, d, kCpi⟩
  obtain ⟨sCpi, hCpiSpLe, hCpiSpDr, hCpiStk, hCpiAcc, kCpi⟩ := hCpiStep
  have hMktsLenK : mkts.length = k.toNat := by rw [hMktsLen]; omega
  have hCpiArr : ∀ (l : Nat) (hl : l < k.toNat), sCpi.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hMktsLenK]; exact hl) := fun l hl => by
    have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
      have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have h8N : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_mul, hlN, h8N]; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hMl := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sCpi) (s2 := sPrep) (a := mktArr + UInt64.ofNat l * 8) (by rw [hMl, hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
      hCpiStk x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hP := hPrepArr l (by rw [hMktsLenK]; exact hl)
    rw [h0N, Nat.zero_add] at hP
    exact hEq.trans hP
  let R23 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    PflMutSpan (AccountView.dataPtr takerPfl) x ∨
    PflMutSpan (AccountView.dataPtr lpPfl) x ∨
    ∃ m ∈ mkts, MktMutSpan (AccountView.dataPtr m) x
  have ⟨hDexAcc, hDexWf⟩ := hWf1 dex ⟨0, by omega, .zero⟩ hNdDex
  have ⟨hTpAcc, hTpWf⟩ := hWf1 takerPfl ⟨1, by omega, .next .zero h6⟩ hNdTp
  have ⟨hLpAcc, hLpWf⟩ := hWf1 lpPfl ⟨3, by omega, .next (.next (.next .zero h6) h7) h8⟩ hNdLp
  have hPost := op23_postCpi_mem (R := R23) (by omega) (by omega) (by omega) hCpiSpLe hk8 hMktsLenK
    (by rw [dataPtr_toNat (by omega)]; omega) (by rw [dataPtr_toNat (by omega)]; omega) (by rw [dataPtr_toNat (by omega)]; omega)
    (by rw [dataPtr_toNat (by omega)]; rw [hDexLen] at hDexWf; omega)
    (by rw [dataPtr_toNat (by omega)]; rw [hTpLen] at hTpWf; omega)
    (by rw [dataPtr_toNat (by omega)]; rw [hLpLen] at hLpWf; omega)
    (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr (Or.inl hx)))
    (fun m hm => by
      have ⟨hIn, hNd, hLen, _⟩ := hMktsValid m hm
      have ⟨hMAcc, hMWf⟩ := hWf1 m hIn hNd
      exact ⟨by rw [dataPtr_toNat (by omega)]; omega, by rw [dataPtr_toNat (by omega)]; rw [hLen] at hMWf; omega,
        fun _ hx => Or.inr (Or.inr (Or.inr ⟨m, hm, hx⟩))⟩)
    hCpiArr kCpi
  refine ⟨n, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix, pid, mkts,
    h0, h6, h7, h8, h9, h10, by omega, hNdDex, hDexLen, hNdTp, hTpLen, hNdLp, hLpLen, hNdMp, hNdMc,
    hMcOwnMp, hMpNePid, hMktsValid, fun x hx hND hNT hNL hNM hNMc => ?_⟩
  have hNR23 : ¬ R23 x := by rintro (h | h | h | ⟨m, hm, h⟩); exact hND h; exact hNT h; exact hNL h; exact hNM m hm h
  exact (hPost x hx hNR23).trans ((hCpiAcc x hx (by rw [hmcLen]; exact hNMc)).trans (hPrepAccS x hx))

/-- Helper: updating `cpiHandler` leaves `mem`, `stackSp`, and all memory readers unchanged (without unfolding `s`). -/
private theorem withCpi_readers (s : SvmState) (hCpi : VerifyCpiHandler) :
    ({ s with cpiHandler := hCpi } : SvmState).mem = s.mem ∧
    ({ s with cpiHandler := hCpi } : SvmState).stackSp = s.stackSp ∧
    ({ s with cpiHandler := hCpi } : SvmState).cpiHandler = hCpi ∧
    (∀ p, ({ s with cpiHandler := hCpi } : SvmState).readU64 p = s.readU64 p) ∧
    (∀ p, ({ s with cpiHandler := hCpi } : SvmState).readU32 p = s.readU32 p) ∧
    (∀ p, LeanSVM.Verify.readPubkey { s with cpiHandler := hCpi } p = LeanSVM.Verify.readPubkey s p) ∧
    (∀ p, UserSecurity.readPubkey { s with cpiHandler := hCpi } p = UserSecurity.readPubkey s p) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem accOffsetNat_le_total : ∀ (specs : List SerializedAccSpec) (j : Nat), j < specs.length →
    accOffsetNat specs j ≤ totalAccsBytes specs
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => Nat.zero_le _
  | a :: rest, j + 1, hj => by
    simp only [accOffsetNat, totalAccsBytes]
    exact Nat.add_le_add_left (accOffsetNat_le_total rest j (Nat.lt_of_succ_lt_succ hj)) _

private theorem accPtr_ge_lo (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := by
  have hLe := accOffsetNat_le_total (txAccSpecs c metas signers) j (by rw [txAccSpecs_length]; exact hj)
  have hNoW := hB.2.2
  unfold accPtr
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 := u64_add_toNat_noWrap (a := ACC_MEM_LO) (b := 8) (by omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := ACC_MEM_LO + 8) (k := accOffsetNat (txAccSpecs c metas signers) j) (by omega)
  omega

/-- Op 23 (`TradeWithMatcher`) `DispatchSlotPres` under ANY external matcher `hCpi` satisfying `CpiPolicy progId hCpi`! -/
private theorem op23_matcher_slotPres {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  have hMatcherLaw := cpiPolicy_implies_agaveMatcherCpiLaw progId hCpi hPol
  have hWDef : serializeTxWithCpi c metas signers ix progId hCpi =
      { serializeTx c metas signers ix progId with cpiHandler := hCpi } := rfl
  rw [hWDef] at hCall
  have ⟨hMemW, hSpW, hCpiW, hR64, hR32, hLPk, hRPk⟩ := withCpi_readers (serializeTx c metas signers ix progId) hCpi
  have hReset := serializeTx_resets_runtime c metas signers ix progId
  have hSwapDef : { ({ serializeTx c metas signers ix progId with cpiHandler := hCpi } : SvmState) with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId := with_cpi_default hReset.2.2.1
  have hParseSwap : ∀ r, Input.parseIxOnly ACC_MEM_LO { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok r { serializeTx c metas signers ix progId with cpiHandler := hCpi } →
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok r (serializeTx c metas signers ix progId) := fun r h => by
    have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler _ _ r h
    rwa [hSwapDef] at h1
  have hNCSwap : ∀ a r, AccountView.nextCursor a { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok r { serializeTx c metas signers ix progId with cpiHandler := hCpi } →
      AccountView.nextCursor a (serializeTx c metas signers ix progId) = .ok r (serializeTx c metas signers ix progId) := fun a r h => by
    have h1 := (ChainOpSwap.cfs_nextCursor (R := fun _ => False) a).1 defaultCpiHandler _ _ r h
    rwa [hSwapDef] at h1
  have hReachSwap : ∀ acc0 m a, UserSecurity.CursorReachableN acc0 { serializeTx c metas signers ix progId with cpiHandler := hCpi } m a →
      UserSecurity.CursorReachableN acc0 (serializeTx c metas signers ix progId) m a := fun acc0 m a h => by
    induction h with
    | zero => exact .zero
    | next _ hnc ih => exact .next ih (hNCSwap _ _ hnc)
  have hAccInSwap : ∀ n acc0 a, UserSecurity.AccInTx n acc0 { serializeTx c metas signers ix progId with cpiHandler := hCpi } a →
      UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) a := fun n acc0 a ⟨m, hm, hr⟩ =>
    ⟨m, hm, hReachSwap acc0 m a hr⟩
  have hWfW : TxSlotsWellFormed { serializeTx c metas signers ix progId with cpiHandler := hCpi } ACC_MEM_LO := fun n acc0 ix' pid h0 => by
    have ⟨hW1, hW2⟩ := serializeTx_txSlotsWellFormed c metas signers ix progId hB n acc0 ix' pid (hParseSwap _ h0)
    refine ⟨fun a hIn hNd => ?_, fun a b hIa hIb hNa hNb hab => ?_⟩
    · have h := hW1 a (hAccInSwap n acc0 a hIn) (by rw [← hMemW]; exact hNd); rw [hR64]; exact h
    · have h := hW2 a b (hAccInSwap n acc0 a hIa) (hAccInSwap n acc0 b hIb) (by rw [← hMemW]; exact hNa) (by rw [← hMemW]; exact hNb) hab
      rw [hLPk, hLPk, hR64, hR64]; exact h
  have hAllLoW : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok (n, acc0, ix', pid) { serializeTx c metas signers ix progId with cpiHandler := hCpi } →
      ∀ a, UserSecurity.AccInTx n acc0 { serializeTx c metas signers ix progId with cpiHandler := hCpi } a → ACC_MEM_LO.toNat ≤ a.toNat :=
    fun n acc0 ix' pid h0 a hIn => by
      obtain ⟨idx, hidx, rfl, _, _⟩ := serializeTx_accInTx_idx c metas signers ix progId hB (hParseSwap _ h0) (hAccInSwap n acc0 a hIn)
      exact accPtr_ge_lo c metas signers ix hB hidx
  have hPidEqW : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok (n, acc0, ix', pid) { serializeTx c metas signers ix progId with cpiHandler := hCpi } →
      UserSecurity.readPubkey { serializeTx c metas signers ix progId with cpiHandler := hCpi } pid =
        ⟨progId.w0, progId.w1, progId.w2, progId.w3⟩ := fun n acc0 ix' pid h0 => by
    have hEq := parseIxOnly_progId_eq c metas signers ix progId hB (hParseSwap _ h0)
    rw [hRPk]
    have h0' := congrArg Pubkey.w0 hEq; have h1' := congrArg Pubkey.w1 hEq
    have h2' := congrArg Pubkey.w2 hEq; have h3' := congrArg Pubkey.w3 hEq
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨h0', h1', h2', h3'⟩
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hReachNeW : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO { serializeTx c metas signers ix progId with cpiHandler := hCpi } =
      .ok (n, acc0, ix', pid) { serializeTx c metas signers ix progId with cpiHandler := hCpi } →
      ∀ i j a b, i < n.toNat → j < n.toNat → i ≠ j →
        UserSecurity.CursorReachableN acc0 { serializeTx c metas signers ix progId with cpiHandler := hCpi } i a →
        UserSecurity.CursorReachableN acc0 { serializeTx c metas signers ix progId with cpiHandler := hCpi } j b →
        a ≠ b := fun n acc0 ix' pid h0 i j a b hi hj hij hri hrj => by
    have h0' := hParseSwap _ h0
    rw [hv.parseIxOnly_valid] at h0'; cases h0'
    have hnNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = (txAccSpecs c metas signers).length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
    have hi' : i < (txAccSpecs c metas signers).length := by omega
    have hj' : j < (txAccSpecs c metas signers).length := by omega
    have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
      have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
      unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
    have ha := ChainOpFrames.cursorReachable_accPtr hv i a hi' (hAcc0 ▸ hReachSwap _ i a hri)
    have hb := ChainOpFrames.cursorReachable_accPtr hv j b hj' (hAcc0 ▸ hReachSwap _ j b hrj)
    rw [ha, hb]
    have hStrPos : ∀ k (hk : k < (txAccSpecs c metas signers).length), 8 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := fun k hk => by
      have hS := hv.slotsValid k hk; unfold ValidAccSlot at hS
      cases hD : ((txAccSpecs c metas signers)[k]'hk).isDup with
      | true => unfold SerializedAccSpec.stride; simp [hD]
      | false =>
        simp only [hD, Bool.false_eq_true, ↓reduceIte] at hS
        have hBnd := accStride_bounds _ hS.2.2.2.2.2.2.2.2
        unfold SerializedAccSpec.stride; simp only [hD, Bool.false_eq_true, ↓reduceIte]; omega
    have hD := hv.slots_disjoint hi' hj' hij
    have hSi := hStrPos i hi'; have hSj := hStrPos j hj'
    intro hEq; have hEqN := congrArg UInt64.toNat hEq
    rcases hD with d | d <;> omega
  obtain ⟨n, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ix', pid, mkts,
    h0W, h6W, h7W, h8W, h9W, h10W, hn6, hNdDex, hDexLen, hNdTp, hTpLen, hNdLp, hLpLen, hNdMp, hNdMc,
    hMcOwnMp, hMpNePid, hMktsValid, hFrame⟩ :=
    op23_mem_frame (hCpiW ▸ hMatcherLaw) (by rw [hSpW, hReset.1]; decide) (by rw [hSpW, hReset.1]; exact Nat.le_refl _) hWfW hAllLoW hPidEqW hReachNeW hCall
  have h0 := hParseSwap _ h0W
  have h6 := hNCSwap _ _ h6W; have h7 := hNCSwap _ _ h7W; have h8 := hNCSwap _ _ h8W; have h9 := hNCSwap _ _ h9W; have h10 := hNCSwap _ _ h10W
  obtain ⟨jd, hjd, hDexEq, hPidEq, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨0, by omega, .zero⟩
  obtain ⟨jtp, hjtp, hTpEq, _, hndTpFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨1, by omega, .next .zero h6⟩
  obtain ⟨jlp, hjlp, hLpEq, _, hndLpFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨3, by omega, .next (.next (.next .zero h6) h7) h8⟩
  obtain ⟨jmc, hjmc, hMcEq, _, hndMcFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨5, by omega, .next (.next (.next (.next (.next .zero h6) h7) h8) h9) h10⟩
  have hNd0 := hndDFn (by rw [← hMemW]; exact hNdDex)
  have hNd1 := hndTpFn (by rw [← hMemW]; exact hNdTp)
  have hNd3 := hndLpFn (by rw [← hMemW]; exact hNdLp)
  have hNd5 := hndMcFn (by rw [← hMemW]; exact hNdMc)
  have hDexSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjd hNd0 ((hR64 _).symm.trans (hDexEq ▸ hDexLen))
  have hTpSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjtp hNd1 ((hR64 _).symm.trans (hTpEq ▸ hTpLen))
  have hLpSz := slot_size_eq_of_readU64 c metas signers ix progId hB hjlp hNd3 ((hR64 _).symm.trans (hLpEq ▸ hLpLen))
  have hMcInfo := slotInfo c metas signers ix progId hB hjmc hNd5
  have hMcLenEq : (({ serializeTx c metas signers ix progId with cpiHandler := hCpi } : SvmState).readU64 (matcherCtx + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[jmc]'hjmc).key).data.size := by
    rw [hR64, hMcEq, hMcInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat']
    have hSm := hB.2.1 (metas[jmc]'hjmc) (List.getElem_mem _)
    exact Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)
  have hMcOwnNe : (c.acctOrEmpty (metas[jmc]'hjmc).key).owner ≠ progId := fun hEq => by
    rw [hLPk, hLPk] at hMcOwnMp hMpNePid
    exact hMpNePid (hMcOwnMp.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hPidEq.symm)))
  apply dispatchSlotPres_of_prot
  intro j hj hnd x hP
  have hLo := (prot_in_slot hB hP).1
  have hND : ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x := by rw [hDexEq]; exact prot_not_dex hB hNd0 hDexSz hP
  have hNT : ¬ PflMutSpan (AccountView.dataPtr takerPfl) x := by rw [hTpEq]; exact prot_not_pflMut hB hNd1 hTpSz hP
  have hNL : ¬ PflMutSpan (AccountView.dataPtr lpPfl) x := by rw [hLpEq]; exact prot_not_pflMut hB hNd3 hLpSz hP
  have hNM : ∀ m ∈ mkts, ¬ MktMutSpan (AccountView.dataPtr m) x := fun m hm => by
    have ⟨hIn, hNdM, hLenM, hMagM⟩ := hMktsValid m hm
    obtain ⟨jm, hjm, rfl, _, hndJmFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 (hAccInSwap n dex m hIn)
    have hNdJm := hndJmFn (by rw [← hMemW]; exact hNdM)
    have hSzJm := slot_size_eq_of_readU64 c metas signers ix progId hB hjm hNdJm ((hR64 _).symm.trans hLenM)
    exact prot_not_mktMut hB hNdJm hSzJm ((hR32 _).symm.trans hMagM) hP
  have hNMc : ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧
      x.toNat < matcherCtx.toNat + 88 + (({ serializeTx c metas signers ix progId with cpiHandler := hCpi } : SvmState).readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) := by
    rw [hMcLenEq, hMcEq]
    have hNe : j ≠ jmc := fun hEq => by subst hEq; exact hMcOwnNe hP.1
    have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hjmc hNe hnd hNd5
    have ⟨_, _, hBx⟩ := prot_in_slot hB hP
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rcases hD with d | d <;> omega
  exact (hFrame x hLo hND hNT hNL hNM hNMc).trans (congrFun hMemW x)

/-- **UNIFIED 24-OPCODE `Program.dispatch` `DispatchSlotPres` (`serializeTx` / `defaultCpiHandler`)**:
    Covers ALL 24 opcodes (`0..23`) of compiled `Percolator.Program.dispatch` with ZERO assumptions
    beyond `AgaveTxBounds` and `progId ≠ splTokenProgId`! -/
theorem percolator_dispatch_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have _ := (UserSecurity.require_ok_elim h1).2; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have _ := (UserSecurity.loadU8_ok_pure h2).2; subst s2
  by_cases h00 : (op == IxOp.initDex) = true
  · simp only [h00, ↓reduceIte] at k2; exact op0_slotPres hB hNeSpl k2
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h01 : (op == IxOp.updateCreateFee) = true
  · simp only [h01, ↓reduceIte] at k2; unfold Program.handleUpdateCreateFee at k2; cases k2
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h02 : (op == IxOp.createMarket) = true
  · simp only [h02, ↓reduceIte] at k2; exact op2_slotPres hB hNeSpl k2
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h03 : (op == IxOp.updateMarketAuth) = true
  · simp only [h03, ↓reduceIte] at k2; unfold Program.handleUpdateMarketAuth at k2; cases k2
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h04 : (op == IxOp.updateOracle) = true
  · simp only [h04, ↓reduceIte] at k2; exact op4_slotPres hB k2
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h05 : (op == IxOp.initPortfolio) = true
  · simp only [h05, ↓reduceIte] at k2; exact op5_slotPres hB k2
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h06 : (op == IxOp.depositCollateral) = true
  · simp only [h06, ↓reduceIte] at k2; exact op6_slotPres hB hNeSpl k2
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h07 : (op == IxOp.withdrawCollateral) = true
  · simp only [h07, ↓reduceIte] at k2; exact op7_slotPres hB hNeSpl k2
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h08 : (op == IxOp.depositInsurance) = true
  · simp only [h08, ↓reduceIte] at k2; exact op8_slotPres hB hNeSpl k2
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h09 : (op == IxOp.withdrawInsurance) = true
  · simp only [h09, ↓reduceIte] at k2; exact op9_slotPres hB hNeSpl k2
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h10 : (op == IxOp.refreshLeg) = true
  · simp only [h10, ↓reduceIte] at k2; exact op10_slotPres hB k2
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h11 : (op == IxOp.trade) = true
  · simp only [h11, ↓reduceIte] at k2; exact op11_slotPres hB k2
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h12 : (op == IxOp.liquidate) = true
  · simp only [h12, ↓reduceIte] at k2; exact op12_slotPres hB hNeSpl k2
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h13 : (op == IxOp.clearDeadLeg) = true
  · simp only [h13, ↓reduceIte] at k2; exact op13_slotPres hB k2
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h14 : (op == IxOp.startWindDown) = true
  · simp only [h14, ↓reduceIte] at k2; exact op14_slotPres hB k2
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h15 : (op == IxOp.forceClosePair) = true
  · simp only [h15, ↓reduceIte] at k2; exact op15_slotPres hB k2
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h16 : (op == IxOp.resolveMarket) = true
  · simp only [h16, ↓reduceIte] at k2; exact op16_slotPres hB k2
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h17 : (op == IxOp.claimResolved) = true
  · simp only [h17, ↓reduceIte] at k2; exact op17_slotPres hB k2
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h18 : (op == IxOp.tombstoneMarket) = true
  · simp only [h18, ↓reduceIte] at k2; exact op18_slotPres hB k2
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h19 : (op == IxOp.closeAccount) = true
  · simp only [h19, ↓reduceIte] at k2; exact op19_slotPres hB k2
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h20 : (op == IxOp.sweepSurplus) = true
  · simp only [h20, ↓reduceIte] at k2; exact op20_slotPres hB hNeSpl k2
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h21 : (op == IxOp.claimReward) = true
  · simp only [h21, ↓reduceIte] at k2; exact op21_slotPres hB hNeSpl k2
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h22 : (op == IxOp.setPortfolioMatcher) = true
  · simp only [h22, ↓reduceIte] at k2; exact op22_slotPres hB k2
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k2
  by_cases h23 : (op == IxOp.tradeWithMatcher) = true
  · simp only [h23, ↓reduceIte] at k2
    have hReset := serializeTx_resets_runtime c metas signers ix progId
    exact absurd k2 (ChainBridge.op23_defaultCpi_fails hReset.2.2.1 (by rw [hReset.1]; decide) (by rw [hReset.1]; exact Nat.le_refl _))
  · simp only [h23, Bool.false_eq_true, ↓reduceIte] at k2; cases k2

/-- **OP 23 EXTERNAL MATCHER `Program.dispatch` `DispatchSlotPres` (`serializeTxWithCpi`)**:
    Covers compiled `Program.dispatch` on Op 23 against ANY external matcher `hCpi` satisfying
    `CpiPolicy progId hCpi` — ZERO `hMatcherLaw`, ZERO `hNoDup`, ZERO `rewardBps ≤ BPS_DEN`, ZERO `ValidLayout2`! -/
theorem percolator_op23_matcher_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    DispatchSlotPres c metas signers ix progId sPost := by
  unfold Program.dispatch at hDisp
  obtain ⟨⟨n0, acc0, ixS, pid0⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have _ := (UserSecurity.require_ok_elim h1).2; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  have hReset := serializeTx_resets_runtime c metas signers ix progId
  have hSwapDef : { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId := with_cpi_default hReset.2.2.1
  have h0' : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n0, acc0, ixS, pid0) (serializeTx c metas signers ix progId) := by
    have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ _ h0
    rwa [hSwapDef] at h1
  rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2)] at h0'
  cases h0'
  have hop23 : op = IxOp.tradeWithMatcher := by
    rw [hop]; change (serializeTx c metas signers ix progId).mem _ = _
    simpa [u64_add_0] using (serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) (by omega)).trans hOp23.2
  rw [hop23] at k2
  have hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
    simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth, IxOp.updateOracle,
      IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
      IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.forceClosePair,
      IxOp.resolveMarket, IxOp.claimResolved, IxOp.tombstoneMarket, IxOp.closeAccount, IxOp.sweepSurplus,
      IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using k2
  exact op23_matcher_slotPres hB hPol hCall

/-! ===========================================================================
    SECTION 5: PER-TRANSACTION `commitTx` BRIDGES (ALL 24 OPCODES + OP 23 MATCHER)
    =========================================================================== -/

private theorem mktBirthParamOff_lt {i : Nat} (h : MktBirthParamOff i) : i < MktOff.size.toNat := by
  have hSz : MktOff.size.toNat = 416 := rfl
  rcases h with h | h | h | h | h | h <;> omega

private theorem pflFrozenOff_lt {i : Nat} (h : PflFrozenOff i) : i < PflOff.size.toNat := by
  have hSz : PflOff.size.toNat = 976 := rfl
  rcases h with h | h | h <;> omega

private theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h0 : byteArrayRead a off = byteArrayRead b off)
    (h1 : byteArrayRead a (off + 1) = byteArrayRead b (off + 1))
    (h2 : byteArrayRead a (off + 2) = byteArrayRead b (off + 2))
    (h3 : byteArrayRead a (off + 3) = byteArrayRead b (off + 3)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32; rw [h0, h1, h2, h3]

private theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have e4 := h 4 (by decide); have e5 := h 5 (by decide); have e6 := h 6 (by decide); have e7 := h 7 (by decide)
  simp only [Nat.add_zero] at e0
  rw [byteArrayReadU32_eq_of_bytes e0 e1 e2 e3,
      byteArrayReadU32_eq_of_bytes e4 (by simpa [Nat.add_assoc] using e5) (by simpa [Nat.add_assoc] using e6) (by simpa [Nat.add_assoc] using e7)]

private theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold LeanSVM.Verify.byteArrayReadPubkey
  have g0 := byteArrayReadU64_eq_of_bytes (a := a) (b := b) (off := off) fun k hk => h k (by omega)
  have g1 := byteArrayReadU64_eq_of_bytes (a := a) (b := b) (off := off + 8) fun k hk => by simpa [Nat.add_assoc] using h (8 + k) (by omega)
  have g2 := byteArrayReadU64_eq_of_bytes (a := a) (b := b) (off := off + 16) fun k hk => by simpa [Nat.add_assoc] using h (16 + k) (by omega)
  have g3 := byteArrayReadU64_eq_of_bytes (a := a) (b := b) (off := off + 24) fun k hk => by simpa [Nat.add_assoc] using h (24 + k) (by omega)
  rw [g0, g1, g2, g3]

/-- Lift `DispatchSlotPres` to `commitTx` for any initialized `MAGIC_MARKET` account:
    either it stays `ChainIsInitMarket` with EVERY `MktBirthParamOff` byte unchanged, OR
    it was already `STATUS_TOMBSTONED` and Op 19 permanently closed it (`ChainIsClosedMarket`). -/
private theorem commitTx_mktBirth_or_closed_of_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hGet : c.accts mKey = some a) (hInit : ChainIsInitMarket progId a)
    (hPres : DispatchSlotPres c metas signers ix progId sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ((ChainIsInitMarket progId a' ∧ ∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i) ∨
       (byteArrayRead a.data MktOff.status.toNat = STATUS_TOMBSTONED ∧ ChainIsClosedMarket progId a')) := by
  by_cases hWrt : metaIsWritable metas mKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
    have ⟨hOwnU, hLenU, hCase⟩ := hPres.mktBirthOrClose j hj hnd (by rw [hOr]; exact hInit.1) (by rw [hOr]; exact hInit.2.1) (by rw [hOr]; exact hInit.2.2)
    obtain ⟨a', hA', hOwn', hSz', _, hByte', _, hU32', _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost mKey a hB hGet j hj hkj hnd hWrt hOwnU hLenU
    have hI := slotInfo c metas signers ix progId hB hj hnd
    rcases hCase with hBirth | ⟨hTomb, hClosed⟩
    · have hBytes : ∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i := fun i hi => by
        have hlt := mktBirthParamOff_lt hi
        rw [hByte' i (by rw [hInit.2.1]; exact hlt), hBirth i hlt hi]
        have hb := hI.2.2.2.2.2.2.2.2 i (by rw [hOr, hInit.2.1]; exact hlt)
        rw [hOr] at hb; exact hb
      have hMag' : byteArrayReadU32 a'.data 0 = MAGIC_MARKET := by
        rw [byteArrayReadU32_eq_of_bytes
          (hBytes 0 (Or.inl ⟨by decide, by decide⟩)) (hBytes 1 (Or.inl ⟨by decide, by decide⟩))
          (hBytes 2 (Or.inl ⟨by decide, by decide⟩)) (hBytes 3 (Or.inl ⟨by decide, by decide⟩))]
        exact hInit.2.2
      exact ⟨a', hA', Or.inl ⟨⟨hOwn'.trans hInit.1, hSz'.trans hInit.2.1, hMag'⟩, hBytes⟩⟩
    · rw [hOr] at hTomb
      have hMagC : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED := by
        have h := hU32' 0 (by rw [hInit.2.1]; decide)
        rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h
        exact h.trans hClosed
      exact ⟨a', hA', Or.inr ⟨hTomb, hOwn'.trans hInit.1, hSz'.trans hInit.2.1, hMagC⟩⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨a, by rw [hRO, hGet], Or.inl ⟨hInit, fun _ _ => rfl⟩⟩

/-- Lift `DispatchSlotPres` to `commitTx` for any closed `MAGIC_CLOSED` market account:
    permanently absorbing (exact `owner` and all 416 data bytes unchanged). -/
private theorem commitTx_closedMarket_of_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hGet : c.accts mKey = some a) (hClosed : ChainIsClosedMarket progId a)
    (hPres : DispatchSlotPres c metas signers ix progId sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ChainIsClosedMarket progId a' ∧ a'.data = a.data := by
  obtain ⟨a', hA', hOwn', hData', _⟩ :=
    commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost mKey a hB hGet fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
      have ⟨h1, h2, h3⟩ := hPres.mktClosedAbsorb j hj hnd (by rw [hOr]; exact hClosed.1) (by rw [hOr]; exact hClosed.2.1) (by rw [hOr]; exact hClosed.2.2)
      exact ⟨h1, h2, fun x hx => h3 x (by rw [← hClosed.2.1]; exact hx)⟩
  exact ⟨a', hA', ⟨hOwn'.trans hClosed.1, by rw [hData']; exact hClosed.2.1, by rw [hData']; exact hClosed.2.2⟩, hData'⟩

/-- Lift `DispatchSlotPres` to `commitTx` for any initialized `MAGIC_PORTFOLIO` owned by non-signer `u`. -/
private theorem commitTx_pflFrozen_of_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {u pKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hGet : c.accts pKey = some a) (hInit : ChainIsInitPortfolio progId u a) (hNotSig : u ∉ signers)
    (hPres : DispatchSlotPres c metas signers ix progId sPost) :
    ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧
      ChainIsInitPortfolio progId u a' ∧
      byteArrayReadPubkey a'.data PflOff.matcherCtx.toNat = byteArrayReadPubkey a.data PflOff.matcherCtx.toNat ∧
      (∀ i, PflFrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i) := by
  by_cases hWrt : metaIsWritable metas pKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
    have ⟨hOwnU, hLenU, hFr⟩ := hPres.pflFrozen j hj hnd
      (by rw [hOr]; exact hInit.1) (by rw [hOr]; exact hInit.2.1)
      (by rw [hOr]; exact hInit.2.2.1) (by rw [hOr, hInit.2.2.2]; exact hNotSig)
    obtain ⟨a', hA', hOwn', hSz', _, hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost pKey a hB hGet j hj hkj hnd hWrt hOwnU hLenU
    have hI := slotInfo c metas signers ix progId hB hj hnd
    have hBytes : ∀ i, PflFrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i := fun i hi => by
      have hlt := pflFrozenOff_lt hi
      rw [hByte' i (by rw [hInit.2.1]; exact hlt), hFr i hlt hi]
      have hb := hI.2.2.2.2.2.2.2.2 i (by rw [hOr, hInit.2.1]; exact hlt)
      rw [hOr] at hb; exact hb
    have hMag' : byteArrayReadU32 a'.data 0 = MAGIC_PORTFOLIO := by
      rw [byteArrayReadU32_eq_of_bytes
        (hBytes 0 (Or.inl ⟨by decide, by decide⟩)) (hBytes 1 (Or.inl ⟨by decide, by decide⟩))
        (hBytes 2 (Or.inl ⟨by decide, by decide⟩)) (hBytes 3 (Or.inl ⟨by decide, by decide⟩))]
      exact hInit.2.2.1
    have hOwner' : byteArrayReadPubkey a'.data PflOff.owner.toNat = u := by
      rw [byteArrayReadPubkey_eq_of_bytes (a := a'.data) (b := a.data) (off := PflOff.owner.toNat)
        fun k hk => hBytes _ (Or.inr (Or.inl ⟨by have : PflOff.owner.toNat = 56 := rfl; omega, by have : PflOff.owner.toNat = 56 := rfl; omega⟩))]
      exact hInit.2.2.2
    have hMc' : byteArrayReadPubkey a'.data PflOff.matcherCtx.toNat = byteArrayReadPubkey a.data PflOff.matcherCtx.toNat :=
      byteArrayReadPubkey_eq_of_bytes (a := a'.data) (b := a.data) (off := PflOff.matcherCtx.toNat)
        fun k hk => hBytes _ (Or.inr (Or.inr ⟨by have : PflOff.matcherCtx.toNat = 112 := rfl; omega, by have : PflOff.matcherCtx.toNat = 112 := rfl; omega⟩))
    exact ⟨a', hA', ⟨hOwn'.trans hInit.1, hSz'.trans hInit.2.1, hMag', hOwner'⟩, hMc', hBytes⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨a, by rw [hRO, hGet], hInit, rfl, fun _ _ => rfl⟩

/-- Lift `DispatchSlotPres` to `commitTx` for any initialized `MAGIC_INSURANCE` receipt owned by non-signer `u`. -/
private theorem commitTx_insFrozen_of_slotPres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {u rKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hGet : c.accts rKey = some a) (hInit : ChainIsInitInsReceipt progId u a) (hNotSig : u ∉ signers)
    (hPres : DispatchSlotPres c metas signers ix progId sPost) :
    ∃ a', (commitTx c metas signers sPost).accts rKey = some a' ∧
      ChainIsInitInsReceipt progId u a' ∧ a'.data = a.data ∧
      byteArrayReadU64 a'.data InsOff.shares.toNat = byteArrayReadU64 a.data InsOff.shares.toNat := by
  obtain ⟨a', hA', hOwn', hData', _⟩ :=
    commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost rKey a hB hGet fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
      have ⟨h1, h2, h3⟩ := hPres.insFrozen j hj hnd
        (by rw [hOr]; exact hInit.1) (by rw [hOr]; exact hInit.2.1)
        (by rw [hOr]; exact hInit.2.2.1) (by rw [hOr, hInit.2.2.2]; exact hNotSig)
      exact ⟨h1, h2, fun x hx => h3 x (by rw [← hInit.2.1]; exact hx)⟩
  exact ⟨a', hA', ⟨hOwn'.trans hInit.1, by rw [hData']; exact hInit.2.1, by rw [hData']; exact hInit.2.2.1, by rw [hData']; exact hInit.2.2.2⟩,
    hData', by rw [hData']⟩

/-- **PER-TX Z1 HANDLER THEOREM (ALL 24 OPCODES, EXACT LIFETIME)**:
    On ANY succeeding execution of compiled `Program.dispatch` (`serializeTx`), every initialized
    `MAGIC_MARKET` account either remains `ChainIsInitMarket` with ALL `MktBirthParamOff` bytes
    unchanged, OR was already `STATUS_TOMBSTONED` and Op 19 permanently closed it (`MAGIC_CLOSED`). -/
theorem percolator_dispatch_preserves_mktBirthParams_or_closed
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hGet : c.accts mKey = some a) (hInit : ChainIsInitMarket progId a)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ((ChainIsInitMarket progId a' ∧ ∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i) ∨
       (byteArrayRead a.data MktOff.status.toNat = STATUS_TOMBSTONED ∧ ChainIsClosedMarket progId a')) :=
  commitTx_mktBirth_or_closed_of_slotPres hB hGet hInit (percolator_dispatch_slotPres hB hNeSpl hDisp)

/-- **PER-TX Z1 HANDLER THEOREM (ALL 24 OPCODES, NON-TOMBSTONED MARKETS)**:
    For ANY non-tombstoned initialized `MAGIC_MARKET`, compiled `Program.dispatch` preserves
    `ChainIsInitMarket` AND EVERY byte in `MktBirthParamOff` unconditionally! -/
theorem percolator_dispatch_preserves_mktBirthParams
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hGet : c.accts mKey = some a) (hInit : ChainIsInitMarket progId a)
    (hNotTomb : byteArrayRead a.data MktOff.status.toNat ≠ STATUS_TOMBSTONED)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ChainIsInitMarket progId a' ∧
      (∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i) := by
  obtain ⟨a', hA', hLive | ⟨hTomb, _⟩⟩ := percolator_dispatch_preserves_mktBirthParams_or_closed hB hNeSpl hGet hInit hDisp
  · exact ⟨a', hA', hLive⟩
  · exact absurd hTomb hNotTomb

/-- **PER-TX `MAGIC_CLOSED` ANTI-REVIVAL ABSORPTION (ALL 24 OPCODES)**:
    Once a market is closed by Op 19 (`MAGIC_CLOSED`), NO opcode can ever mutate or revive it. -/
theorem percolator_dispatch_closedMarket_absorbing
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hGet : c.accts mKey = some a) (hClosed : ChainIsClosedMarket progId a)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ChainIsClosedMarket progId a' ∧ a'.data = a.data :=
  commitTx_closedMarket_of_slotPres hB hGet hClosed (percolator_dispatch_slotPres hB hNeSpl hDisp)

/-- **PER-TX Z1 HANDLER THEOREM FOR OP 23 EXTERNAL MATCHERS (`CpiPolicy`)**:
    Op 23 against ANY external matcher satisfying `CpiPolicy progId hCpi` preserves `ChainIsInitMarket`
    and EVERY byte in `MktBirthParamOff` (and never closes a market!). -/
theorem percolator_op23_matcher_preserves_mktBirthParams
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hGet : c.accts mKey = some a) (hInit : ChainIsInitMarket progId a)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ((ChainIsInitMarket progId a' ∧ ∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i) ∨
       (byteArrayRead a.data MktOff.status.toNat = STATUS_TOMBSTONED ∧ ChainIsClosedMarket progId a')) :=
  commitTx_mktBirth_or_closed_of_slotPres hB hGet hInit (percolator_op23_matcher_slotPres hB hPol hOp23 hDisp)

/-- **PER-TX `MAGIC_CLOSED` ABSORPTION FOR OP 23 EXTERNAL MATCHERS**. -/
theorem percolator_op23_matcher_closedMarket_absorbing
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} {mKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hGet : c.accts mKey = some a) (hClosed : ChainIsClosedMarket progId a)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧
      ChainIsClosedMarket progId a' ∧ a'.data = a.data :=
  commitTx_closedMarket_of_slotPres hB hGet hClosed (percolator_op23_matcher_slotPres hB hPol hOp23 hDisp)

/-- **PER-TX U2 HANDLER THEOREM FOR PORTFOLIO `owner` (56..88) & `matcherCtx` (112..144) (ALL 24 OPCODES)**:
    When `u ∉ signers`, compiled `Program.dispatch` NEVER mutates `PflOff.owner`, `PflOff.matcherCtx`,
    `PflOff.dex`, or `PflOff.magic` on `u`'s initialized `MAGIC_PORTFOLIO`. -/
theorem percolator_dispatch_preserves_pfl_owner_and_matcherCtx
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {u pKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hGet : c.accts pKey = some a) (hInit : ChainIsInitPortfolio progId u a) (hNotSig : u ∉ signers)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧
      ChainIsInitPortfolio progId u a' ∧
      byteArrayReadPubkey a'.data PflOff.matcherCtx.toNat = byteArrayReadPubkey a.data PflOff.matcherCtx.toNat ∧
      (∀ i, PflFrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i) :=
  commitTx_pflFrozen_of_slotPres hB hGet hInit hNotSig (percolator_dispatch_slotPres hB hNeSpl hDisp)

/-- **PER-TX U2 HANDLER THEOREM FOR PORTFOLIO `owner` & `matcherCtx` (OP 23 EXTERNAL MATCHER)**. -/
theorem percolator_op23_matcher_preserves_pfl_owner_and_matcherCtx
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} {u pKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hGet : c.accts pKey = some a) (hInit : ChainIsInitPortfolio progId u a) (hNotSig : u ∉ signers)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧
      ChainIsInitPortfolio progId u a' ∧
      byteArrayReadPubkey a'.data PflOff.matcherCtx.toNat = byteArrayReadPubkey a.data PflOff.matcherCtx.toNat ∧
      (∀ i, PflFrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i) :=
  commitTx_pflFrozen_of_slotPres hB hGet hInit hNotSig (percolator_op23_matcher_slotPres hB hPol hOp23 hDisp)

/-- **PER-TX U2 HANDLER THEOREM FOR INSURANCE RECEIPT `owner` (16..48) & `shares` (80..88) (ALL 24 OPCODES)**:
    When `u ∉ signers`, compiled `Program.dispatch` NEVER mutates ANY byte of `u`'s `MAGIC_INSURANCE`
    receipt (note: `InsOff.owner = 16`, bytes `16..48`; `InsOff.shares = 80`, bytes `80..88`). -/
theorem percolator_dispatch_preserves_ins_owner_and_shares
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {u rKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hGet : c.accts rKey = some a) (hInit : ChainIsInitInsReceipt progId u a) (hNotSig : u ∉ signers)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts rKey = some a' ∧
      ChainIsInitInsReceipt progId u a' ∧ a'.data = a.data ∧
      byteArrayReadU64 a'.data InsOff.shares.toNat = byteArrayReadU64 a.data InsOff.shares.toNat :=
  commitTx_insFrozen_of_slotPres hB hGet hInit hNotSig (percolator_dispatch_slotPres hB hNeSpl hDisp)

/-- **PER-TX U2 HANDLER THEOREM FOR INSURANCE RECEIPT `owner` & `shares` (OP 23 EXTERNAL MATCHER)**. -/
theorem percolator_op23_matcher_preserves_ins_owner_and_shares
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} {u rKey : Pubkey} {a : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hGet : c.accts rKey = some a) (hInit : ChainIsInitInsReceipt progId u a) (hNotSig : u ∉ signers)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ a', (commitTx c metas signers sPost).accts rKey = some a' ∧
      ChainIsInitInsReceipt progId u a' ∧ a'.data = a.data ∧
      byteArrayReadU64 a'.data InsOff.shares.toNat = byteArrayReadU64 a.data InsOff.shares.toNat :=
  commitTx_insFrozen_of_slotPres hB hGet hInit hNotSig (percolator_op23_matcher_slotPres hB hPol hOp23 hDisp)

/-! ===========================================================================
    SECTION 6: UNCONDITIONAL `PercolatorBoundedTrace` LIFTS & CONCRETE U2 INSTANTIATIONS
    =========================================================================== -/

private theorem maxFrontBps_eq_of_birth {a b : ByteArray}
    (h : ∀ i, MktBirthParamOff i → byteArrayRead a i = byteArrayRead b i) :
    LeanSVM.Verify.byteArrayReadU16 a MktOff.maxFrontBps.toNat =
      LeanSVM.Verify.byteArrayReadU16 b MktOff.maxFrontBps.toNat := by
  unfold LeanSVM.Verify.byteArrayReadU16
  rw [show MktOff.maxFrontBps.toNat = 6 from rfl,
    h 6 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
    h 7 (Or.inr (Or.inl ⟨by decide, by decide⟩))]

/-- **Z1 UNCONDITIONAL LIFETIME BIRTH-PARAMETER IMMUTABILITY OVER `PercolatorBoundedTrace`**
    (**ZERO `hHandlerFrozen`, ZERO `ChainWatchInv`, ZERO `hPosShares`!**):
    For ANY initialized `MAGIC_MARKET` account `mKey'` and ANY multi-tx `PercolatorBoundedTrace`
    (arbitrary ticks, external txs, target txs, inbound CPIs, and Op 23 external matchers),
    either `mKey'` remains `ChainIsInitMarket` with EVERY `MktBirthParamOff` byte (including
    `maxFrontBps`) identical to `a₀`, OR it was permanently closed via Op 19 (`MAGIC_CLOSED`)
    and can NEVER be revived! -/
theorem percolator_boundedTrace_z1_birth_params_lifetime_unconditional
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey' : Pubkey)
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts mKey' = some a₀) (hStartInit : ChainIsInitMarket df.percProgId a₀) :
    ∃ aₙ, cₙ.accts mKey' = some aₙ ∧
      ((ChainIsInitMarket df.percProgId aₙ ∧
        (∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
        LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat =
          LeanSVM.Verify.byteArrayReadU16 a₀.data MktOff.maxFrontBps.toNat) ∨
       ChainIsClosedMarket df.percProgId aₙ) := by
  have hInv : ∃ aₙ, cₙ.accts mKey' = some aₙ ∧
      ((ChainIsInitMarket df.percProgId aₙ ∧
        ∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∨
       ChainIsClosedMarket df.percProgId aₙ) := by
    induction hTr with
    | refl => exact ⟨a₀, hStart, Or.inl ⟨hStartInit, fun _ _ => rfl⟩⟩
    | @step c1 c2 _ hStep ih =>
      obtain ⟨a1, hGet1, hSt1⟩ := ih
      have hStepDispatch : ∀ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
          AgaveTxBounds c1 metas signers ix →
          ∃ a2, (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix).accts mKey' = some a2 ∧
            ((ChainIsInitMarket df.percProgId a2 ∧
              ∀ i, MktBirthParamOff i → byteArrayRead a2.data i = byteArrayRead a₀.data i) ∨
             ChainIsClosedMarket df.percProgId a2) := fun metas signers ix hB => by
        unfold executeChainTxn; dsimp only
        cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
        | err _ _ => exact ⟨a1, hGet1, hSt1⟩
        | ok v sPost =>
          cases v
          rcases hSt1 with ⟨hInit1, hEq1⟩ | hClosed1
          · obtain ⟨a2, hA2, ⟨hInit2, hEq2⟩ | ⟨_, hC2⟩⟩ :=
              percolator_dispatch_preserves_mktBirthParams_or_closed hB df.percProgNeSpl hGet1 hInit1 hDisp
            · exact ⟨a2, hA2, Or.inl ⟨hInit2, fun i hi => (hEq2 i hi).trans (hEq1 i hi)⟩⟩
            · exact ⟨a2, hA2, Or.inr hC2⟩
          · obtain ⟨a2, hA2, hC2, _⟩ := percolator_dispatch_closedMarket_absorbing hB df.percProgNeSpl hGet1 hClosed1 hDisp
            exact ⟨a2, hA2, Or.inr hC2⟩
      cases hStep with
      | tick _ hAccts => exact ⟨a1, by rw [hAccts]; exact hGet1, hSt1⟩
      | externalTx hProg _ _ _ =>
        rcases hSt1 with ⟨hInit1, hEq1⟩ | hClosed1
        · obtain ⟨lam', _, hGet2⟩ := hProg mKey' a1 hGet1 hInit1.1
          exact ⟨{ a1 with lamports := lam' }, hGet2, Or.inl ⟨hInit1, hEq1⟩⟩
        · obtain ⟨lam', _, hGet2⟩ := hProg mKey' a1 hGet1 hClosed1.1
          exact ⟨{ a1 with lamports := lam' }, hGet2, Or.inr hClosed1⟩
      | targetTx metas signers ix _ hB => exact hStepDispatch metas signers ix hB
      | inboundCpi metas signers ix _ hB => exact hStepDispatch metas signers ix hB
      | matcherTx metas signers ix hCpi hPol hOp23 _ hB =>
        unfold executeChainTxnWithCpi; dsimp only
        cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
        | err _ _ => exact ⟨a1, hGet1, hSt1⟩
        | ok v sPost =>
          cases v
          rcases hSt1 with ⟨hInit1, hEq1⟩ | hClosed1
          · obtain ⟨a2, hA2, ⟨hInit2, hEq2⟩ | ⟨_, hC2⟩⟩ :=
              percolator_op23_matcher_preserves_mktBirthParams hB hPol hOp23 hGet1 hInit1 hDisp
            · exact ⟨a2, hA2, Or.inl ⟨hInit2, fun i hi => (hEq2 i hi).trans (hEq1 i hi)⟩⟩
            · exact ⟨a2, hA2, Or.inr hC2⟩
          · obtain ⟨a2, hA2, hC2, _⟩ :=
              percolator_op23_matcher_closedMarket_absorbing hB hPol hOp23 hGet1 hClosed1 hDisp
            exact ⟨a2, hA2, Or.inr hC2⟩
  obtain ⟨aₙ, hGetN, ⟨hInitN, hEqN⟩ | hClosedN⟩ := hInv
  · exact ⟨aₙ, hGetN, Or.inl ⟨hInitN, hEqN, maxFrontBps_eq_of_birth hEqN⟩⟩
  · exact ⟨aₙ, hGetN, Or.inr hClosedN⟩

/-- **Z1 UNCONDITIONAL BIRTH-PARAMETER IMMUTABILITY FOR ANY LIVE MARKET**
    (**ZERO `hHandlerFrozen`, ZERO `ChainWatchInv`, ZERO `hPosShares`!**):
    If market `mKey'` is still live (`MAGIC_MARKET`) at the end of ANY `PercolatorBoundedTrace`,
    then EVERY byte in `MktBirthParamOff` (and `maxFrontBps`) equals its birth value `a₀`! -/
theorem percolator_boundedTrace_z1_birth_params_if_live
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey' : Pubkey)
    {c₀ cₙ : Chain} {a₀ aₙ : ChainAcct}
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts mKey' = some a₀) (hStartInit : ChainIsInitMarket df.percProgId a₀)
    (hEnd : cₙ.accts mKey' = some aₙ) (hEndLive : byteArrayReadU32 aₙ.data 0 = MAGIC_MARKET) :
    ChainIsInitMarket df.percProgId aₙ ∧
    (∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
    LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat =
      LeanSVM.Verify.byteArrayReadU16 a₀.data MktOff.maxFrontBps.toNat := by
  obtain ⟨aₙ', hGet', hLive | hClosed⟩ :=
    percolator_boundedTrace_z1_birth_params_lifetime_unconditional df tcb mKey' hTr hStart hStartInit
  · rw [hEnd] at hGet'; cases hGet'; exact hLive
  · rw [hEnd] at hGet'; cases hGet'; have hC := hClosed.2.2; rw [hEndLive] at hC; exact absurd hC (by decide)

private theorem extSigner_not_in {isOffCurve : IsOffCurvePda}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u : Pubkey} {signers : List Pubkey}
    (hNotAllowed : ¬ allowedSigners u)
    (hNoInbound : ¬ isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u)
    (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
    u ∉ signers := fun hu =>
  (hSign u hu).elim (fun h => hNotAllowed h.1) fun h =>
    hNoInbound.elim (fun hOn => hOn h.2) (fun hNe => hNe u h.1 rfl)

/-- **U2 PART 2 UNCONDITIONAL PORTFOLIO `owner` (56..88) & `matcherCtx` (112..144) PRESERVATION**
    (**ZERO assumed handler hypotheses, ZERO `hPosShares`!**):
    Across ANY `PercolatorBoundedTrace` where `u` is not an allowed signer (and either on-curve
    `¬ tcb.isOffCurve u` or excluded from `allowedInboundPdas`), EVERY `PflFrozenOff` byte —
    specifically `PflOff.magic` (0..4), `PflOff.dex` (24..56), `PflOff.owner` (56..88), and
    `PflOff.matcherCtx` (112..144) — on `u`'s portfolio `pKey` is NEVER mutated! -/
theorem u2_pfl_matcherCtx_and_owner_preserved
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (u pKey : Pubkey)
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hNotAllowed : ¬ allowedSigners u)
    (hNoInbound : ¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts pKey = some a₀) (hStartInit : ChainIsInitPortfolio df.percProgId u a₀) :
    ∃ aₙ, cₙ.accts pKey = some aₙ ∧
      ChainIsInitPortfolio df.percProgId u aₙ ∧
      byteArrayReadPubkey aₙ.data PflOff.owner.toNat = u ∧
      byteArrayReadPubkey aₙ.data PflOff.matcherCtx.toNat =
        byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat ∧
      (∀ i, PflFrozenOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) := by
  induction hTr with
  | refl => exact ⟨a₀, hStart, hStartInit, hStartInit.2.2.2, rfl, fun _ _ => rfl⟩
  | @step c1 c2 _ hStep ih =>
    obtain ⟨a1, hGet1, hInit1, _, hMc1, hFr1⟩ := ih
    have hStepDisp : ∀ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
        u ∉ signers → AgaveTxBounds c1 metas signers ix →
        ∃ a2, (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix).accts pKey = some a2 ∧
          ChainIsInitPortfolio df.percProgId u a2 ∧
          byteArrayReadPubkey a2.data PflOff.owner.toNat = u ∧
          byteArrayReadPubkey a2.data PflOff.matcherCtx.toNat = byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat ∧
          (∀ i, PflFrozenOff i → byteArrayRead a2.data i = byteArrayRead a₀.data i) := fun metas signers ix hNS hB => by
      unfold executeChainTxn; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
      | err _ _ => exact ⟨a1, hGet1, hInit1, hInit1.2.2.2, hMc1, hFr1⟩
      | ok v sPost =>
        cases v
        obtain ⟨a2, hA2, hInit2, hMc2, hFr2⟩ :=
          percolator_dispatch_preserves_pfl_owner_and_matcherCtx hB df.percProgNeSpl hGet1 hInit1 hNS hDisp
        exact ⟨a2, hA2, hInit2, hInit2.2.2.2, hMc2.trans hMc1, fun i hi => (hFr2 i hi).trans (hFr1 i hi)⟩
    cases hStep with
    | tick _ hAccts => exact ⟨a1, by rw [hAccts]; exact hGet1, hInit1, hInit1.2.2.2, hMc1, hFr1⟩
    | externalTx hProg _ _ _ =>
      obtain ⟨lam', _, hGet2⟩ := hProg pKey a1 hGet1 hInit1.1
      exact ⟨{ a1 with lamports := lam' }, hGet2, hInit1, hInit1.2.2.2, hMc1, hFr1⟩
    | targetTx metas signers ix hSign hB =>
      exact hStepDisp metas signers ix (fun hu => hNotAllowed (hSign u hu).1) hB
    | inboundCpi metas signers ix hSign hB =>
      exact hStepDisp metas signers ix (extSigner_not_in hNotAllowed hNoInbound hSign) hB
    | matcherTx metas signers ix hCpi hPol hOp23 hSign hB =>
      unfold executeChainTxnWithCpi; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
      | err _ _ => exact ⟨a1, hGet1, hInit1, hInit1.2.2.2, hMc1, hFr1⟩
      | ok v sPost =>
        cases v
        obtain ⟨a2, hA2, hInit2, hMc2, hFr2⟩ :=
          percolator_op23_matcher_preserves_pfl_owner_and_matcherCtx hB hPol hOp23 hGet1 hInit1
            (extSigner_not_in hNotAllowed hNoInbound hSign) hDisp
        exact ⟨a2, hA2, hInit2, hInit2.2.2.2, hMc2.trans hMc1, fun i hi => (hFr2 i hi).trans (hFr1 i hi)⟩

/-- **U2 PART 2 UNCONDITIONAL INSURANCE RECEIPT `owner` (16..48) & `shares` (80..88) PRESERVATION**
    (**ZERO assumed handler hypotheses, ZERO `hPosShares`!**):
    Across ANY `PercolatorBoundedTrace` where `u` is not an allowed signer (and either on-curve
    `¬ tcb.isOffCurve u` or excluded from `allowedInboundPdas`), EVERY byte of `u`'s `MAGIC_INSURANCE`
    receipt `rKey` (including `InsOff.owner` at bytes `16..48` and `InsOff.shares` at bytes `80..88`)
    is completely unchanged (hence `InsOff.shares` never decreases)! -/
theorem u2_ins_owner_preserved
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (u rKey : Pubkey)
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hNotAllowed : ¬ allowedSigners u)
    (hNoInbound : ¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts rKey = some a₀) (hStartInit : ChainIsInitInsReceipt df.percProgId u a₀) :
    ∃ aₙ, cₙ.accts rKey = some aₙ ∧
      ChainIsInitInsReceipt df.percProgId u aₙ ∧
      byteArrayReadPubkey aₙ.data InsOff.owner.toNat = u ∧
      (byteArrayReadU64 a₀.data InsOff.shares.toNat).toNat ≤
        (byteArrayReadU64 aₙ.data InsOff.shares.toNat).toNat ∧
      aₙ.data = a₀.data := by
  induction hTr with
  | refl => exact ⟨a₀, hStart, hStartInit, hStartInit.2.2.2, Nat.le_refl _, rfl⟩
  | @step c1 c2 _ hStep ih =>
    obtain ⟨a1, hGet1, hInit1, _, _, hData1⟩ := ih
    have hStepDisp : ∀ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
        u ∉ signers → AgaveTxBounds c1 metas signers ix →
        ∃ a2, (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix).accts rKey = some a2 ∧
          ChainIsInitInsReceipt df.percProgId u a2 ∧
          byteArrayReadPubkey a2.data InsOff.owner.toNat = u ∧
          (byteArrayReadU64 a₀.data InsOff.shares.toNat).toNat ≤ (byteArrayReadU64 a2.data InsOff.shares.toNat).toNat ∧
          a2.data = a₀.data := fun metas signers ix hNS hB => by
      unfold executeChainTxn; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
      | err _ _ => exact ⟨a1, hGet1, hInit1, hInit1.2.2.2, by rw [hData1]; exact Nat.le_refl _, hData1⟩
      | ok v sPost =>
        cases v
        obtain ⟨a2, hA2, hInit2, hData2, _⟩ :=
          percolator_dispatch_preserves_ins_owner_and_shares hB df.percProgNeSpl hGet1 hInit1 hNS hDisp
        have hD := hData2.trans hData1
        exact ⟨a2, hA2, hInit2, hInit2.2.2.2, by rw [hD]; exact Nat.le_refl _, hD⟩
    cases hStep with
    | tick _ hAccts => exact ⟨a1, by rw [hAccts]; exact hGet1, hInit1, hInit1.2.2.2, by rw [hData1]; exact Nat.le_refl _, hData1⟩
    | externalTx hProg _ _ _ =>
      obtain ⟨lam', _, hGet2⟩ := hProg rKey a1 hGet1 hInit1.1
      exact ⟨{ a1 with lamports := lam' }, hGet2, hInit1, hInit1.2.2.2, by rw [hData1]; exact Nat.le_refl _, hData1⟩
    | targetTx metas signers ix hSign hB =>
      exact hStepDisp metas signers ix (fun hu => hNotAllowed (hSign u hu).1) hB
    | inboundCpi metas signers ix hSign hB =>
      exact hStepDisp metas signers ix (extSigner_not_in hNotAllowed hNoInbound hSign) hB
    | matcherTx metas signers ix hCpi hPol hOp23 hSign hB =>
      unfold executeChainTxnWithCpi; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
      | err _ _ => exact ⟨a1, hGet1, hInit1, hInit1.2.2.2, by rw [hData1]; exact Nat.le_refl _, hData1⟩
      | ok v sPost =>
        cases v
        obtain ⟨a2, hA2, hInit2, hData2, _⟩ :=
          percolator_op23_matcher_preserves_ins_owner_and_shares hB hPol hOp23 hGet1 hInit1
            (extSigner_not_in hNotAllowed hNoInbound hSign) hDisp
        have hD := hData2.trans hData1
        exact ⟨a2, hA2, hInit2, hInit2.2.2.2, by rw [hD]; exact Nat.le_refl _, hD⟩

/-- **CONCRETE INSTANTIATION OF `LeanSVM.Verify.signerGatedField_preserved_over_extendedChainTrace`**
    on Percolator `Portfolio` `owner` (56..88) & `matcherCtx` (112..144) — discharges ALL 24 compiled
    opcodes (plus Op 23 under `CpiPolicy`), `hPredOwner`, `hPredLamIndep`, and `hMetricLamIndep`! -/
theorem u2_extendedChainTrace_pfl_owner_matcherCtx_via_generic
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (u pKey mc₀ : Pubkey)
    (hUserOnCurve : ¬ tcb.isOffCurve u) (hUserNoSign : ¬ allowedSigners u)
    (hTxAdmissible : ∀ c metas signers ix hCpi, CpiPolicy df.percProgId hCpi →
      AgaveTxBounds c metas signers ix ∧
      (hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)))
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hTr : ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts pKey = some a₀)
    (hStartInit : ChainIsInitPortfolio df.percProgId u a₀)
    (hStartMc : byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat = mc₀) :
    ∃ aₙ, cₙ.accts pKey = some aₙ ∧
      ChainIsInitPortfolio df.percProgId u aₙ ∧
      byteArrayReadPubkey aₙ.data PflOff.owner.toNat = u ∧
      byteArrayReadPubkey aₙ.data PflOff.matcherCtx.toNat = mc₀ := by
  let pred : ChainAcct → Prop := fun a =>
    ChainIsInitPortfolio df.percProgId u a ∧ byteArrayReadPubkey a.data PflOff.matcherCtx.toNat = mc₀
  obtain ⟨aₙ, hGetN, ⟨hInitN, hMcN⟩, _⟩ :=
    LeanSVM.Verify.signerGatedField_preserved_over_extendedChainTrace
      (progId := df.percProgId) (entrypoint := Program.dispatch)
      (isOffCurve := tcb.isOffCurve) (isProgPda := fun k => k = df.vaultPdaKey)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      u pKey hUserOnCurve hUserNoSign pred (fun _ => 0)
      (fun _ h => h.1.1) (fun _ _ h => h) (fun _ _ => rfl)
      (fun c metas signers ix hCpi sPost a hGet ⟨hInit, hMc⟩ hNotSig hPol _ hDisp => by
        obtain ⟨hB, rfl | hOp23⟩ := hTxAdmissible c metas signers ix hCpi hPol
        · have hReset := serializeTx_resets_runtime c metas signers ix df.percProgId
          have hDef : serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler =
              serializeTx c metas signers ix df.percProgId := with_cpi_default hReset.2.2.1
          rw [hDef] at hDisp
          obtain ⟨a', hA', hInit', hMc', _⟩ :=
            percolator_dispatch_preserves_pfl_owner_and_matcherCtx hB df.percProgNeSpl hGet hInit hNotSig hDisp
          exact ⟨a', hA', ⟨hInit', hMc'.trans hMc⟩, Nat.le_refl _⟩
        · obtain ⟨a', hA', hInit', hMc', _⟩ :=
            percolator_op23_matcher_preserves_pfl_owner_and_matcherCtx hB hPol hOp23 hGet hInit hNotSig hDisp
          exact ⟨a', hA', ⟨hInit', hMc'.trans hMc⟩, Nat.le_refl _⟩)
      hTr hStart ⟨hStartInit, hStartMc⟩
  exact ⟨aₙ, hGetN, hInitN, hInitN.2.2.2, hMcN⟩

/-- **CONCRETE INSTANTIATION OF `LeanSVM.Verify.signerGatedField_preserved_over_extendedChainTrace`**
    on Percolator `InsReceipt` `owner` (16..48) & `shares` (80..88) — discharges ALL 24 compiled
    opcodes (plus Op 23 under `CpiPolicy`), `hPredOwner`, `hPredLamIndep`, and `hMetricLamIndep`! -/
theorem u2_extendedChainTrace_ins_owner_shares_via_generic
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (u rKey : Pubkey)
    (hUserOnCurve : ¬ tcb.isOffCurve u) (hUserNoSign : ¬ allowedSigners u)
    (hTxAdmissible : ∀ c metas signers ix hCpi, CpiPolicy df.percProgId hCpi →
      AgaveTxBounds c metas signers ix ∧
      (hCpi = defaultCpiHandler ∨ (1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)))
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hTr : ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve
      (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts rKey = some a₀)
    (hStartInit : ChainIsInitInsReceipt df.percProgId u a₀) :
    ∃ aₙ, cₙ.accts rKey = some aₙ ∧
      ChainIsInitInsReceipt df.percProgId u aₙ ∧
      byteArrayReadPubkey aₙ.data InsOff.owner.toNat = u ∧
      (byteArrayReadU64 a₀.data InsOff.shares.toNat).toNat ≤
        (byteArrayReadU64 aₙ.data InsOff.shares.toNat).toNat := by
  let sharesMetric : ChainAcct → Nat := fun a => (byteArrayReadU64 a.data InsOff.shares.toNat).toNat
  obtain ⟨aₙ, hGetN, hInitN, hLe⟩ :=
    LeanSVM.Verify.signerGatedField_preserved_over_extendedChainTrace
      (progId := df.percProgId) (entrypoint := Program.dispatch)
      (isOffCurve := tcb.isOffCurve) (isProgPda := fun k => k = df.vaultPdaKey)
      (allowedSigners := allowedSigners) (allowedInboundPdas := allowedInboundPdas)
      u rKey hUserOnCurve hUserNoSign (ChainIsInitInsReceipt df.percProgId u) sharesMetric
      (fun _ h => h.1) (fun _ _ h => h) (fun _ _ => rfl)
      (fun c metas signers ix hCpi sPost a hGet hInit hNotSig hPol _ hDisp => by
        obtain ⟨hB, rfl | hOp23⟩ := hTxAdmissible c metas signers ix hCpi hPol
        · have hReset := serializeTx_resets_runtime c metas signers ix df.percProgId
          have hDef : serializeTxWithCpi c metas signers ix df.percProgId defaultCpiHandler =
              serializeTx c metas signers ix df.percProgId := with_cpi_default hReset.2.2.1
          rw [hDef] at hDisp
          obtain ⟨a', hA', hInit', _, hShEq⟩ :=
            percolator_dispatch_preserves_ins_owner_and_shares hB df.percProgNeSpl hGet hInit hNotSig hDisp
          exact ⟨a', hA', hInit', by dsimp only [sharesMetric]; rw [hShEq]; exact Nat.le_refl _⟩
        · obtain ⟨a', hA', hInit', _, hShEq⟩ :=
            percolator_op23_matcher_preserves_ins_owner_and_shares hB hPol hOp23 hGet hInit hNotSig hDisp
          exact ⟨a', hA', hInit', by dsimp only [sharesMetric]; rw [hShEq]; exact Nat.le_refl _⟩)
      hTr hStart hStartInit
  exact ⟨aₙ, hGetN, hInitN, hInitN.2.2.2, hLe⟩

end Percolator.Verify.Z1BirthParams
