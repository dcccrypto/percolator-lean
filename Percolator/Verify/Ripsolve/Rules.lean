import Percolator.Verify.Ripsolve.Statement

/-! Proof tool, not part of any promise. What each step of a `SolanaM` handler does to the accounts; nothing here knows any program.

`At` says what is known about the machine state during a run: the accounts hold their original bytes with the writes
`ws` applied, headers and instruction are untouched, and only the stack differs otherwise. `Sim r nf` says that the
step result `r` is described by the normal form `nf`. The reader (`Reader.lean`) applies one lemma per primitive. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.HandlerContract.StrictInput (Prefix)

/-- How a run ends. `call ws cells m`: the writes `ws` have happened, a stack buffer at some address `p` holds the words
`cells`, and `m p` is what is left, starting with a call that the reader does not enter. -/
inductive Res (n : Nat) where
  | err (e : UInt64)
  | done (ws : List (Wr n))
  | call (ws : List (Wr n)) (cells : List (Nat × UInt64)) (m : Ptr → SolanaM Unit)

/-- Bytes of account `i` after `ws` (newest first). -/
def dat {n : Nat} (d : ByteArray) (i : Fin n) : List (Wr n) → ByteArray
  | [] => d
  | w :: ws => if w.i = i then patch (dat d i ws) w.off w.bytes else dat d i ws

@[simp] theorem dat_size {n : Nat} (d : ByteArray) (i : Fin n) (ws : List (Wr n)) : (dat d i ws).size = d.size := by
  induction ws with
  | nil => rfl
  | cons w ws ih => unfold dat; split <;> simp [ih]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}

/-- The rights and the bounds that the runtime asks of a write. -/
def Wr.Ok (x : Query.Inputs (Fin n)) (w : Wr n) : Prop :=
  x.writable w.i = true ∧ (x.acct w.i).owner = x.pid ∧ w.off + w.bytes.length ≤ (x.acct w.i).data.size

/-- `a` is a data byte of one of the first `n` accounts. -/
def InData (S : Prefix n c ms sg ix pid) (n : Nat) (a : UInt64) : Prop :=
  ∃ j, ∃ h : j < ms.length, j < n ∧ (dataPtr (S.slots.slotPtr j)).toNat ≤ a.toNat ∧
    a.toNat < (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, h⟩).data.size

abbrev slotp (S : Prefix n c ms sg ix pid) (i : Fin n) : AccountView := S.slots.slotPtr i.val

structure At (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (ws : List (Wr n)) (room : Nat) (t : SvmState) : Prop where
  keep : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → ¬ InData S n a → t.mem a = S.slots.sPre.mem a
  data : ∀ (i : Fin n) (k : Nat), k < ((inp c ms sg ix pid hl).acct i).data.size →
    t.mem (dataPtr (slotp S i) + UInt64.ofNat k) = byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k
  slot : t.slot = c.slot
  sp : room ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t.stackSp.toNat % 8 = 0
  ok : ∀ w ∈ ws, w.Ok (inp c ms sg ix pid hl)

/-- The newest stack buffer: `size` bytes at `p`, holding `cells`. -/
structure Stk (t : SvmState) (p : Ptr) (size : Nat) (cells : List (Nat × UInt64)) : Prop where
  top : p.toNat + size ≤ STACK_MEM_HI.toNat
  sp : t.stackSp = p
  has : ∀ w ∈ cells, t.readU64 (p + UInt64.ofNat w.1) = w.2

/-- Free stack that is guaranteed at a call leaf, so that the callee's buffers cannot wrap around address 0. -/
abbrev callRoom : Nat := 2048

def Sim (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (r : SvmStep Unit) : Res n → Prop
  | .err e => ∃ t, r = .err e t
  | .done ws => ∃ t room, r = .ok () t ∧ At S hl ws room t
  | .call ws cells m => ∃ t room p, r = m p t ∧ At S hl ws room t ∧ callRoom ≤ room ∧ ∃ size, Stk t p size cells

variable {S : Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {ws : List (Wr n)} {room : Nat} {t : SvmState}

/-- The start of a transaction, whatever the programs that it calls do. -/
theorem At.start (S : Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler) (hl : n ≤ ms.length) : At S hl [] 4096 (S.slots.sPreCpi cpi) :=
  ⟨fun _ _ _ => rfl, fun i k hk => (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).data k hk, rfl,
    (by decide : 4096 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat % 8 = 0),
    fun _ h => nomatch h⟩

/-! ### Addresses -/

theorem apart (S : Prefix n c ms sg ix pid) {i j : Fin ms.length} (ne : i ≠ j) (hi : S.slots.nonDup i = true) (hj : S.slots.nonDup j = true) :
    (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size + 10240 ≤ (S.slots.slotPtr j.val).toNat ∨
    (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size + 10240 ≤ (S.slots.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint (b := S.slots) ne hi hj

theorem slot_nat (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat ∧
    (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, h⟩).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
  have f := slotFacts S.slots h nd
  have e : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have b := f.fits
  rw [e] at b
  exact ⟨f.above, b, u64_add_toNat_noWrap (by change _ + 88 < _; omega)⟩

/-- A header byte is not a data byte. -/
theorem hdr_notData (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) {a : UInt64}
    (lo : (S.slots.slotPtr j).toNat ≤ a.toNat) (hi : a.toNat < (S.slots.slotPtr j).toNat + 88) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, lo', hi'⟩
  have nk := S.full ⟨k, hk⟩ kn
  obtain ⟨_, bj, dj⟩ := slot_nat S h nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk nk
  by_cases e : k = j
  · subst e; omega
  · have dis := apart S (i := ⟨k, hk⟩) (j := ⟨j, h⟩) (fun x => e (congrArg Fin.val x)) nk nd
    dsimp only at dis
    omega

/-- Everything after the accounts (instruction, program id) is not a data byte. -/
theorem after_notData (S : Prefix n c ms sg ix pid) {a : UInt64}
    (lo : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ a.toNat) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, lo', hi'⟩
  have v := S.slots.validInput
  have hk' : k < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk
  have nd : (S.slots.specs[k]'hk').isDup = false := S.slots.hNonDup ⟨k, hk⟩ (S.full _ kn)
  have p := v.accPtr_toNat (Nat.le_of_lt hk')
  have p' := v.accPtr_toNat (Nat.le_refl _)
  have st := accOffsetNat_add_stride_le_total hk'
  have ge := CpiCallerFrame.nonDup_stride_ge v hk' nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk (S.full _ kn)
  have len : (S.slots.specs[k]'hk').dataLen.toNat = (S.slots.acct ⟨k, hk⟩).data.size := by
    have e := (txAccSpecs_nonDup_fields c ms sg hk nd).2.2.2.2.2.2
    change (S.slots.specs[k]'hk').dataLen = UInt64.ofNat (S.slots.acct ⟨k, hk⟩).data.size at e
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  change (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 + _ + _ < _ at bk
  change (dataPtr (S.slots.slotPtr k)).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 at dk
  change (accPtr ACC_MEM_LO S.slots.specs S.slots.specs.length).toNat ≤ _ at lo
  unfold totalAccsBytes at st
  omega

/-! ### Reads -/


theorem dec (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) :
    Query.Decodes 0 (inp c ms sg ix pid hl) (Query.slotCursor S.slots (VerifiedHandler.prefixIndex n hl)) S.slots.sPre :=
  Query.decodeSlots S.slots _ (fun i => S.full _ i.isLt) (MemStackOr.refl _ _) (Nat.zero_le _)

theorem slotp_nat (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) :
    STACK_MEM_HI.toNat ≤ (slotp S i).toNat ∧
    (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (slotp S i)).toNat = (slotp S i).toNat + 88 := slot_nat S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt)

theorem At.hdr (h : At S hl ws room t) (i : Fin n) (o : UInt64) (w : Nat) (fit : o.toNat + w ≤ 88) :
    (slotp S i + o).toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat (slotp S i + o) w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi, _⟩ := slotp_nat S hl i
  have e : (slotp S i + o).toNat = (slotp S i).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (hdr_notData S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt) (show (slotp S i).toNat ≤ _ by omega) (show _ < (slotp S i).toNat + 88 by omega))

theorem rd_signer (h : At S hl ws room t) (i : Fin n) :
    AccountView.isSigner (slotp S i) t = .ok ((inp c ms sg ix pid hl).signer i) t := by
  have d := (dec S hl).signer i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsSignerOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_writable (h : At S hl ws room t) (i : Fin n) :
    AccountView.isWritable (slotp S i) t = .ok ((inp c ms sg ix pid hl).writable i) t := by
  have d := (dec S hl).writable i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsWritableOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_size (h : At S hl ws room t) (i : Fin n) :
    AccountView.dataLen (slotp S i) t = .ok (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) t := by
  have d := (dec S hl).size i
  have f := h.hdr i ABI.accDataLenOffset 8 (by decide)
  have e := readU64_eq_of_mem_agree f.1 f.2
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU64 _) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_nonDup (h : At S hl ws room t) (i : Fin n) (e : UInt64) :
    AccountView.requireNonDup (slotp S i) e t = .ok () t := by
  have f := h.hdr i 0 1 (by decide)
  have m := (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).marker
  refine (AccountView.requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
  rw [← m, ← f.2 (slotp S i) (by rw [u64_add_0]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)]

/-- Key-sized operands of `pubkeyEq` and `pubkeyCopy`. -/
theorem key_account (h : At S hl ws room t) (i : Fin n) : readPubkey t (keyPtr (slotp S i)) = (inp c ms sg ix pid hl).key i := by
  have f := h.hdr i ABI.accKeyOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.account i) trivial)
theorem key_owner (h : At S hl ws room t) (i : Fin n) :
    readPubkey t (ownerPtr (slotp S i)) = ((inp c ms sg ix pid hl).acct i).owner := by
  have f := h.hdr i ABI.accOwnerOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.owner i) trivial)

theorem after_nat (S : Prefix n c ms sg ix pid) : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ∧
    (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + ix.size + 32 < 2 ^ 64 := by
  have b := S.slots.hB.2.2
  have p := S.slots.validInput.accPtr_toNat (Nat.le_refl _)
  change (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = _ + 8 + totalAccsBytes _ at p
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 at b
  exact ⟨by rw [p]; exact Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (by omega), by omega⟩

abbrev ixs (S : Prefix n c ms sg ix pid) : LeanSVM.ByteSlice := TxBuilderAuto.ixSlice S.slots

theorem At.after (h : At S hl ws room t) (o w : Nat) (fit : o + w ≤ 8 + ix.size + 32) {p : UInt64}
    (hp : p.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + o) :
    p.toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat p w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi⟩ := after_nat S
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (after_notData S (by omega))

theorem ixp_nat (S : Prefix n c ms sg ix pid) :
    (ixs S).ptr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 := by
  have h := after_nat S
  exact u64_add_toNat_noWrap (b := 8) (show (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 < _ by omega)

theorem key_program (h : At S hl ws room t) : readPubkey t S.slots.progIdPtr = pid := by
  have a := after_nat S
  have p := ixp_nat S
  have e : S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + (8 + ix.size) := by
    change ((ixs S).ptr + UInt64.ofNat ix.size).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
  have f := h.after (8 + ix.size) 32 (by omega) e
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key .program trivial)

theorem rd_ix8 (h : At S hl ws room t) (o : UInt64) (fit : o.toNat + 1 ≤ ix.size) :
    loadU8 (ixs S).ptr o t = .ok (byteArrayRead ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 1 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argByteAt o fit
  change SvmStep.ok (S.slots.sPre.readU8 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU8_eq_of_mem_agree f.2).trans d)
theorem rd_ix64 (h : At S hl ws room t) (o : UInt64) (fit : o.toNat + 8 ≤ ix.size) :
    loadU64 (ixs S).ptr o t = .ok (byteArrayReadU64 ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 8 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argAt o fit
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU64_eq_of_mem_agree f.1 f.2).trans d)

section Data
set_option linter.unusedSectionVars false
variable (h : At S hl ws room t) (i : Fin n) (o : UInt64)
include h
theorem At.span : SpanValid (dataPtr (slotp S i)) (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) ∧
    (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat = ((inp c ms sg ix pid hl).acct i).data.size := by
  have q := slotp_nat S hl i
  exact ⟨(S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).dataSpan, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
theorem At.bytes : ∀ k, k < (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat →
    byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = t.mem (dataPtr (slotp S i) + UInt64.ofNat k) :=
  fun k hk => (h.data i k ((h.span i).2 ▸ hk)).symm
theorem rd_8 (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU8 (dataPtr (slotp S i)) o t = .ok (byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u8_of_mem (h.bytes i) ((h.span i).2.symm ▸ fit)).symm
theorem rd_32 (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU32 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU32 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u32_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem rd_64 (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU64 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU64 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u64_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem key_field (fit : o.toNat + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    readPubkey t (dataPtr (slotp S i) + o) = byteArrayReadPubkey (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat :=
  (rb_pubkey_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
end Data

theorem rd_keyEq {p q : Ptr} {a b : Pubkey} (hp : readPubkey t p = a) (hq : readPubkey t q = b) :
    pubkeyEq p q t = .ok (decide (a = b)) t := (pubkeyEq_ok_iff ..).mpr ⟨by rw [hp, hq], rfl⟩

/-! ### Stores and the clock -/

theorem memReadBytes_len (m : Ptr → UInt8) (p : Ptr) (n : Nat) : (memReadBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [memReadBytes, List.length_cons, ih]
theorem memReadBytes_at (m : Ptr → UInt8) (p : Ptr) {i n : Nat} (hi : i < n) :
    (memReadBytes m p n)[i]? = some (m (p + UInt64.ofNat i)) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [memReadBytes]
    | succ i =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega), u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
      rfl

theorem At.store (h : At S hl ws room t) (i : Fin n) (o : UInt64) {bytes : List UInt8} {t' : SvmState}
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : o.toNat + bytes.length ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (frame : ∀ a, ¬ inSpanNat (dataPtr (slotp S i) + o) bytes.length a → t'.mem a = t.mem a)
    (written : memReadBytes t'.mem (dataPtr (slotp S i) + o) bytes.length = bytes)
    (slot : t'.slot = t.slot) (sp : t'.stackSp = t.stackSp) : At S hl (⟨i, o.toNat, bytes⟩ :: ws) room t' := by
  have li := Nat.lt_of_lt_of_le i.isLt hl
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  have e : (dataPtr (slotp S i) + o).toNat = (slotp S i).toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  refine ⟨fun a la na => ?_, fun j k hk => ?_, slot.trans h.slot, sp ▸ h.sp, ?_⟩
  · refine (frame a fun q => na ⟨i.val, li, i.isLt, ?_⟩).trans (h.keep a la na)
    obtain ⟨q1, q2⟩ := q
    change (dataPtr (slotp S i)).toNat ≤ _ ∧ _ < (dataPtr (slotp S i)).toNat + ((inp c ms sg ix pid hl).acct i).data.size
    omega
  · have lj := Nat.lt_of_lt_of_le j.isLt hl
    obtain ⟨loj, hij, dj⟩ := slotp_nat S hl j
    have ea : (dataPtr (slotp S j) + UInt64.ofNat k).toNat = (slotp S j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    by_cases ne : i = j
    · subst ne
      rw [dat, ite_eq_left rfl]
      dsimp only
      rw [patch_byte (by simpa using hk)]
      have old := h.data i k hk
      rw [byteArrayRead, dite_eq_left (by simpa using hk)] at old
      by_cases ins : o.toNat ≤ k ∧ k < o.toNat + bytes.length
      · have w := memReadBytes_at t'.mem (dataPtr (slotp S i) + o) (i := k - o.toNat) (n := bytes.length) (by omega)
        rw [written] at w
        rw [ite_eq_left ins.1, w, Option.getD_some, u64_add_assoc]
        congr 2
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        omega
      · refine (frame _ fun q => ins ?_).trans (old.trans ?_)
        · obtain ⟨q1, q2⟩ := q; omega
        · split
          · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
    · rw [dat, ite_eq_right ne]
      refine (frame _ fun q => ?_).trans (h.data j k hk)
      obtain ⟨q1, q2⟩ := q
      have dis := apart S (i := ⟨i.val, li⟩) (j := ⟨j.val, lj⟩) (fun x => ne (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
      change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
      omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wr, own, fit⟩
    · exact h.ok w hw

theorem span_write (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) (o : UInt64) (w : Nat)
    (fit : o.toNat + w ≤ ((inp c ms sg ix pid hl).acct i).data.size) : (dataPtr (slotp S i) + o).toNat + w ≤ 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  rw [u64_add_toNat_noWrap (by omega)]; omega

/-- `m` runs without error, returns `v` and leads to a state with writes `ws'`. -/
def Eff {α : Type} (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (m : SolanaM α) (t : SvmState) (v : α)
    (ws' : List (Wr n)) (room' : Nat) : Prop := ∃ t', m t = .ok v t' ∧ At S hl ws' room' t'

section Stores
variable (h : At S hl ws room t) (i : Fin n) (o : UInt64)
  (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
include h wr own
theorem st_8 (v : UInt8) (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU8 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, [v]⟩ :: ws) room := by
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · have : a ≠ dataPtr (slotp S i) + o := fun e => na (e ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
    simp [SvmState.writeU8, this]
  · simp [memReadBytes, SvmState.writeU8]
theorem st_32 (v : UInt32) (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU32 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u32ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 4 fit
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact SymExec.mem_writeU32_of_not_wspan t v (fun x => na ((SymExec.WSpan.iff_inSpanNat sp).mp x))
  · exact (memReadBytes_4_eq_u32ToLeBytes ..).trans (congrArg u32ToLeBytes (readU32_writeU32_same ..))
theorem st_64 (v : UInt64) (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (storeU64 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u64ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 8 fit
  refine ⟨_, rfl, h.store i o wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact mem_writeU64_outside_span t _ a v sp na
  · exact (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..))
end Stores

/-- Stack work: memory above the stack is unchanged. -/
theorem At.stack {t' : SvmState} (h : At S hl ws room t) {room' : Nat} (mem : MemStackOr t t' (fun _ => False))
    (slot : t'.slot = t.slot) (sp : room' ≤ t'.stackSp.toNat ∧ t'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t'.stackSp.toNat % 8 = 0) :
    At S hl ws room' t' := by
  have up : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → t'.mem a = t.mem a := fun a la =>
    mem a (by unfold stackOrRegion; simp only [or_false]; omega)
  refine ⟨fun a la na => (up a la).trans (h.keep a la na), fun i k hk => (up _ ?_).trans (h.data i k hk), slot.trans h.slot, sp, h.ok⟩
  obtain ⟨lo, hi, d⟩ := slotp_nat S hl i
  rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega

/-- The clock read that every program writes out by hand; only the error code differs. -/
def clockWith (E : UInt64 → UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) (E rc)
  loadU64 buf 0

theorem bind_mono {α β : Type} {m : SolanaM α} {f g : α → SolanaM β} {s t : SvmState} {v : β}
    (k : ∀ a s, f a s = .ok v t → g a s = .ok v t) (h : (m >>= f) s = .ok v t) : (m >>= g) s = .ok v t := by
  change (match m s with | .ok a s => f a s | .err e s => .err e s) = _ at h
  change (match m s with | .ok a s => g a s | .err e s => .err e s) = _
  cases e : m s with
  | ok a s => rw [e] at h; exact k a s h
  | err => rw [e] at h; exact h

theorem clockWith_ok {E : UInt64 → UInt64} {s t : SvmState} {v : UInt64} (h : getClockSlot s = .ok v t) : clockWith E s = .ok v t :=
  bind_mono (fun _ _ => bind_mono fun rc _ h => by
    cases e : (rc == 0) with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact (congrArg (fun p => rawLoadU64 p _) (u64_add_0 _)).trans h) h

theorem ef_getClock (h : At S hl ws room t) (r : 41 ≤ room) : Eff S hl getClockSlot t c.slot ws (room - 40) := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  obtain ⟨v, t', x, rfl, sp⟩ := TxForward.fwd_getClockSlot t ⟨by omega, r2⟩ r3
  have e : t'.stackSp.toNat = t.stackSp.toNat - 40 := by
    rw [sp, u64_sub_toNat_noWrap (by change 40 ≤ _; omega)]; rfl
  exact ⟨t', h.slot ▸ x.run, h.stack x.mem x.slotEq (by omega)⟩
theorem ef_clock (E : UInt64 → UInt64) (h : At S hl ws room t) (r : 41 ≤ room) : Eff S hl (clockWith E) t c.slot ws (room - 40) := by
  obtain ⟨t', r, h'⟩ := ef_getClock h r
  exact ⟨t', clockWith_ok r, h'⟩

/-- Logs touch no memory. -/
theorem ef_log64 (h : At S hl ws room t) (a b d e f : UInt64) : Eff S hl (log64 a b d e f) t () ws room :=
  ⟨_, rfl, ⟨h.keep, h.data, h.slot, h.sp, h.ok⟩⟩

/-! ### Header words, block copies, the stack -/

section KeyWords
variable (h : At S hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q)
include h hp
theorem key_w0 (hk : q.toNat = 8) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w0 t := by
  obtain rfl : q = 8 := UInt64.toNat_inj.mp hk
  subst hp; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w0 (key_account h i))
theorem key_w1 (hk : q.toNat = 16) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w1 t := by
  obtain rfl : q = 8 + 8 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w1 (key_account h i))
theorem key_w2 (hk : q.toNat = 24) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w2 t := by
  obtain rfl : q = 8 + 16 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w2 (key_account h i))
theorem key_w3 (hk : q.toNat = 32) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w3 t := by
  obtain rfl : q = 8 + 24 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w3 (key_account h i))
end KeyWords

/-- Copying an account's key into account data. -/
theorem raw_copy (h : At S hl ws room t) (i j : Fin n) {p q : UInt64} {k : Nat} (hp : p = dataPtr (slotp S i) + q) (hk : q.toNat = k)
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (pubkeyCopy p (keyPtr (slotp S j))) t () (⟨i, k, pubkeyToBytes ((inp c ms sg ix pid hl).key j)⟩ :: ws) room := by
  subst hp hk
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  obtain ⟨loj, hij, dj⟩ := slotp_nat S hl j
  have sp := span_write S hl i q 32 fit
  have kj : (keyPtr (slotp S j)).toNat = (slotp S j).toNat + 8 := u64_add_toNat_noWrap (b := 8) (show (slotp S j).toNat + 8 < _ by omega)
  have e : (dataPtr (slotp S i) + q).toNat = (slotp S i).toNat + 88 + q.toNat := by rw [u64_add_toNat_noWrap (by omega)]; omega
  have dis : spansDisjoint (dataPtr (slotp S i) + q) 32 (keyPtr (slotp S j)) 32 := by
    unfold spansDisjoint
    rw [show (32 : UInt64).toNat = 32 from rfl, e, kj]
    by_cases ij : i = j
    · subst ij; omega
    · have li := Nat.lt_of_lt_of_le i.isLt hl
      have lj := Nat.lt_of_lt_of_le j.isLt hl
      have dis := apart S (i := ⟨i.val, li⟩) (j := ⟨j.val, lj⟩) (fun x => ij (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
      change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
      omega
  refine ⟨_, (pubkeyCopy_ok_iff _ _ t _ dis sp (by omega)).mpr rfl, h.store i q wr own fit (fun a na => ?_) ?_ rfl rfl⟩
  · exact mem_writePubkey_outside_span t _ a _ sp na
  · rw [key_account h j]
    exact (memReadBytes_32_eq_pubkeyToBytes _ _).trans (congrArg pubkeyToBytes (readPubkey_writePubkey_same t _ _ sp))

theorem raw_zero (h : At S hl ws room t) (i : Fin n) {p q r count : UInt64} {k m : Nat} (hp : p + r = dataPtr (slotp S i) + q)
    (hk : q.toNat = k) (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (nw : p.toNat + r.toNat + count.toNat * 8 < 2 ^ 64) (hm : count.toNat * 8 = m)
    (fit : k + m ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (CPI.zeroWords p r count) t () (⟨i, k, List.replicate m 0⟩ :: ws) room := by
  subst hk hm
  obtain ⟨u, t', x, _⟩ := TxForward.fwd_zeroWords p r count t nw
  obtain ⟨sp, zero, same⟩ := CPI.zeroWords_exact p r count t t' nw x.run
  have e : (p + r).toNat = p.toNat + r.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨t', x.run, h.store i q wr own (by rw [List.length_replicate]; exact fit) (fun a na => ?_) ?_ x.slotEq sp⟩
  · rw [List.length_replicate, ← hp] at na
    refine same a ?_
    unfold inSpanNat at na
    omega
  · rw [List.length_replicate, ← hp]
    apply List.ext_getElem?
    intro b
    by_cases hb : b < count.toNat * 8
    · rw [memReadBytes_at _ _ hb, List.getElem?_replicate, ite_eq_left hb]
      have : (p + r + UInt64.ofNat b).toNat = p.toNat + r.toNat + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), e]
      rw [zero _ (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by rw [memReadBytes_len]; omega), List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

theorem no_wrap (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) {r w : UInt64} (l : r.toNat + w.toNat * 8 ≤ 10240) :
    (dataPtr (slotp S i)).toNat + r.toNat + w.toNat * 8 < 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  omega

/-- A stack buffer. -/
theorem alloc (h : At S hl ws room t) {sz : UInt64} {s : Nat} (al : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s)
    (r : s + 1 ≤ room) (m8 : s % 8 = 0) :
    ∃ p t', stackAlloc sz t = .ok p t' ∧ At S hl ws (room - s) t' ∧ Stk t' p s [] := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  have e : (t.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = t.stackSp.toNat - s := by
    rw [u64_sub_toNat_noWrap (by omega), al]
  refine ⟨_, _, rfl, h.stack (fun a _ => rfl) rfl (by rw [e]; omega), ⟨by rw [e]; omega, rfl, nofun⟩⟩

/-- A word stored into the stack buffer. -/
theorem push (h : At S hl ws room t) {p q o : Ptr} {size : Nat} {cells : List (Nat × UInt64)} (b : Stk t p size cells) (v : UInt64)
    {k : Nat} (hp : q = p + o) (hk : o.toNat = k) (fit : k + 8 ≤ size)
    (free : cells.all (fun w => Nat.ble (w.1 + 8) k || Nat.ble (k + 8) w.1 && Nat.ble (w.1 + 8) size) = true) :
    ∃ t', rawStoreU64 q v t = .ok () t' ∧ At S hl ws room t' ∧ Stk t' p size ((k, v) :: cells) := by
  subst hp hk
  have top := b.top
  have hi : STACK_MEM_HI.toNat < 2 ^ 60 := by decide
  have e : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨_, rfl, h.stack (fun a na => ?_) rfl h.sp, ⟨top, b.sp, fun w hw => ?_⟩⟩
  · refine mem_writeU64_outside_span t _ a v (by omega) (fun q => na ?_)
    unfold stackOrRegion
    have e8 : (8 : UInt64).toNat = 8 := rfl
    exact .inl (by obtain ⟨q1, q2⟩ := q; omega)
  · rcases List.mem_cons.mp hw with rfl | hw
    · dsimp only; rw [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat ..]; exact readU64_writeU64_same' ..
    · have f := List.all_eq_true.mp free w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at f
      have ew : (p + UInt64.ofNat w.1).toNat = p.toNat + w.1 := u64_add_ofNat_toNat_noWrap (by omega)
      rw [← b.has w hw]
      exact readU64_writeU64_disjoint_span t _ _ v (by omega) (by omega) (by
        unfold spansDisjoint; rw [show (8 : UInt64).toNat = 8 from rfl]; omega)

/-! ### Reading back what was written -/

section Back
variable {d : ByteArray} {i j : Fin n} {o k w : Nat} {bs : List UInt8} {ws : List (Wr n)}
theorem dat_byte_miss (hd : k < o ∨ o + bs.length ≤ k) :
    byteArrayRead (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayRead (dat d i ws) k := by
  rw [dat]; split
  · by_cases hk : k < (dat d i ws).size
    · rw [patch_byte hk, byteArrayRead, dite_eq_left hk]
      split
      · rw [List.getElem?_eq_none (by dsimp only at *; omega)]; rfl
      · rfl
    · rw [byteArrayRead, byteArrayRead, dite_eq_right (by simpa using hk), dite_eq_right hk]
  · rfl
theorem dat_other (ne : j ≠ i) : dat d i (⟨j, o, bs⟩ :: ws) = dat d i ws := by rw [dat, ite_eq_right ne]
theorem miss_8 (hd : k + 1 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayRead (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayRead (dat d i ws) k := dat_byte_miss (by omega)
theorem miss_32 (hd : k + 4 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadU32 (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadU32 (dat d i ws) k :=
  byteArrayReadU32_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem miss_64 (hd : k + 8 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadU64 (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadU64 (dat d i ws) k :=
  byteArrayReadU64_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem miss_key (hd : k + 32 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadPubkey (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadPubkey (dat d i ws) k :=
  byteArrayReadPubkey_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem zero_64 {m : Nat} (fit : k + 8 ≤ d.size) (lo : o ≤ k) (hi : k + 8 ≤ o + m) :
    byteArrayReadU64 (dat d i (⟨i, o, List.replicate m 0⟩ :: ws)) k = 0 := by
  have z : byteArrayReadU64 (dat d i (⟨i, o, List.replicate m 0⟩ :: ws)) k = byteArrayReadU64 ByteArray.empty k :=
    byteArrayReadU64_eq_of_bytes fun x hx => by
      rw [dat, ite_eq_left rfl]; dsimp only
      rw [patch_byte (by simp; omega), ite_eq_left (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      simp [byteArrayRead]
  rw [z]; simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead]
theorem hit_64 {v : UInt64} (fit : o + 8 ≤ d.size) : byteArrayReadU64 (dat d i (⟨i, o, u64ToLeBytes v⟩ :: ws)) o = v := by
  rw [dat, ite_eq_left rfl]; exact Contract.byteArrayReadU64_patch_u64 (by simpa using fit)
theorem hit_8 {v : UInt8} (fit : o + 1 ≤ d.size) : byteArrayRead (dat d i (⟨i, o, [v]⟩ :: ws)) o = v := by
  rw [dat, ite_eq_left rfl]; dsimp only; rw [patch_byte (show o < _ by rw [dat_size]; omega)]; simp
end Back

/-! ### The judgment, one lemma per control construct -/

section Rules
variable {α β : Type} {m : SolanaM α} {f : α → SolanaM Unit} {T T' : Res n} {v : α} {e : UInt64} {C : Prop} [Decidable C]
theorem val_run {f : α → SolanaM Unit} (r : m t = .ok v t) : (m >>= f) t = f v t := by
  show (match m t with | .ok a s => f a s | .err e s => .err e s) = _
  rw [r]
theorem bind_pure (k : Sim S hl (f v t) T) : Sim S hl (((pure v : SolanaM α) >>= f) t) T := k
theorem bind_val (r : m t = .ok v t) (k : Sim S hl (f v t) T) : Sim S hl ((m >>= f) t) T := by
  show Sim S hl (match m t with | .ok a s => f a s | .err e s => .err e s) T
  rw [r]; exact k
theorem bind_eff {ws' : List (Wr n)} {room' : Nat} (r : Eff S hl m t v ws' room')
    (k : ∀ t', At S hl ws' room' t' → Sim S hl (f v t') T) : Sim S hl ((m >>= f) t) T := by
  obtain ⟨t', r, a⟩ := r
  show Sim S hl (match m t with | .ok a s => f a s | .err e s => .err e s) T
  rw [r]; exact k t' a
theorem bind_alloc {f : Ptr → SolanaM Unit} (h : At S hl ws room t) {sz : UInt64} {s room' : Nat}
    (al : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s) (r : s + 1 ≤ room) (m8 : s % 8 = 0) (hr : room - s = room')
    (k : ∀ p t', At S hl ws room' t' → Stk t' p s [] → Sim S hl (f p t') T) : Sim S hl ((stackAlloc sz >>= f) t) T := by
  obtain ⟨p, t', e, a, b⟩ := alloc h al r m8
  show Sim S hl (match stackAlloc sz t with | .ok a s => f a s | .err e s => .err e s) T
  rw [e]; exact k p t' (hr ▸ a) b
theorem bind_push {f : Unit → SolanaM Unit} (h : At S hl ws room t) {p q o : Ptr} {size : Nat} {cells : List (Nat × UInt64)}
    (b : Stk t p size cells) (w : UInt64) {k : Nat} (hp : q = p + o) (hk : o.toNat = k) (fit : k + 8 ≤ size)
    (free : cells.all (fun w => Nat.ble (w.1 + 8) k || Nat.ble (k + 8) w.1 && Nat.ble (w.1 + 8) size) = true)
    (c : ∀ t', At S hl ws room t' → Stk t' p size ((k, w) :: cells) → Sim S hl (f () t') T) :
    Sim S hl ((rawStoreU64 q w >>= f) t) T := by
  obtain ⟨t', e, a, b⟩ := push h b w hp hk fit free
  show Sim S hl (match rawStoreU64 q w t with | .ok a s => f a s | .err e s => .err e s) T
  rw [e]; exact c t' a b
/-- A step that either returns `v` or stops with `e`, in the same state. -/
theorem bind_if (r : m t = if C then .ok v t else .err e t) (k : C → Sim S hl (f v t) T) :
    Sim S hl ((m >>= f) t) (if C then T else .err e) := by
  show Sim S hl (match m t with | .ok a s => f a s | .err e s => .err e s) _
  rw [r]; by_cases hc : C
  · rw [ite_eq_left hc, ite_eq_left hc]; exact k hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨t, rfl⟩
theorem require_if {b : Bool} (hb : (b = true) = C) : SolanaM.require b e t = if C then .ok () t else .err e t := by
  subst hb; cases b
  · rw [ite_eq_right Bool.false_ne_true]; rfl
  · rw [ite_eq_left rfl]; rfl
theorem require_ok {b : Bool} (hb : (b = true) = True) : SolanaM.require b e t = .ok () t := by
  simp only [eq_iff_iff, iff_true] at hb; subst hb; rfl
theorem split_if {D : Prop} [Decidable D] {a b : SolanaM Unit} (hb : D = C) (k : C → Sim S hl (a t) T)
    (k' : ¬ C → Sim S hl (b t) T') : Sim S hl ((if D then a else b) t) (if C then T else T') := by
  subst hb; split
  · exact k ‹_›
  · exact k' ‹_›
theorem split_bind {D : Prop} [Decidable D] {a b : SolanaM α} (hb : D = C) (k : C → Sim S hl ((a >>= f) t) T)
    (k' : ¬ C → Sim S hl ((b >>= f) t) T') : Sim S hl (((if D then a else b) >>= f) t) (if C then T else T') := by
  subst hb; split
  · exact k ‹_›
  · exact k' ‹_›
theorem ite_pick {γ : Type} {D : Prop} [Decidable D] {a b : SolanaM γ} (hb : D = True) : (if D then a else b) = a := by simp [hb]
theorem ite_skip {γ : Type} {D : Prop} [Decidable D] {a b : SolanaM γ} (hb : D = False) : (if D then a else b) = b := by simp [hb]
theorem val_if {D : Prop} [Decidable D] {a b : SolanaM α} {u w : α} (hb : D = C) (ha : C → a t = .ok u t)
    (hb' : ¬ C → b t = .ok w t) : (if D then a else b) t = .ok (if C then u else w) t := by
  subst hb; split
  · exact ha ‹_›
  · exact hb' ‹_›
/-- A join point: both sides only choose the value that the rest `J` starts with. -/
theorem join {D : Prop} [Decidable D] {a b : SolanaM α} {J : α → SolanaM Unit} {u w : α} (hb : D = C) (ha : C → a t = .ok u t)
    (hb' : ¬ C → b t = .ok w t) (k : Sim S hl (J (if C then u else w) t) T) :
    Sim S hl ((if D then a >>= J else b >>= J) t) T := by
  have e : (if D then a >>= J else b >>= J) t = J (if C then u else w) t := by
    subst hb; split
    · exact val_run (ha ‹_›)
    · exact val_run (hb' ‹_›)
  rw [e]; exact k
theorem val_bind {m : SolanaM β} {f : β → SolanaM α} {u : β} (r : m t = .ok u t) (k : f u t = .ok v t) : (m >>= f) t = .ok v t := by
  show (match m t with | .ok a s => f a s | .err e s => .err e s) = _
  rw [r]; exact k
theorem assoc {m : SolanaM β} {g : β → SolanaM α} (k : Sim S hl ((m >>= fun a => g a >>= f) t) T) :
    Sim S hl (((m >>= g) >>= f) t) T := by
  rw [solanaM_bind_assoc]; exact k
theorem unit_right {m : SolanaM Unit} (k : Sim S hl ((m >>= fun _ => pure ()) t) T) : Sim S hl (m t) T := by
  rwa [show (m >>= fun _ => pure ()) = m from solanaM_bind_pure m] at k
theorem ends (h : At S hl ws room t) : Sim S hl ((pure () : SolanaM Unit) t) (.done ws) := ⟨t, room, rfl, h⟩
theorem fails : Sim S hl (SolanaM.fail (α := Unit) e t) (.err e) := ⟨t, rfl⟩
theorem bind_fails : Sim S hl ((SolanaM.fail (α := α) e >>= f) t) (.err e) := ⟨t, rfl⟩
theorem stops {m : Ptr → SolanaM Unit} {p : Ptr} {size : Nat} {cells : List (Nat × UInt64)} (h : At S hl ws room t)
    (k : Stk t p size cells) (r : callRoom ≤ room) : Sim S hl (m p t) (.call ws cells m) := ⟨t, room, p, rfl, h, r, size, k⟩
theorem mulDiv_if (a b d : UInt64) : Math.mulDiv64 a b d t = if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t else .err Err.arithmeticOverflow t := Math.mulDiv64_eval a b d t
end Rules

/-! ### Facts the reader draws from a passed check -/
theorem fact_len {a : Nat} {b : UInt64} (h : UInt64.ofNat a = b) : b.toNat ≤ a := h ▸ (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_le {a : Nat} {b : UInt64} (h : b ≤ UInt64.ofNat a) : b.toNat ≤ a :=
  Nat.le_trans (UInt64.le_iff_toNat_le.mp h) (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_lt {a : Nat} {b : UInt64} (h : b < UInt64.ofNat a) : b.toNat + 1 ≤ a :=
  Nat.le_trans (UInt64.lt_iff_toNat_lt.mp h) (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_or {a b : Nat} {k : Nat} {P Q : Prop} (h : P ∨ Q) (p : P → a ≤ k) (q : Q → b ≤ k) : min a b ≤ k :=
  h.elim (fun x => Nat.le_trans (Nat.min_le_left _ _) (p x)) (fun x => Nat.le_trans (Nat.min_le_right _ _) (q x))
theorem fit_of {a b k : Nat} (h : b ≤ k) (l : Nat.ble a b = true) : a ≤ k := Nat.le_trans (Nat.le_of_ble_eq_true l) h
/-- The account count check of a parser. -/
theorem count_ge (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) {k : UInt64} (l : Nat.ble k.toNat n = true) :
    (k ≤ UInt64.ofNat ms.length) = True := by
  have b := S.bounds.1
  have : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
  exact eq_true (UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Nat.le_trans (Nat.le_of_ble_eq_true l) hl))

/-! ### From the normal form to the committed accounts -/

theorem con_at {x : Query.Inputs (Fin n)} (inj : ∀ i j, x.key i = x.key j → i = j) (db : AccountDb) (i : Fin n) :
    (con x ws).apply db (x.key i) = { db (x.key i) with data := dat (db (x.key i)).data i ws } := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [con, Contract.apply]
    by_cases e : w.i = i
    · rw [ite_eq_left (by rw [e]), ih, dat, ite_eq_left e]
    · rw [ite_eq_right (fun q => e (inj _ _ q).symm), ih, dat, ite_eq_right e]

theorem con_off {x : Query.Inputs (Fin n)} (db : AccountDb) {k : Pubkey} (no : ∀ i, k ≠ x.key i) :
    (con x ws).apply db k = db k := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [con, Contract.apply]; rw [ite_eq_right (no _), ih]

theorem key_inj (S : Prefix n c ms sg ix pid) {i j : Nat} (hi : i < ms.length) (hj : j < ms.length)
    (ni : S.slots.nonDup ⟨i, hi⟩ = true) (nj : S.slots.nonDup ⟨j, hj⟩ = true) (e : ms[i].key = ms[j].key) : i = j :=
  txAccSpecs_nonDup_unique c ms sg hi hj (S.slots.hNonDup ⟨i, hi⟩ ni) (S.slots.hNonDup ⟨j, hj⟩ nj) e
/-- The accounts that a program names have different keys. -/
theorem prefix_inj (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i j : Fin n)
    (e : (inp c ms sg ix pid hl).key i = (inp c ms sg ix pid hl).key j) : i = j :=
  Fin.ext (key_inj S (Nat.lt_of_lt_of_le i.isLt hl) (Nat.lt_of_lt_of_le j.isLt hl) (S.full _ i.isLt) (S.full _ j.isLt) e)

/-- What one account slot of the final memory means: its header is untouched, its bytes are `d`. -/
theorem slot_reads (S : Prefix n c ms sg ix pid) {t : SvmState} {j : Nat} (hj : j < ms.length) (nd : S.slots.nonDup ⟨j, hj⟩ = true)
    (hdr : AccMemUnchanged S.slots.sPre t (S.slots.slotPtr j) 88) {d : ByteArray} (sz : d.size = (S.slots.acct ⟨j, hj⟩).data.size)
    (dat : ∀ k, k < d.size → t.mem (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k) = byteArrayRead d k) :
    readChainAcctFromSlot t ms[j].key (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).executable =
      { S.slots.acct ⟨j, hj⟩ with data := d } := by
  obtain ⟨lo, hi, _⟩ := slot_nat S hj nd
  obtain ⟨_, owner, len, _, _⟩ := S.slots.slot_hdr_info_of_unchanged nd hdr
  have valid : SpanValid (S.slots.slotPtr j) 88 := ⟨lo, by change _ + 88 < _; omega⟩
  have lam := (hdr.readU64 valid (by decide : ABI.accLamportsOffset.toNat + 8 ≤ _)).symm.trans (slotFacts S.slots hj nd).lamports
  have key : (S.slots.acct ⟨j, hj⟩).key = ms[j].key := by
    change (c.acctOrEmpty ms[j].key).key = _
    unfold Chain.acctOrEmpty
    cases q : c.accts ms[j].key with
    | none => rfl
    | some a => exact c.keysConsistent _ _ q
  have b : readByteArray t (dataPtr (S.slots.slotPtr j)) (S.slots.acct ⟨j, hj⟩).data.size = d := by
    rw [← sz]
    apply byteArray_ext_of_read_eq (readByteArray_size ..)
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk]
    exact dat k hk
  unfold readChainAcctFromSlot
  unfold accOwner at owner
  rw [owner, lam, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [b, ← key]

theorem At.encodes (h : At S hl ws room t) :
    Contract.Encodes c ⟨pid, ms, sg⟩ ((con (inp c ms sg ix pid hl) ws).apply c.acctOrEmpty) t := by
  intro j hj _ _ isDup
  have nd : S.slots.nonDup ⟨j, hj⟩ = true := by
    change (!_) = true
    rw [Bool.not_eq_true']; exact isDup
  obtain ⟨lo, hi, d⟩ := slot_nat S hj nd
  have hdr : AccMemUnchanged S.slots.sPre t (S.slots.slotPtr j) 88 := fun a ha => by
    have e88 : (88 : UInt64).toNat = 88 := rfl
    obtain ⟨h1, h2⟩ := ha
    exact (h.keep a (by omega) (hdr_notData S hj nd h1 (by omega))).symm
  by_cases jn : j < n
  · let i : Fin n := ⟨j, jn⟩
    have a := con_at (ws := ws) (x := inp c ms sg ix pid hl) (prefix_inj S hl) c.acctOrEmpty i
    exact (slot_reads S hj nd hdr (dat_size ..) fun k hk => h.data i k (by rw [dat_size] at hk; exact hk)).trans a.symm
  · refine Eq.trans ?_ (con_off (x := inp c ms sg ix pid hl) _ fun i e => jn ((key_inj S hj (Nat.lt_of_lt_of_le i.isLt hl) nd (S.full _ i.isLt) e).symm ▸ i.isLt)).symm
    refine slot_reads S hj nd hdr (d := (S.slots.acct ⟨j, hj⟩).data) rfl fun k hk => ?_
    have ea : (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k).toNat = (S.slots.slotPtr j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    refine (h.keep _ (by omega) ?_).trans ((slotFacts S.slots hj nd).data k hk)
    rintro ⟨q, hq, qn, l1, l2⟩
    obtain ⟨_, bq, dq⟩ := slot_nat S hq (S.full _ qn)
    have dis := apart S (i := ⟨q, hq⟩) (j := ⟨j, hj⟩) (fun x => jn (Fin.mk.inj x ▸ qn)) (S.full _ qn) nd
    dsimp only at dis
    omega

/-- What a whole transaction does, by the normal form of its handler. -/
def TxDoes (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hl : n ≤ ms.length)
    (prog : Ptr → SolanaM Unit) : Res n → Prop
  | .err _ => Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false ∧
      (executeChainTxn c pid prog ms sg ix).accts = c.accts
  | .done ws => Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ∧
      (∀ w ∈ ws, w.Ok (inp c ms sg ix pid hl)) ∧
      (executeChainTxn c pid prog ms sg ix).accts = (con (inp c ms sg ix pid hl) ws).commit ⟨pid, ms, sg⟩ c
  | .call _ _ _ => True

theorem tx_does {prog : Ptr → SolanaM Unit} {T : Res n} (sim : Sim S hl (prog ACC_MEM_LO (S.slots.sPreCpi defaultCpiHandler)) T) :
    TxDoes c ms sg ix pid hl prog T := by
  rw [show S.slots.sPreCpi defaultCpiHandler = serializeTx c ms sg ix pid from serializeTxWithCpi_default ..] at sim
  cases T with
  | err e =>
    obtain ⟨t, r⟩ := sim
    unfold TxDoes executeChainTxn
    dsimp only
    rw [r]; exact ⟨rfl, rfl⟩
  | done ws =>
    obtain ⟨t, room, r, h⟩ := sim
    unfold TxDoes executeChainTxn
    dsimp only
    rw [r]; exact ⟨rfl, h.ok, Contract.commit_eq (s := ⟨pid, ms, sg⟩) h.encodes⟩
  | call => trivial

/-! ### Raw forms used by the reader: any pointer expression that equals base + offset, offsets as plain numbers -/

section Raw
variable (h : At S hl ws room t) (i : Fin n) {p q : UInt64} {k : Nat} (hp : p = dataPtr (slotp S i) + q) (hk : q.toNat = k)
include h hp hk
theorem raw_8 {v : UInt8} (fit : k + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU8 p t = .ok v t := by
  subst hp hk hv; exact rd_8 h i q fit
theorem raw_32 {v : UInt32} (fit : k + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadU32 (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU32 p t = .ok v t := by
  subst hp hk hv; exact rd_32 h i q fit
theorem raw_64 {v : UInt64} (fit : k + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadU64 (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU64 p t = .ok v t := by
  subst hp hk hv; exact rd_64 h i q fit
theorem raw_key {v : Pubkey} (fit : k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadPubkey (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : readPubkey t p = v := by
  subst hp hk hv; exact key_field h i q fit
variable (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
include wr own
theorem raw_st8 (v : UInt8) (fit : k + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (rawStoreU8 p v) t () (⟨i, k, [v]⟩ :: ws) room := by subst hp hk; exact st_8 h i q wr own v fit
theorem raw_st32 (v : UInt32) (fit : k + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (rawStoreU32 p v) t () (⟨i, k, u32ToLeBytes v⟩ :: ws) room := by subst hp hk; exact st_32 h i q wr own v fit
theorem raw_st64 (v : UInt64) (fit : k + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S hl (rawStoreU64 p v) t () (⟨i, k, u64ToLeBytes v⟩ :: ws) room := by subst hp hk; exact st_64 h i q wr own v fit
end Raw

section RawIx
variable (h : At S hl ws room t) {p q : UInt64} {k : Nat} (hp : p = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + q) (hk : q.toNat = k)
include h hp hk
theorem raw_ix8 {v : UInt8} (fit : k + 1 ≤ ix.size) (hv : byteArrayRead ix k = v) : rawLoadU8 p t = .ok v t := by
  subst hp hk hv; exact rd_ix8 h q fit
theorem raw_ix64 {v : UInt64} (fit : k + 8 ≤ ix.size) (hv : byteArrayReadU64 ix k = v) : rawLoadU64 p t = .ok v t := by
  subst hp hk hv; exact rd_ix64 h q fit
end RawIx

theorem off0 (p : UInt64) : p = p + 0 := (u64_add_0 p).symm

/-! Parser steps on the untouched input. -/
variable (cpi : VerifyCpiHandler)
theorem num_accounts (S : Prefix n c ms sg ix pid) : Input.numAccounts ACC_MEM_LO (S.slots.sPreCpi cpi) = .ok (UInt64.ofNat ms.length) (S.slots.sPreCpi cpi) := by
  have e := (S.slots.validInputWithCpi cpi).numAccsEq
  rw [TxSlotBundle.specs, txAccSpecs_length] at e
  exact congrArg (SvmStep.ok · _) e
theorem next_at (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (k : Nat) (l : Nat.ble (k + 1) n = true) :
    AccountView.nextCursor (S.slots.slotPtr k) (S.slots.sPreCpi cpi) = .ok (S.slots.slotPtr (k + 1)) (S.slots.sPreCpi cpi) :=
  S.slots.nextCursor_at_cpi cpi (Nat.le_trans (Nat.le_of_ble_eq_true l) hl)
theorem skip_ok (S : Prefix n c ms sg ix pid) {k : Nat} (hk : k ≤ ms.length) :
    Input.skipAccounts (S.slots.slotPtr k) (UInt64.ofNat (ms.length - k)) (S.slots.sPreCpi cpi) =
      .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := by
  have h := (S.slots.validInputWithCpi cpi).skipAccounts_valid k (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk)
  unfold TxSlotBundle.specs at h; rw [txAccSpecs_length] at h; exact h
theorem skip_at (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (k : Nat) {d : UInt64} (hd : d.toNat = k) (l : Nat.ble k n = true) :
    Input.skipAccounts (S.slots.slotPtr k) (UInt64.ofNat ms.length - d) (S.slots.sPreCpi cpi) =
      .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := by
  have b := S.bounds.1
  have : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
  have kl : k ≤ ms.length := Nat.le_trans (Nat.le_of_ble_eq_true l) hl
  have e : (UInt64.ofNat ms.length).toNat = ms.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have : UInt64.ofNat ms.length - d = UInt64.ofNat (ms.length - k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), e, hd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [this]; exact skip_ok cpi S kl
theorem skip_all (S : Prefix n c ms sg ix pid) : Input.skipAccounts (S.slots.slotPtr 0) (UInt64.ofNat ms.length) (S.slots.sPreCpi cpi) =
    .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := skip_ok cpi S (Nat.zero_le _)
theorem ix_len (S : Prefix n c ms sg ix pid) :
    rawLoadU64 (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) = .ok (UInt64.ofNat ix.size) (S.slots.sPreCpi cpi) :=
  congrArg (SvmStep.ok · _) (S.slots.validInputWithCpi cpi).ixLenEq

theorem run_eq {m m' : SolanaM Unit} {T : Res n} (e : m = m') (k : Sim S hl (m' t) T) : Sim S hl (m t) T := e ▸ k
theorem run_congr {γ : Type} {a b : γ} (e : a = b) (f : γ → SolanaM Unit) {T : Res n} (k : Sim S hl (f b t) T) : Sim S hl (f a t) T := e ▸ k
theorem require_no {b : Bool} {e : UInt64} {f : Unit → SolanaM Unit} (hb : (b = true) = False) :
    Sim S hl ((SolanaM.require b e >>= f) t) (.err e) := by
  cases b
  · exact ⟨t, rfl⟩
  · simp at hb
theorem first_ptr (S : Prefix n c ms sg ix pid) : Input.firstAccount ACC_MEM_LO = S.slots.slotPtr 0 :=
  (by unfold TxSlotBundle.slotPtr accPtr; rw [show accOffsetNat S.slots.specs 0 = 0 by cases S.slots.specs <;> rfl]; exact (u64_add_0 _).symm)
theorem add_off {a b B o : UInt64} (h : a = B + o) : a + b = B + (o + b) := by rw [h, u64_add_assoc]

section Refusals
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
/-! ### Account lists that a program refuses: too short, or a repeated account among the first `n` -/

/-- Any bounded transaction can be read with no premise on its accounts. -/
theorem anyone (b : AgaveTxBounds c ms sg ix) : Prefix 0 c ms sg ix pid := ⟨b, by simp⟩

def guards {α : Type} (p : Nat → Ptr) (e : UInt64) (next : SolanaM α) : List Nat → SolanaM α
  | [] => next
  | i :: is => AccountView.requireNonDup (p i) e >>= fun _ => guards p e next is

theorem fails_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {t : SvmState} {e : UInt64} (h : m t = .err e t) : (m >>= f) t = .err e t := by
  change (match m t with | .ok a s => f a s | .err e s => .err e s) = _; rw [h]

theorem guards_fail {α : Type} {S : Prefix 0 c ms sg ix pid} {cpi : VerifyCpiHandler} {e : UInt64} {next : SolanaM α} {n : Nat} (al : StrictInput.Aliased n ms) :
    guards S.slots.slotPtr e next (List.range n) (S.slots.sPreCpi cpi) = .err e (S.slots.sPreCpi cpi) := by
  have some_ : ¬ ∀ i ∈ List.range n, (S.slots.sPreCpi cpi).mem (S.slots.slotPtr i) = ABI.nonDupMarker := fun all => al (by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_map, List.length_take] at hi hj
    have full (k : Nat) (h : k < n ∧ k < ms.length) :=
      nonDup_of_marker_on_validInput (S.slots.validInputWithCpi cpi) (k := k) (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h.2)
        (all _ (List.mem_range.mpr h.1))
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega) (Nat.ne_of_lt lt) (full i (by omega)) (full j (by omega)))
  generalize List.range n = is at some_
  induction is with
  | nil => exact absurd (by simp) some_
  | cons i is ih =>
    rw [guards]
    by_cases hi : (S.slots.sPreCpi cpi).mem (S.slots.slotPtr i) = ABI.nonDupMarker
    · rw [CheckedDispatch.bind_ok ((AccountView.requireNonDup_ok_iff _ e _ _).mpr ⟨hi, rfl⟩)]
      exact ih fun h => some_ (List.forall_mem_cons.mpr ⟨hi, h⟩)
    · exact fails_bind (requireNonDup_rejects_dup_preserves_state _ _ _ hi)

theorem count_no {S : Prefix 0 c ms sg ix pid} (cpi : VerifyCpiHandler) {k : UInt64} (short : ms.length < k.toNat) {α : Type} {e : UInt64} {g : UInt64 → SolanaM α} :
    (Input.numAccounts ACC_MEM_LO >>= fun num => SolanaM.require (num >= k) e >>= fun _ => g num) (S.slots.sPreCpi cpi) = .err e (S.slots.sPreCpi cpi) := by
  have b : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt S.bounds.1 (by decide)
  rw [CheckedDispatch.bind_ok (num_accounts cpi S)]
  refine fails_bind ((require_if (C := False) (eq_false ?_)).trans (ite_eq_right not_false))
  rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt b]
  omega

set_option hygiene false in
macro "parser_rejects " n:num p:ident u:ident v:ident s:ident d:ident : command => `(
  theorem $s {S : Prefix 0 c ms sg ix pid} (cpi : VerifyCpiHandler) (e : UInt64) (short : ms.length < $n) :
      $p ACC_MEM_LO e (S.slots.sPreCpi cpi) = .err Err.notEnoughAccountKeys (S.slots.sPreCpi cpi) := by
    unfold $p $u
    simp only [bind_assoc]
    exact count_no cpi short
  theorem $d {S : Prefix 0 c ms sg ix pid} (cpi : VerifyCpiHandler) (e : UInt64) (l : $n ≤ ms.length) (al : StrictInput.Aliased $n ms) :
      $p ACC_MEM_LO e (S.slots.sPreCpi cpi) = .err e (S.slots.sPreCpi cpi) := by
    unfold $p
    rw [CheckedDispatch.bind_ok ($v (S.slots.validInputWithCpi cpi) (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using l))]
    exact guards_fail (S := S) (next := pure _) al)
open ValidSerializedInput in
parser_rejects 1 Input.parseStrict1 Input.parse1 parse1_valid short1 twice1
open ValidSerializedInput in
parser_rejects 2 Input.parseStrict2 Input.parse2 parse2_valid short2 twice2
open ValidSerializedInput in
parser_rejects 3 Input.parseStrict3 Input.parse3 parse3_valid short3 twice3
open ValidSerializedInput in
parser_rejects 4 Input.parseStrict4 Input.parse4 parse4_valid short4 twice4
open ValidSerializedInput in
parser_rejects 7 Input.parseStrict7 Input.parse7 parse7_valid short7 twice7

theorem bind_rejects {S : Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {t : SvmState} {e : UInt64}
    (r : m t = .err e t) : Sim S hl ((m >>= f) t) (.err e) := ⟨t, fails_bind r⟩
def Errs (T : Res n) : Prop := ∃ e, T = .err e
theorem errs_err {e : UInt64} : Errs (.err e : Res n) := ⟨e, rfl⟩
theorem errs_ite {C : Prop} [Decidable C] {T T' : Res n} (a : Errs T) (b : Errs T') : Errs (if C then T else T') := by split <;> assumption
/-- A run that only has error leaves. -/
theorem refused {S : Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {r : SvmStep Unit} {T : Res n} (h : Errs T) (s : Sim S hl r T) : ∃ e t, r = .err e t := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, s⟩
theorem split_refused {n : Nat} {P : Prop} (a : ms.length < n → P) (b : n ≤ ms.length → StrictInput.Aliased n ms → P) :
    (ms.length < n ∨ n ≤ ms.length ∧ StrictInput.Aliased n ms) → P := fun h => h.elim a fun h => b h.1 h.2
end Refusals
end Ripsolve.Any
