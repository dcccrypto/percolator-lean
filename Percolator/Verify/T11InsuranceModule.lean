/-
  Percolator.Verify.T11InsuranceModule
  Formally verifies `Percolator.InsuranceModule` (`insurance_module.so`) and proves the
  headline unconditional worst-case LP cash-floor trace theorem across arbitrary interleaved
  Core + InsuranceModule transitions (deposits, donations, panic withdrawals, bounded
  `maxFrontBps` fronting, senior repayments, and terminal bankruptcy `ResolveMarket`).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat/recDepth bumps, 0 warnings.
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.Spec
import Percolator.InsuranceModule

namespace Percolator.Verify.T11

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify

/-! ### Section 1: `DoStep` Peeling & Agave CPI PDA-Certification Helpers -/

/-- Pointer range `[p, p + len)` resides in Agave account/input memory (`≥ STACK_MEM_HI`) without 64-bit wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 64

private theorem inAccMem_sub {p off : UInt64} {len w : Nat}
    (hM : inAccMem p len) (hFit : off.toNat + w ≤ len) : inAccMem (p + off) w := by
  have hAdd := u64_add_toNat_noWrap (a := p) (b := off) (by have := hM.2; omega)
  exact ⟨by have := hM.1; omega, by have := hM.2; omega⟩

private theorem peel_parseIx {β : Type} {input : Ptr} {f : _ → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n acc0 ix progId, parseIxOnly input s = .ok (n, acc0, ix, progId) s ∧ f (n, acc0, ix, progId) s = .ok r s' := by
  rcases (do_bind_pure_ok_iff (PureM.parseIxOnly input) f r s s').mp h with ⟨⟨n, a, ix, p⟩, h1, k1⟩; exact ⟨n, a, ix, p, h1, k1⟩

private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') : ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' :=
  (do_bind_pure_ok_iff (PureM.nextCursor a) f r s s').mp h

private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := (do_require_bind_ok c err f r s s').mp h

private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU8_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU32_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_readU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_raw64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases do_rawReadU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (InsuranceModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1

private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_notSigner {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require (!b) err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) = 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨by simpa using hb, k2⟩

private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1; exact ⟨of_decide_eq_true heq, k2⟩

private theorem peel_checkInsPool {β : Type} {pool : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkInsPool pool progId >>= f) s = .ok r s') :
    accOwner s pool = readPubkey s progId ∧ InsPoolOff.size.toNat ≤ (s.readU64 (pool + ABI.accDataLenOffset)).toNat ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧ f () s = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold checkInsPool AccountView.dataLen at h1
  have ⟨hOwn, h1⟩ := peel_keyEq h1; have ⟨hLenB, h1⟩ := peel_req (peel_raw64 h1)
  rcases (do_bind_ok_iff ..).mp h1 with ⟨_, _, hm, hr⟩
  rcases do_readU32_ok hm with ⟨rfl, rfl⟩; rcases (do_require_ok_iff ..).mp hr with ⟨hMagB, rfl⟩
  exact ⟨hOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenB), beq_iff_eq.mp hMagB, k1⟩

private theorem peel_store8 {β : Type} {b o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU8 b o v >>= f) s = .ok r s') : f () (s.writeU8 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU8_ok_iff] at h1; subst h1; exact k1

private theorem peel_store32 {β : Type} {b o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU32 b o v >>= f) s = .ok r s') : f () (s.writeU32 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU32_ok_iff] at h1; subst h1; exact k1

private theorem peel_store64 {β : Type} {b o v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU64 b o v >>= f) s = .ok r s') : f () (s.writeU64 (b + o) v) = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU64_ok_iff] at h1; subst h1; exact k1

private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢; exact h

private theorem pubkeyCopy_stackSp (dst src : Ptr) (s s' : SvmState) (h : pubkeyCopy dst src s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h; simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩; rfl

private theorem zeroWords_stackSp (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' → s'.stackSp = s.stackSp from this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok; exact congrArg SvmState.stackSp hok.2
  | succ k ih =>
    intro o nw hnw s s' hok; have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) (s.writeU64 (base + o) 0) s' (peel_store64 hok)

private theorem readBytes_eq_of_memEq {s1 s2 : SvmState} :
    ∀ (n : Nat) (p : UInt64), p.toNat + n ≤ 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → s1.mem x = s2.mem x) → s1.readBytes p n = s2.readBytes p n
  | 0, _, _, _ => rfl
  | 1, p, _, hEq => by simp [SvmState.readBytes, SvmState.readU8, hEq p (Nat.le_refl _) (by omega)]
  | k + 2, p, hNW, hEq => by
    simp only [SvmState.readBytes, SvmState.readU8]; rw [hEq p (Nat.le_refl _) (by omega)]; congr 1
    have hP1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
    exact readBytes_eq_of_memEq (k + 1) (p + 1) (by omega) (fun x hLo hHi => hEq x (by omega) (by omega))

private theorem cpiBuf_add {buf : UInt64} {sz : Nat}
    (hB : buf.toNat + sz ≤ STACK_MEM_HI.toNat) (k : UInt64) (kn : Nat) (hk : k.toNat = kn) (hle : kn ≤ sz) :
    (buf + k).toNat = buf.toNat + kn := by
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  rw [u64_add_toNat_noWrap (by omega), hk]

private theorem peel_writeMeta_s {β : Type} {ptr : Ptr} {acc : AccountView} {w sg : UInt8}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 16 ≤ 2 ^ 64)
    (h : (CPI.writeMeta ptr acc w sg >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = AccountView.keyPtr acc ∧ s1.mem (ptr + 8) = w ∧ s1.mem (ptr + 9) = sg ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 10 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeMeta_ok_spec ptr acc w sg s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2, k1⟩

private theorem peel_writeAccInfo_s {β : Type} {ptr : Ptr} {acc : AccountView}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 56 ≤ 2 ^ 64)
    (h : (CPI.writeAccountInfo ptr acc >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = AccountView.keyPtr acc ∧ s1.readU64 (ptr + 8) = acc + ABI.accLamportsOffset ∧
      s1.readU64 (ptr + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
      s1.readU64 (ptr + 24) = AccountView.dataPtr acc ∧ s1.readU64 (ptr + 32) = AccountView.ownerPtr acc ∧
      s1.mem (ptr + 48) = s.mem (acc + ABI.accIsSignerOffset) ∧
      s1.mem (ptr + 49) = s.mem (acc + ABI.accIsWritableOffset) ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 51 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeAccountInfo_ok_spec ptr acc s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2, k1⟩

private theorem peel_writeInst_s {β : Type} {ptr pk mp nm dp dl : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState} (hNW : ptr.toNat + 40 ≤ 2 ^ 64)
    (h : (CPI.writeInstruction ptr pk mp nm dp dl >>= f) s = .ok r s') :
    ∃ s1, s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      s1.readU64 ptr = pk ∧ s1.readU64 (ptr + 8) = mp ∧ s1.readU64 (ptr + 16) = nm ∧
      s1.readU64 (ptr + 24) = dp ∧ s1.readU64 (ptr + 32) = dl ∧
      (∀ x : UInt64, ¬ inSpanNat ptr 40 x → s1.mem x = s.mem x) ∧ f () s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hW, k1⟩
  have hS := writeInstruction_ok_spec ptr pk mp nm dp dl s s1 hNW hW
  exact ⟨s1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2, k1⟩

private theorem writeInsPoolPdaSeeds_ok {sbuf mktKeyPtr : Ptr} {bump : UInt8} {ret : Ptr} {s s' : SvmState}
    (hSbufNe : sbuf ≠ 0) (hB : sbuf.toNat + 80 ≤ STACK_MEM_HI.toNat) (hMktMem : inAccMem mktKeyPtr 32)
    (h : writeInsPoolPdaSeeds sbuf mktKeyPtr bump s = .ok ret s') :
    ret = sbuf + 64 ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 80 x → s'.mem x = s.mem x) ∧
    s'.readU64 (sbuf + 64) = sbuf + 16 ∧ s'.readU64 (sbuf + 72) = 3 ∧
    decodeSignerSeedGroup s'.mem (sbuf + 16) 3 =
      some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s mktKeyPtr) ++ [bump]) := by
  unfold writeInsPoolPdaSeeds at h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  replace h := peel_store64 h; replace h := peel_store8 h
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h; replace h := peel_store64 h
  rcases (do_pure_ok_iff ..).mp h with ⟨rfl, hs'⟩; subst hs'
  have hAdd : ∀ k : UInt64, k.toNat ≤ 80 → (sbuf + k).toNat = sbuf.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have hFlat : ∀ (st : SvmState) (k v : UInt64), k.toNat + 8 ≤ 80 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 80 x → (st.writeU64 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU64_outside_span st _ x v (by rw [hAdd k (by omega)]; omega)
      (fun hin => hx ⟨by have := hin.1; rw [hAdd k (by omega)] at this; omega,
                      by have := hin.2; rw [hAdd k (by omega)] at this; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have hFlat8 : ∀ (st : SvmState) (k : UInt64) (v : UInt8), k.toNat < 80 →
      ∀ x : UInt64, ¬ inSpanNat sbuf 80 x → (st.writeU8 (sbuf + k) v).mem x = st.mem x :=
    fun st k v hk x hx => mem_writeU8_ne st _ x v (fun heq => hx ⟨by rw [heq, hAdd k (by omega)]; omega,
      by rw [heq, hAdd k (by omega)]; omega⟩)
  have hOut : ∀ x : UInt64, ¬ inSpanNat sbuf 80 x →
      ((((((((((s.writeU64 (sbuf + 0) TAG_INS_POOL).writeU8 (sbuf + 8) bump).writeU64
        (sbuf + 16 + 0) sbuf).writeU64 (sbuf + 16 + 8) 8).writeU64
        (sbuf + 16 + 16) mktKeyPtr).writeU64 (sbuf + 16 + 24) 32).writeU64
        (sbuf + 16 + 32) (sbuf + 8)).writeU64 (sbuf + 16 + 40) 1).writeU64
        (sbuf + 64 + 0) (sbuf + 16)).writeU64 (sbuf + 64 + 8) 3).mem x = s.mem x := by
    intro x hx
    simp only [u64_add_assoc, show (16 : UInt64) + 0 = 16 from rfl, show (16 : UInt64) + 8 = 24 from rfl,
      show (16 : UInt64) + 16 = 32 from rfl, show (16 : UInt64) + 24 = 40 from rfl,
      show (16 : UInt64) + 32 = 48 from rfl, show (16 : UInt64) + 40 = 56 from rfl,
      show (64 : UInt64) + 0 = 64 from rfl, show (64 : UInt64) + 8 = 72 from rfl]
    rw [hFlat _ 72 _ (by decide) x hx, hFlat _ 64 _ (by decide) x hx, hFlat _ 56 _ (by decide) x hx,
        hFlat _ 48 _ (by decide) x hx, hFlat _ 40 _ (by decide) x hx, hFlat _ 32 _ (by decide) x hx,
        hFlat _ 24 _ (by decide) x hx, hFlat _ 16 _ (by decide) x hx, hFlat8 _ 8 _ (by decide) x hx,
        hFlat _ 0 _ (by decide) x hx]
  have hRd64 : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 80 → k2.toNat + 8 ≤ 80 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) →
      (st.writeU64 (sbuf + k1) v).readU64 (sbuf + k2) = st.readU64 (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
    unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hRd8 : ∀ (st : SvmState) (k1 k2 : UInt64) (v : UInt64), k1.toNat + 8 ≤ 80 → k2.toNat < 80 →
      (k2.toNat < k1.toNat ∨ k1.toNat + 8 ≤ k2.toNat) →
      (st.writeU64 (sbuf + k1) v).mem (sbuf + k2) = st.mem (sbuf + k2) := fun st k1 k2 v hk1 hk2 hD => by
    have h1 := hAdd k1 (by omega); have h2 := hAdd k2 (by omega)
    refine mem_writeU64_outside_span st _ _ v (by omega) ?_
    unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega
  let sF := ((((((((((s.writeU64 (sbuf + 0) TAG_INS_POOL).writeU8 (sbuf + 8) bump).writeU64
    (sbuf + 16 + 0) sbuf).writeU64 (sbuf + 16 + 8) 8).writeU64
    (sbuf + 16 + 16) mktKeyPtr).writeU64 (sbuf + 16 + 24) 32).writeU64
    (sbuf + 16 + 32) (sbuf + 8)).writeU64 (sbuf + 16 + 40) 1).writeU64
    (sbuf + 64 + 0) (sbuf + 16)).writeU64 (sbuf + 64 + 8) 3)
  have hFlatEq : sF = ((((((((((s.writeU64 (sbuf + 0) TAG_INS_POOL).writeU8 (sbuf + 8) bump).writeU64
    (sbuf + 16) sbuf).writeU64 (sbuf + 24) 8).writeU64 (sbuf + 32) mktKeyPtr).writeU64
    (sbuf + 40) 32).writeU64 (sbuf + 48) (sbuf + 8)).writeU64 (sbuf + 56) 1).writeU64
    (sbuf + 64) (sbuf + 16)).writeU64 (sbuf + 72) 3) := by
    simp only [sF, u64_add_assoc, show (16 : UInt64) + 0 = 16 from rfl, show (16 : UInt64) + 8 = 24 from rfl,
      show (16 : UInt64) + 16 = 32 from rfl, show (16 : UInt64) + 24 = 40 from rfl,
      show (16 : UInt64) + 32 = 48 from rfl, show (16 : UInt64) + 40 = 56 from rfl,
      show (64 : UInt64) + 0 = 64 from rfl, show (64 : UInt64) + 8 = 72 from rfl]
  have hFields : sF.readU64 (sbuf + 64) = sbuf + 16 ∧ sF.readU64 (sbuf + 72) = 3 ∧
      sF.readU64 (sbuf + 16) = sbuf ∧ sF.readU64 (sbuf + 24) = 8 ∧
      sF.readU64 (sbuf + 32) = mktKeyPtr ∧ sF.readU64 (sbuf + 40) = 32 ∧
      sF.readU64 (sbuf + 48) = sbuf + 8 ∧ sF.readU64 (sbuf + 56) = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      rw [hFlatEq]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _)
  have hTag : sF.readU64 sbuf = TAG_INS_POOL := by
    have hZ : sF.readU64 (sbuf + 0) = TAG_INS_POOL := by
      rw [hFlatEq]; repeat rw [hRd64 _ _ _ _ (by decide) (by decide) (by decide)]
      rw [readU64_eq_of_memEqRange (s2 := s.writeU64 (sbuf + 0) TAG_INS_POOL) (by rw [u64_add_0]; omega)
        (fun x hx => mem_writeU8_ne _ _ x _ (fun heq => by
          unfold inSpan at hx; rw [heq, u64_add_0, hAdd 8 (by decide)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        SvmState.readU64_writeU64_same]
    rwa [u64_add_0] at hZ
  have hBump : sF.mem (sbuf + 8) = bump := by
    rw [hFlatEq]; repeat rw [hRd8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact mem_writeU8_same _ _ _
  have hMktBytes : memReadBytes sF.mem mktKeyPtr 32 = pubkeyToBytes (readPubkey s mktKeyPtr) := by
    have hEq : sF.readBytes mktKeyPtr 32 = s.readBytes mktKeyPtr 32 :=
      readBytes_eq_of_memEq 32 mktKeyPtr (Nat.le_of_lt hMktMem.2)
        (fun x hLo _ => hOut x (fun hin => by have := hMktMem.1; have := hin.2; omega))
    exact hEq.trans (memReadBytes_32_eq_pubkeyToBytes s mktKeyPtr)
  have hTagBytes : memReadBytes sF.mem sbuf 8 = u64ToLeBytes TAG_INS_POOL := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hTag]
  have hBumpBytes : memReadBytes sF.mem (sbuf + 8) 1 = [bump] := by
    simp only [memReadBytes, hBump]
  have hSbufNe0 : (sbuf == 0) = false := beq_eq_false_iff_ne.mpr hSbufNe
  have hMktNe0 : (mktKeyPtr == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := hMktMem.1; rw [h0] at this; simp at this; omega
  have hSbuf8Ne0 : (sbuf + 8 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hAdd 8 (by decide)] at this; simp at this
  refine ⟨rfl, rfl, rfl, rfl, rfl, hOut, hFields.1, hFields.2.1, ?_⟩
  change decodeSignerSeedGroup sF.mem (sbuf + 16) 3 = _
  have hG0 : ((8 : UInt64) > MAX_PDA_SEED_LEN || ((8 : UInt64) != 0 && sbuf == 0)) = false := by
    rw [hSbufNe0]; decide
  have hG1 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && mktKeyPtr == 0)) = false := by
    rw [hMktNe0]; decide
  have hG2 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && sbuf + 8 == 0)) = false := by
    rw [hSbuf8Ne0]; decide
  simp only [decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc,
    show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
    show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
    show (48 : UInt64) + 8 = 56 from rfl,
    hFields.2.2.1, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2.1,
    hFields.2.2.2.2.2.2.1, hFields.2.2.2.2.2.2.2,
    hG0, hG1, hG2, Bool.false_eq_true, ↓reduceIte,
    show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (1 : UInt64).toNat = 1 from rfl,
    hTagBytes, hMktBytes, hBumpBytes, List.append_nil, List.append_assoc]

private theorem systemTransfer_frame_nonLamports
    {progId : Pubkey} {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s s' : SvmState}
    (hPol : CpiPolicyAgave progId s.cpiHandler)
    (hSpLo : 200 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s sysProg = systemProgId)
    (hSysMem : inAccMem sysProg 88) (hFromMem : inAccMem fromAcc 88) (hToMem : inAccMem toAcc 88)
    (hDisj : spansDisjoint fromAcc 88 toAcc 88)
    (h : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x → ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x := by
  unfold CPI.systemTransfer at h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 200 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h200 : ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 := by decide
  rw [h200] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 200 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)]; rfl
  have hB : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have h184 := cpiBuf_add hB 184 184 rfl (by decide)
  have h188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl]; exact cpiBuf_add hB 188 188 rfl (by decide)
  have h40 := cpiBuf_add hB 40 40 rfl (by decide); have h56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl]; exact cpiBuf_add hB 56 56 rfl (by decide)
  have h72 := cpiBuf_add hB 72 72 rfl (by decide); have h128 : (buf + 72 + 56).toNat = buf.toNat + 128 := by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl]; exact cpiBuf_add hB 128 128 rfl (by decide)
  replace h := peel_store32 h; replace h := peel_store64 h
  let sD0 := { s with stackSp := buf }.writeU32 (buf + 184 + 0) 2
  let sD := sD0.writeU64 (buf + 184 + 4) lamports
  obtain ⟨sM1, hSp1, hCp1, hCl1, _, _, _, _, hM1Out, h⟩ := peel_writeMeta_s (by omega) h
  obtain ⟨sM2, hSp2, hCp2, hCl2, _, _, _, _, hM2Out, h⟩ := peel_writeMeta_s (by omega) h
  obtain ⟨sI1, hSp3, hCp3, hCl3, _, _, hI1Lam, _, _, _, _, _, hI1Out, h⟩ := peel_writeAccInfo_s (by omega) h
  obtain ⟨sI2, hSp4, hCp4, hCl4, _, _, hI2Lam, _, _, _, _, _, hI2Out, h⟩ := peel_writeAccInfo_s (by omega) h
  obtain ⟨sMid, hSp5, hCp5, hCl5, _, hIxPk, _, _, hIxDp, hIxDl, hIxOut, h⟩ := peel_writeInst_s (by omega) h
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, _, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRcB, rfl⟩; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hDOut : ∀ x : UInt64, x.toNat < buf.toNat + 184 ∨ buf.toNat + 196 ≤ x.toNat → sD.mem x = s.mem x := fun x hx => by
    have hW64 := mem_writeU64_outside_span sD0 (buf + 184 + 4) x lamports (by omega)
      (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hW32 := mem_writeU32_outside { s with stackSp := buf } (buf + 184 + 0) x 2 (by rw [u64_add_0]; omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega)
    exact hW64.trans hW32
  have hMidAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    rw [hIxOut x (fun hin => by unfold inSpanNat at hin; omega), hI2Out x (fun hin => by unfold inSpanNat at hin; omega),
        hI1Out x (fun hin => by unfold inSpanNat at hin; omega), hM2Out x (fun hin => by unfold inSpanNat at hin; omega),
        hM1Out x (fun hin => by unfold inSpanNat at hin; omega), hDOut x (Or.inr (by omega))]
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpP, hClP, _, hMemP⟩ := sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid s' hInv
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = s.cpiHandler ∧ sMid.callerProgramId = s.callerProgramId :=
    ⟨by rw [hSp5, hSp4, hSp3, hSp2, hSp1]; rfl, by rw [hCp5, hCp4, hCp3, hCp2, hCp1]; rfl, by rw [hCl5, hCl4, hCl3, hCl2, hCl1]; rfl⟩
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hProgSys : isSystemProgInv sMid.mem inv := by
    have hPk : inv.progKeyPtr = AccountView.keyPtr sysProg := by change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact hIxPk
    have hSysK : inAccMem (AccountView.keyPtr sysProg) 32 := inAccMem_sub hSysMem (off := ABI.accKeyOffset) (w := 32) (by decide)
    rw [isSystemProgInv_iff_readPubkey sMid inv, hPk,
        readPubkey_eq_of_memEqRange (Nat.le_of_lt hSysK.2) (fun x hx => hMidAcc x (by unfold inSpan at hx; have := hSysK.1; omega))]
    exact hSysKey
  have hOp2 : memReadU32 sMid.mem inv.dataPtr = 2 := by
    have hDp : inv.dataPtr = buf + 184 := by change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact hIxDp
    rw [hDp, memReadU32_eq_readU32]
    have hEq : sMid.readU32 (buf + 184) = sD0.readU32 (buf + 184) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl
        rw [hIxOut x (fun hin => by unfold inSpanNat at hin; omega), hI2Out x (fun hin => by unfold inSpanNat at hin; omega),
            hI1Out x (fun hin => by unfold inSpanNat at hin; omega), hM2Out x (fun hin => by unfold inSpanNat at hin; omega),
            hM1Out x (fun hin => by unfold inSpanNat at hin; omega),
            mem_writeU64_outside_span sD0 _ x lamports (by omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
    rw [hEq]; show ({ s with stackSp := buf }.writeU32 (buf + 184 + 0) 2).readU32 (buf + 184) = 2
    rw [u64_add_0, readU32_writeU32_same]
  have hLen12 : inv.dataLen ≥ 12 := by
    have hDl : inv.dataLen = 12 := by change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact hIxDl
    rw [hDl]; decide
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 72, keyPtr := memReadU64 sMid.mem (buf + 72), lamportsPtr := memReadU64 sMid.mem (buf + 72 + 8),
      dataLen := memReadU64 sMid.mem (buf + 72 + 16), dataPtr := memReadU64 sMid.mem (buf + 72 + 24),
      ownerPtr := memReadU64 sMid.mem (buf + 72 + 32), isSigner := sMid.mem (buf + 72 + 48) != 0,
      isWritable := sMid.mem (buf + 72 + 49) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := buf + 72 + 56, keyPtr := memReadU64 sMid.mem (buf + 72 + 56), lamportsPtr := memReadU64 sMid.mem (buf + 72 + 56 + 8),
      dataLen := memReadU64 sMid.mem (buf + 72 + 56 + 16), dataPtr := memReadU64 sMid.mem (buf + 72 + 56 + 24),
      ownerPtr := memReadU64 sMid.mem (buf + 72 + 56 + 32), isSigner := sMid.mem (buf + 72 + 56 + 48) != 0,
      isWritable := sMid.mem (buf + 72 + 56 + 49) != 0 }
  have hInfos : inv.infos = [i0, i1] := rfl
  have hI0Lam : i0.lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem (buf + 72 + 8) = _; rw [memReadU64_eq_readU64]
    have h80 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl]; exact cpiBuf_add hB 80 80 rfl (by decide)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hIxOut x (fun hin => by unfold inSpanNat at hin; omega), hI2Out x (fun hin => by unfold inSpanNat at hin; omega)]).trans hI1Lam
  have hI1Lam : i1.lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem (buf + 72 + 56 + 8) = _; rw [memReadU64_eq_readU64]
    have h136 : (buf + 72 + 56 + 8).toNat = buf.toNat + 136 := by
      rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl]; exact cpiBuf_add hB 136 136 rfl (by decide)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact hIxOut x (fun hin => by unfold inSpanNat at hin; omega)).trans hI2Lam
  have hFL := inAccMem_sub hFromMem (off := ABI.accLamportsOffset) (w := 8) (by decide)
  have hTL := inAccMem_sub hToMem (off := ABI.accLamportsOffset) (w := 8) (by decide)
  have hLamDisj : spansDisjoint i0.lamportsPtr 8 i1.lamportsPtr 8 := by
    rw [hI0Lam, hI1Lam]; unfold spansDisjoint at hDisj ⊢
    have hF72 : (fromAcc + ABI.accLamportsOffset).toNat = fromAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by have := hFromMem.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hT72 : (toAcc + ABI.accLamportsOffset).toNat = toAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by have := hToMem.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hDefOk : defaultCpiHandler sMid.mem inv = (0, propMem) := by
    rw [hMidMeta.2.1] at hCall; exact (hPol.1 sMid.mem inv (Or.inr hProgSys)).symm.trans hCall
  have hFr := (defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv i0 i1 []
    hProgSys hLen12 hOp2 hInfos hLamDisj (by rw [hI0Lam]; exact Nat.le_of_lt hFL.2)
    (by rw [hI1Lam]; exact Nat.le_of_lt hTL.2) hDefOk).2.2.2.2.2.2.2.2.2
  refine ⟨hSpP.trans (hMidMeta.1.trans hBufEq), hCpP.trans hMidMeta.2.1, hClP.trans hMidMeta.2.2, fun x hx hNF hNT => ?_⟩
  rw [hMemP x, hFr x (fun hor => hor.elim (fun h1 => hNF (hI0Lam ▸ h1)) (fun h2 => hNT (hI1Lam ▸ h2)))]
  simp only [ite_self]; exact hMidAcc x hx

/-- **Agave Runtime PDA + Off-Curve Certification for `systemAllocateInsPoolSigned`**:
    Whenever `pool` is NOT a top-level signer and `systemAllocateInsPoolSigned` succeeds under ANY
    CPI handler, Agave's `cpiPrivilegesValid` check inside `sysInvokeSignedC` proves BOTH exact
    SHA-256 PDA derivation `["ins_pool", mktKey, bump]` AND Ed25519 off-curve membership
    `ConcreteIsOffCurvePda (accKey s pool)` — zero SHA-256 boilerplate, zero TCB! -/
theorem systemAllocateInsPoolSigned_implies_pda_and_offCurve
    {sysProg pool : AccountView} {space : UInt64} {mktKeyPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hSpLo : 208 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPoolMem : inAccMem pool 88) (hMktKeyMem : inAccMem mktKeyPtr 32)
    (hNotSig : s.readU8 (pool + ABI.accIsSignerOffset) = 0)
    (h : systemAllocateInsPoolSigned sysProg pool space mktKeyPtr bump s = .ok () s') :
    pdaDerive (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (readPubkey s mktKeyPtr) ++ [bump])
      s.callerProgramId = pubkeyToBytes (accKey s pool) ∧
    ConcreteIsOffCurvePda (accKey s pool) := by
  unfold systemAllocateInsPoolSigned at h
  have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 208 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h208 : ((208 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 208 := by decide
  rw [h208] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 208 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (208 : UInt64).toNat = 208 := rfl; omega)]; rfl
  have hB : buf.toNat + 208 ≤ STACK_MEM_HI.toNat := by omega
  have h40 := cpiBuf_add hB 40 40 rfl (by decide); have h56 := cpiBuf_add hB 56 56 rfl (by decide)
  have h112 := cpiBuf_add hB 112 112 rfl (by decide); have h128 := cpiBuf_add hB 128 128 rfl (by decide)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl]; exact cpiBuf_add hB 116 116 rfl (by decide)
  replace h := peel_store32 h; replace h := peel_store64 h
  let sD0 := { s with stackSp := buf }.writeU32 (buf + 112 + 0) 8
  let sD := sD0.writeU64 (buf + 112 + 4) space
  obtain ⟨sM, _, _, hClM, _, hMPk, _, hMSig, hMOut, h⟩ := peel_writeMeta_s (by omega) h
  obtain ⟨sI, _, _, hClI, _, hIPk, _, _, _, _, hISig, _, hIOut, h⟩ := peel_writeAccInfo_s (by omega) h
  obtain ⟨sIx, _, _, hClIx, _, _, hIxMp, hIxNm, _, _, hIxOut, h⟩ := peel_writeInst_s (by omega) h
  rcases (do_bind_ok_iff ..).mp h with ⟨signersArr, sP, hSeeds, h⟩
  have hSbufNe : buf + 128 ≠ 0 := fun h0 => by have := congrArg UInt64.toNat h0; rw [h128] at this; simp at this
  have ⟨hRet, _, _, hClP, _, hPOut, hSgPtr, hSgLen, hSeedGrp⟩ := writeInsPoolPdaSeeds_ok hSbufNe (by rw [h128]; omega) hMktKeyMem hSeeds
  subst hRet
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, _, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRcB, rfl⟩; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  obtain ⟨_, _, hPriv, _⟩ := sysInvokeSignedC_ok0_elim buf (buf + 56) 1 (buf + 128 + 64) 1 sP s' hInv
  have hDAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sD.mem x = s.mem x := fun x hx => by
    rw [mem_writeU64_outside_span sD0 _ x space (by omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU32_outside { s with stackSp := buf } _ x 8 (by rw [u64_add_0]; omega) (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega)]
  have hMAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx =>
    (hMOut x (fun hin => by unfold inSpanNat at hin; omega)).trans (hDAcc x hx)
  have hIxAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sIx.mem x = s.mem x := fun x hx =>
    (hIxOut x (fun hin => by unfold inSpanNat at hin; omega)).trans
      ((hIOut x (fun hin => by unfold inSpanNat at hin; omega)).trans (hMAcc x hx))
  have hPAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = s.mem x := fun x hx =>
    (hPOut x (fun hin => by unfold inSpanNat at hin; omega)).trans (hIxAcc x hx)
  have hCallerEq : sP.callerProgramId = s.callerProgramId := by rw [hClP, hClIx, hClI, hClM]; rfl
  let inv := decodeCpiInvocation sP.mem buf (buf + 56) 1 (buf + 128 + 64) 1 sP.callerProgramId sP.txDataAllocated
  have hMp : inv.metasPtr = buf + 40 := by
    change memReadU64 sP.mem (buf + 8) = _; rw [memReadU64_eq_readU64]
    have h8 := cpiBuf_add hB 8 8 rfl (by decide)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hPOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans hIxMp
  have hNm : inv.metasLen = 1 := by
    change memReadU64 sP.mem (buf + 16) = _; rw [memReadU64_eq_readU64]
    have h16 := cpiBuf_add hB 16 16 rfl (by decide)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hPOut x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans hIxNm
  let m0 : CpiAccountMeta :=
    { pubkeyPtr := memReadU64 sP.mem (buf + 40), isWritable := sP.mem (buf + 40 + 8) != 0,
      isSigner := sP.mem (buf + 40 + 9) != 0 }
  let info0 : CpiAccountInfo :=
    { infoPtr := buf + 56, keyPtr := memReadU64 sP.mem (buf + 56), lamportsPtr := memReadU64 sP.mem (buf + 56 + 8),
      dataLen := memReadU64 sP.mem (buf + 56 + 16), dataPtr := memReadU64 sP.mem (buf + 56 + 24),
      ownerPtr := memReadU64 sP.mem (buf + 56 + 32), isSigner := sP.mem (buf + 56 + 48) != 0,
      isWritable := sP.mem (buf + 56 + 49) != 0 }
  have hm0Mem : m0 ∈ decodeCpiMetas sP.mem inv.metasPtr inv.metasLen.toNat := by
    rw [hMp, hNm]; exact List.mem_cons_self
  have hM0Pk : m0.pubkeyPtr = AccountView.keyPtr pool := by
    change memReadU64 sP.mem (buf + 40) = _; rw [memReadU64_eq_readU64]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hPOut x (fun hin => by unfold inSpanNat at hin; omega), hIxOut x (fun hin => by unfold inSpanNat at hin; omega),
          hIOut x (fun hin => by unfold inSpanNat at hin; omega)]).trans hMPk
  have hM0Sig : m0.isSigner = true := by
    change (sP.mem (buf + 40 + 9) != 0) = true
    have h49 : (buf + 40 + 9).toNat = buf.toNat + 49 := by rw [u64_add_assoc, show (40 : UInt64) + 9 = 49 from rfl]; exact cpiBuf_add hB 49 49 rfl (by decide)
    rw [hPOut _ (fun hin => by unfold inSpanNat at hin; omega), hIxOut _ (fun hin => by unfold inSpanNat at hin; omega),
        hIOut _ (fun hin => by unfold inSpanNat at hin; omega), hMSig]; decide
  have hI0Pk : info0.keyPtr = AccountView.keyPtr pool := by
    change memReadU64 sP.mem (buf + 56) = _; rw [memReadU64_eq_readU64]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hPOut x (fun hin => by unfold inSpanNat at hin; omega), hIxOut x (fun hin => by unfold inSpanNat at hin; omega)]).trans hIPk
  have hI0NotSig : info0.isSigner = false := by
    change (sP.mem (buf + 56 + 48) != 0) = false
    have h104 : (buf + 56 + 48).toNat = buf.toNat + 104 := by rw [u64_add_assoc, show (56 : UInt64) + 48 = 104 from rfl]; exact cpiBuf_add hB 104 104 rfl (by decide)
    have hSigMem := inAccMem_sub hPoolMem (off := ABI.accIsSignerOffset) (w := 1) (by decide)
    rw [hPOut _ (fun hin => by unfold inSpanNat at hin; omega), hIxOut _ (fun hin => by unfold inSpanNat at hin; omega),
        hISig, hMAcc _ hSigMem.1, show s.mem (pool + ABI.accIsSignerOffset) = 0 from hNotSig]; decide
  have hFind : inv.infos.find? (fun i => memEq32 sP.mem i.keyPtr m0.pubkeyPtr) = some info0 := by
    have hEq : inv.infos = [info0] := by change decodeCpiInfos sP.mem (buf + 56) 1 = _; simp [decodeCpiInfos, info0]
    rw [hEq, List.find?, hI0Pk, hM0Pk]; simp [memEq32]
  have ⟨hSigned, hOffP⟩ := nonSigner_cpi_requires_pda_and_offCurve hPriv hm0Mem hM0Sig hFind hI0NotSig
  have hPoolKeyMem : inAccMem (AccountView.keyPtr pool) 32 := inAccMem_sub hPoolMem (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hPoolKeyEq : memReadPubkey sP.mem (AccountView.keyPtr pool) = accKey s pool :=
    readPubkey_eq_of_memEqRange (Nat.le_of_lt hPoolKeyMem.2) (fun x hx => hPAcc x (by unfold inSpan at hx; have := hPoolKeyMem.1; omega))
  have hMktKeyEq : readPubkey sIx mktKeyPtr = readPubkey s mktKeyPtr :=
    readPubkey_eq_of_memEqRange (Nat.le_of_lt hMktKeyMem.2) (fun x hx => hIxAcc x (by unfold inSpan at hx; have := hMktKeyMem.1; omega))
  rw [hI0Pk] at hSigned hOffP; rw [hPoolKeyEq] at hOffP
  refine ⟨?_, hOffP⟩
  change cpiSignedBySeeds sP.mem sP.callerProgramId (AccountView.keyPtr pool) (buf + 128 + 64) 1 = true at hSigned
  have h192 : (buf + 128 + 64).toNat = buf.toNat + 192 := by rw [u64_add_assoc, show (128 : UInt64) + 64 = 192 from rfl]; exact cpiBuf_add hB 192 192 rfl (by decide)
  have hSpNe0 : (buf + 128 + 64 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by have := congrArg UInt64.toNat h0; rw [h192] at this; simp at this
  have h144 : (buf + 128 + 16).toNat = buf.toNat + 144 := by rw [u64_add_assoc, show (128 : UInt64) + 16 = 144 from rfl]; exact cpiBuf_add hB 144 144 rfl (by decide)
  have hSaNe0 : (buf + 128 + 16 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by have := congrArg UInt64.toNat h0; rw [h144] at this; simp at this
  unfold cpiSignedBySeeds at hSigned
  simp only [show ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || buf + 128 + 64 == 0) = false by rw [hSpNe0]; decide,
    Bool.false_eq_true, ↓reduceIte, show (1 : UInt64).toNat = 1 from rfl] at hSigned
  unfold cpiSignedBySeedsLoop at hSigned
  rw [show buf + 128 + 64 + 8 = buf + 128 + 72 by rw [u64_add_assoc]; rfl, memReadU64_eq_readU64, memReadU64_eq_readU64, hSgPtr, hSgLen] at hSigned
  simp only [show ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && buf + 128 + 16 == 0)) = false by rw [hSaNe0]; decide,
    Bool.false_or, show (3 : UInt64).toNat = 3 from rfl, hSeedGrp, hMktKeyEq, hCallerEq,
    show cpiSignedBySeedsLoop sP.mem s.callerProgramId (AccountView.keyPtr pool) (buf + 128 + 64 + 16) 0 = false from rfl,
    Bool.or_false] at hSigned
  split at hSigned
  · cases hSigned
  · simp only [Bool.and_eq_true, beq_iff_eq] at hSigned
    exact hSigned.1.trans ((memReadBytes_32_eq_pubkeyToBytes_mem sP.mem (AccountView.keyPtr pool)).trans (congrArg pubkeyToBytes hPoolKeyEq))

/-! ### Section 2: Compiled Handler Security Specs on `Percolator.InsuranceModule` -/

/-- **T11A (`compiled_initPool_checks`)**:
    Every succeeding S5 7-account `handleInitPool` verifies `parseStrict7`, `ix.len ≥ 18`, `payer`
    signer & writable, `pool` writable & non-signer (`isSigner = 0`) & fresh (`owner = sysProg`,
    `dataLen = 0`), `sysProg = systemProgId`, `cooldownSlots ≤ MAX_COOLDOWN_SLOTS`,
    `2_039_280 ≤ rentLamports`, genuine Core `mkt`/`dex` with `mkt.insuranceAuth = pool.key` and
    `dex.quoteMint = quoteMint.key`, AND (under `CpiPolicyAgave` via `systemAllocateInsPoolSigned`)
    BOTH exact PDA derivation `["ins_pool", mkt.key, bump]` AND Ed25519 off-curve certification
    `ConcreteIsOffCurvePda (accKey s pool)` — zero SHA-256 boilerplate, zero TCB! -/
theorem compiled_initPool_checks {input : Ptr} {s s' : SvmState}
    (hSpLo : 408 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex quoteMint percProg sysProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s =
        .ok (pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId) s ∧
      18 ≤ ix.len.toNat ∧
      s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (payer + ABI.accIsWritableOffset) ≠ 0 ∧
      accKey s sysProg = systemProgId ∧
      s.readU8 (pool + ABI.accIsSignerOffset) = 0 ∧
      (s.readU64 (ix.ptr + 2)).toNat ≤ MAX_COOLDOWN_SLOTS.toNat ∧
      2_039_280 ≤ (s.readU64 (ix.ptr + 10)).toNat ∧
      accOwner s pool = accKey s sysProg ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      accOwner s mkt = accKey s percProg ∧
      MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      readPubkey s (AccountView.dataPtr mkt + MktOff.dex) = accKey s dex ∧
      readPubkey s (AccountView.dataPtr mkt + MktOff.insuranceAuth) = accKey s pool ∧
      accOwner s dex = accKey s percProg ∧
      DexOff.size.toNat ≤ (s.readU64 (dex + ABI.accDataLenOffset)).toNat ∧
      s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
      readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) = accKey s quoteMint ∧
      (CpiPolicyAgave (readPubkey s progId) s.cpiHandler →
       s.callerProgramId = pubkeyToBytes (readPubkey s progId) →
       inAccMem pool 88 → inAccMem payer 88 → inAccMem mkt 88 → inAccMem sysProg 88 →
       spansDisjoint payer 88 pool 88 → spansDisjoint payer 88 mkt 88 → spansDisjoint pool 88 mkt 88 →
       let bump := s.readU8 (ix.ptr + 1)
       pdaDerive (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ [bump])
         (pubkeyToBytes (readPubkey s progId)) = pubkeyToBytes (accKey s pool) ∧
       ConcreteIsOffCurvePda (accKey s pool)) := by
  unfold InsuranceModule.handleInitPool at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict7 input PErr.aliasedAccounts) _ _ s s').mp h with
    ⟨⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId⟩, hP7, h⟩
  have ⟨hIxLenB, h⟩ := peel_req h
  have ⟨hPaySig, h⟩ := peel_signer h
  have ⟨hPoolWrt, h⟩ := peel_writable h
  have ⟨hPayWrt, h⟩ := peel_writable h
  rcases (do_bind_pure_ok_iff (PureM.checkSystemProg sysProg) _ _ s s').mp h with ⟨⟨⟩, hSysOk, h⟩
  have hSysKey : accKey s sysProg = systemProgId := by
    obtain ⟨_, h0, h1, h2, h3⟩ := CPI.checkSystemProg_sound sysProg s s hSysOk
    unfold accKey readPubkey systemProgId Pubkey.zero
    rw [show AccountView.keyPtr sysProg + 0 = AccountView.keyPtr sysProg from u64_add_0 _] at h0
    rw [h0, h1, h2, h3]
  have ⟨hPoolNotSig, h⟩ := peel_notSigner h
  replace h := peel_load8 h; replace h := peel_load64 h; replace h := peel_load64 h
  have ⟨hCdB, h⟩ := peel_req h; have ⟨hRentB, h⟩ := peel_req h
  have ⟨hPoolOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h
  have ⟨hPoolLen0B, h⟩ := peel_req (peel_raw64 h)
  have ⟨hMktOwn, h⟩ := peel_keyEq h; have ⟨hMktLenB, h⟩ := peel_req (peel_raw64 h)
  have ⟨hMktMagB, h⟩ := peel_req (peel_load32 h)
  have ⟨hMktDex, h⟩ := peel_keyEq h; have ⟨hMktAuth, h⟩ := peel_keyEq h
  have ⟨hDexOwn, h⟩ := peel_keyEq h; have ⟨hDexLenB, h⟩ := peel_req (peel_raw64 h)
  have ⟨hDexMagB, h⟩ := peel_req (peel_load32 h); have ⟨hDexMint, h⟩ := peel_keyEq h
  unfold AccountView.lamports at h; replace h := peel_raw64 h
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hP7,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxLenB), hPaySig, hPoolWrt, hPayWrt, hSysKey,
    hPoolNotSig, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCdB),
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRentB), hPoolOwn, beq_iff_eq.mp hPoolLen0B,
    hMktOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMktLenB), beq_iff_eq.mp hMktMagB,
    hMktDex, hMktAuth, hDexOwn, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDexLenB),
    beq_iff_eq.mp hDexMagB, hDexMint,
    fun hPol hCaller hPlM hPyM hMkM hSyM hDisjPP hDisjPM hDisjPlM => ?_⟩
  have hMkKeyM : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hMkM (off := ABI.accKeyOffset) (w := 32) (by decide)
  have hPlKeyM : inAccMem (AccountView.keyPtr pool) 32 := inAccMem_sub hPlM (off := ABI.accKeyOffset) (w := 32) (by decide)
  by_cases hTop : s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10)
  · simp only [hTop, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s1, hTr, h⟩
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s2, hAlloc, _⟩
    obtain ⟨hSp1, _, hCl1, hFr1⟩ :=
      systemTransfer_frame_nonLamports hPol (by omega) hSpHi hSysKey hSyM hPyM hPlM hDisjPP hTr
    have hSp1Nat : s1.stackSp.toNat = s.stackSp.toNat - 200 := by
      rw [hSp1, u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)]; rfl
    have hNoLam : ∀ {p : Ptr} {w : UInt64}, inAccMem p w.toNat →
        (∀ x : UInt64, inSpan p w x →
          ¬ inSpan (payer + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (pool + ABI.accLamportsOffset) 8 x) →
        ∀ x : UInt64, inSpan p w x → s1.mem x = s.mem x := fun hM hD x hx =>
      hFr1 x (by unfold inSpan at hx; have := hM.1; omega) (hD x hx).1 (hD x hx).2
    have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by have := hPyM.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hPl72 : (pool + ABI.accLamportsOffset).toNat = pool.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
    have hPl1 : (pool + ABI.accIsSignerOffset).toNat = pool.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; rfl
    have hPl8 : (AccountView.keyPtr pool).toNat = pool.toNat + 8 := by
      rw [show AccountView.keyPtr pool = pool + ABI.accKeyOffset from rfl,
          u64_add_toNat_noWrap (by have := hPlM.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
    have hMk8 : (AccountView.keyPtr mkt).toNat = mkt.toNat + 8 := by
      rw [show AccountView.keyPtr mkt = mkt + ABI.accKeyOffset from rfl,
          u64_add_toNat_noWrap (by have := hMkM.2; have : ABI.accKeyOffset.toNat = 8 := rfl; omega)]; rfl
    have hNotSig1 : s1.readU8 (pool + ABI.accIsSignerOffset) = 0 := by
      have h1 := inAccMem_sub hPlM (off := ABI.accIsSignerOffset) (w := 1) (by decide)
      show s1.mem (pool + ABI.accIsSignerOffset) = 0
      rw [hFr1 _ h1.1 (fun hin => by unfold inSpan at hin; unfold spansDisjoint at hDisjPP; have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      exact hPoolNotSig
    have hPlKey1 : accKey s1 pool = accKey s pool :=
      readPubkey_eq_of_memEqRange (Nat.le_of_lt hPlKeyM.2) (hNoLam (w := 32) hPlKeyM fun x hx => by
        unfold inSpan at hx; unfold spansDisjoint at hDisjPP; have h88 : (88 : UInt64).toNat = 88 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
        exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    have hMkKey1 : accKey s1 mkt = accKey s mkt :=
      readPubkey_eq_of_memEqRange (Nat.le_of_lt hMkKeyM.2) (hNoLam (w := 32) hMkKeyM fun x hx => by
        unfold inSpan at hx; unfold spansDisjoint at hDisjPM hDisjPlM; have h88 : (88 : UInt64).toNat = 88 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
        exact ⟨fun hin => by unfold inSpan at hin; omega, fun hin => by unfold inSpan at hin; omega⟩)
    have ⟨hDer, hOff⟩ := systemAllocateInsPoolSigned_implies_pda_and_offCurve (by omega) (by omega) hPlM hMkKeyM hNotSig1 hAlloc
    rw [hCl1, hCaller, hPlKey1, show readPubkey s1 (AccountView.keyPtr mkt) = accKey s1 mkt from rfl, hMkKey1] at hDer
    rw [hPlKey1] at hOff
    exact ⟨hDer, hOff⟩
  · simp only [hTop, ↓reduceIte] at h
    rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, s2, hAlloc, _⟩
    have ⟨hDer, hOff⟩ := systemAllocateInsPoolSigned_implies_pda_and_offCurve (by omega) hSpHi hPlM hMkKeyM hPoolNotSig hAlloc
    rw [hCaller] at hDer; exact ⟨hDer, hOff⟩

/-- **T11B (`compiled_deposit_pricing_and_cpi`)**:
    Every succeeding `handleDeposit` verifies `owner` signer, `amount > 0`, live `pool`, `mkt` pinned
    to `pool.market`/`pool.percolatorProg`, combined NAV `I + F`, first-deposit dead-share lock
    (`amount > 1_000`, `minted = amount - 1_000`, `newTotSh = I + F + amount`), and subsequent floor
    pricing `minted = floor(amount * totSh / (I + F)) > 0` (`newTotSh = totSh + minted`) even when `F > 0`. -/
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 8)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (minted newTotSh : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (let amount := s.readU64 (ix.ptr + 1)
       let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
       let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
       ins.toNat + fronted.toNat < 2 ^ 64 ∧
       ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
        (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
        let nav := ins.toNat + fronted.toNat
        (totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
          newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
        (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
          minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat))) := by
  unfold InsuranceModule.handleDeposit at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨srcTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ s s').mp h with ⟨⟨⟩, _, h⟩
  have ⟨hAmtPosB, h⟩ := peel_req (peel_load64 h)
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMk, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMkOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hMkMagB, h⟩ := peel_req (peel_load32 h); have ⟨_, h⟩ := peel_req (peel_load8 h)
  replace h := peel_load64 h; replace h := peel_load64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨nav, sNav, hNav, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hNav with ⟨hNavNW, rfl, hNavNat, hNavSt⟩; subst sNav
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_req (peel_raw64 h); replace h := peel_load32 h
  let amount := s.readU64 (ix.ptr + 1); let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
  let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
  have hPostRec : ∃ (s1 : SvmState) (minted newTotSh : UInt64),
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
        memEqOutside s1.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size)) ∧
      (let totSh := s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares); let navN := ins.toNat + fronted.toNat
       (totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
         newTotSh.toNat = navN + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
       (0 < totSh.toNat ∧ 0 < navN ∧ 0 < minted.toNat ∧
         minted.toNat = (amount.toNat * totSh.toNat) / navN ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) := by
    by_cases hR0 : (s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) == 0) = true
    · simp only [hR0, ↓reduceIte] at h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, hZ, h⟩
      have hSpZ := zeroWords_stackSp (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3) s sZ hZ
      replace h := peel_store32 h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP1, hPk1, h⟩; rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP2, hPk2, h⟩
      have hOut1 : (AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
          memEqOutside sP2.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := fun hRNW => by
        have hSzEq : (InsRecOff.size >>> 3).toNat * 8 = InsRecOff.size.toNat := by decide
        have hW0 : memEqOutside sZ.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) :=
          memEqOutside_weaken (WritesWithin.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
            (by rw [u64_add_0, hSzEq]; exact hRNW) (by decide) s () sZ hZ)
            (fun x hx => by unfold inSpanNat at hx; unfold inSpan; rw [u64_add_0, hSzEq] at hx; exact hx)
        have hW1 : memEqOutside (sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_INS_RECPT).mem sZ.mem
            (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := fun x hx =>
          mem_writeU32_outside sZ _ x _ (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega)
            (fun hin => hx (inSpan_mono (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; omega)
              (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : (4 : UInt64).toNat = 4 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) hin))
        have hW2 : memEqOutside sP1.mem _ (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
          (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) _ () sP1 hPk1)
          (fun x hin => inSpan_sub_offset (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
        have hW3 : memEqOutside sP2.mem sP1.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
          (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) sP1 () sP2 hPk2)
          (fun x hin => inSpan_sub_offset (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
        exact memEqOutside_trans hW3 (memEqOutside_trans hW2 (memEqOutside_trans hW1 hW0))
      replace h := peel_load64 h
      by_cases hT0 : (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = true
      · simp only [hT0, ↓reduceIte] at h; have ⟨hGtDeadB, h⟩ := peel_req h
        rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hGtDead : DEAD_INS_SHARES.toNat < amount.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtDeadB)
        have hSub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - DEAD_INS_SHARES.toNat := u64_sub_toNat_noWrap (by omega)
        have hNTEq : nT.toNat = ins.toNat + fronted.toNat + amount.toNat := by rw [hNTNat, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat]
        exact ⟨sP2, amount - DEAD_INS_SHARES, nT, hOut1, Or.inl ⟨beq_iff_eq.mp hT0, hGtDead, hSub, hNTEq, by omega⟩⟩
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at h
        have hTPos : 0 < (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
          cases hN : (sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat with
          | zero => have h0' : sP2.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = 0 := UInt64.toNat_inj.mp (hN.trans (rfl : (0 : UInt64).toNat = 0).symm); rw [h0'] at hT0; simp at hT0
          | succ _ => exact Nat.succ_pos _
        have ⟨hNavPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨m, sM, hMD, h⟩
        have hSpP2 : sP2.stackSp = s.stackSp := (pubkeyCopy_stackSp _ _ sP1 sP2 hPk2).trans ((pubkeyCopy_stackSp _ _ _ sP1 hPk1).trans hSpZ)
        have ⟨_, hMEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ m sP2 sM ⟨by rw [hSpP2]; exact hSp.1, by rw [hSpP2]; exact hSp.2⟩ hMD
        have ⟨hMPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩
        rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hNavPos : 0 < ins.toNat + fronted.toNat := by have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPosB); rw [show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat] at hLt; exact hLt
        exact ⟨sP2, m, nT, hOut1, Or.inr ⟨hTPos, hNavPos, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPosB),
          by rw [hMEq, MathSpecs.floorMulDiv, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat], hNTNat⟩⟩
    · simp only [hR0, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, h⟩ := peel_req h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; replace h := peel_load64 h
      by_cases hT0 : (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = true
      · simp only [hT0, ↓reduceIte] at h; have ⟨hGtDeadB, h⟩ := peel_req h
        rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hGtDead : DEAD_INS_SHARES.toNat < amount.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtDeadB)
        have hSub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - DEAD_INS_SHARES.toNat := u64_sub_toNat_noWrap (by omega)
        have hNTEq : nT.toNat = ins.toNat + fronted.toNat + amount.toNat := by rw [hNTNat, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat]
        exact ⟨s, amount - DEAD_INS_SHARES, nT, fun _ => memEqOutside_refl s.mem _, Or.inl ⟨beq_iff_eq.mp hT0, hGtDead, hSub, hNTEq, by omega⟩⟩
      · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at h
        have hTPos : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
          cases hN : (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat with
          | zero => have h0' : s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = 0 := UInt64.toNat_inj.mp (hN.trans (rfl : (0 : UInt64).toNat = 0).symm); rw [h0'] at hT0; simp at hT0
          | succ _ => exact Nat.succ_pos _
        have ⟨hNavPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨m, sM, hMD, h⟩
        have ⟨_, hMEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ m s sM hSp hMD
        have ⟨hMPosB, h⟩ := peel_req h; rcases (do_bind_ok_iff ..).mp h with ⟨nT, _, hAdd, _⟩
        rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, _⟩
        have hNavPos : 0 < ins.toNat + fronted.toNat := by have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPosB); rw [show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat] at hLt; exact hLt
        exact ⟨s, m, nT, fun _ => memEqOutside_refl s.mem _, Or.inr ⟨hTPos, hNavPos, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPosB),
          by rw [hMEq, MathSpecs.floorMulDiv, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat], hNTNat⟩⟩
  rcases hPostRec with ⟨s1, minted, newTotSh, hS1Out, hMRes⟩
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, minted, newTotSh, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hMkOwn, beq_iff_eq.mp hMkMagB,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB), hNavNW, fun hRNW hPNW hDisj => ?_⟩
  have hTotEq : s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    readU64_eq_of_mem_eq_outside hPNW (hS1Out hRNW) (fun x hx => not_inSpan_of_spansDisjoint hDisj hx)
  simpa [amount, ins, fronted, hTotEq] using hMRes

/-- **T11C (`compiled_withdraw_cash_only_and_auth`)**:
    Every succeeding `handleWithdraw` verifies `owner` signer, `receipt.owner = owner.key`,
    `receipt.pool = pool.key`, `0 < burnShares ≤ curSh ≤ totSh`, cooldown when `cooldownSlots > 0`,
    and cash-only pro-rata payout `payout = floor(burnShares * I / totSh) ≤ I` (even when `F > 0`
    and even on 100% receipt burn since `DEAD_INS_SHARES = 1_000` keeps `totSh' ≥ 1_000`). -/
theorem compiled_withdraw_cash_only_and_auth {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (ins payout : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accOwner s receipt = readPubkey s progId ∧ s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (let burnShares := s.readU64 (ix.ptr + 1)
       let curSh := s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
       let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
       let cd := s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
       0 < burnShares.toNat ∧ burnShares.toNat ≤ curSh.toNat ∧ curSh.toNat ≤ totSh.toNat ∧
       (inAccMem receipt (88 + InsRecOff.size.toNat) → cd.toNat > 0 →
        ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat + cd.toNat ≤ s.slot.toNat) ∧
       payout.toNat = (burnShares.toNat * ins.toNat) / totSh.toNat ∧ payout.toNat ≤ ins.toNat ∧
       (curSh.toNat + DEAD_INS_SHARES.toNat ≤ totSh.toNat → DEAD_INS_SHARES.toNat ≤ totSh.toNat - burnShares.toNat)) := by
  unfold InsuranceModule.handleWithdraw at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨destTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨hRecOwn, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hRecMagB, h⟩ := peel_req (peel_load32 h); have ⟨hRecPool, h⟩ := peel_keyEq h; have ⟨hRecUser, h⟩ := peel_keyEq h
  have ⟨hBurnPosB, h⟩ := peel_req (peel_load64 h); replace h := peel_load64 h; replace h := peel_load64 h
  have ⟨hCurLeTotB, h⟩ := peel_req h; have ⟨hBurnLeCurB, h⟩ := peel_req h; have ⟨_, h⟩ := peel_req h; replace h := peel_load64 h
  have hPostCd : ∃ (s1 : SvmState) (ins payout : UInt64) (s3 : SvmState), MathSpecs.StackRoom s1 8 ∧
      (inAccMem receipt (88 + InsRecOff.size.toNat) → (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat > 0 →
       ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat +
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat ≤ s.slot.toNat) ∧
      Math.mulDiv64 (s.readU64 (ix.ptr + 1)) ins (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) s1 = .ok payout s3 := by
    have hPeelIns : ∀ (s1 : SvmState) (cont : UInt64 → SolanaM Unit),
        (do let b1 ← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)
            let b2 ← rawLoadU64 (mkt + ABI.accDataLenOffset); let b3 ← loadU32 (AccountView.dataPtr mkt) MktOff.magic
            if (b1 && decide (b2 ≥ MktOff.size) && b3 == MAGIC_MARKET) = true
            then loadU64 (AccountView.dataPtr mkt) MktOff.insurance >>= cont else pure 0 >>= cont) s1 = .ok () s' →
        ∃ ins, cont ins s1 = .ok () s' := by
      intro s1 cont k
      rcases (do_bind_ok_iff ..).mp k with ⟨_, sA, hB1, k⟩; rcases (pubkeyEq_ok_iff ..).mp hB1 with ⟨rfl, hEqA⟩; subst sA
      replace k := peel_raw64 k; replace k := peel_load32 k
      by_cases hMktLive : (decide (readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg)) &&
          decide (s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) && (s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET)) = true
      · simp only [hMktLive, ↓reduceIte] at k; exact ⟨_, peel_load64 k⟩
      · simp only [hMktLive] at k; rcases (do_bind_ok_iff ..).mp k with ⟨_, sB, hP0, k⟩
        rcases (do_pure_ok_iff ..).mp hP0 with ⟨rfl, hEqB⟩; subst sB; exact ⟨0, k⟩
    by_cases hCdPos : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0
    · simp only [hCdPos, ↓reduceIte] at h; rcases (do_bind_ok_iff ..).mp h with ⟨curSlot, sC, hClk, h⟩
      have ⟨hSlotEq, _, hSpC, hClkOut, _⟩ := do_getSlot_ok (by omega) hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
      subst hSlotEq; replace h := peel_load32 h; rcases (do_bind_ok_iff ..).mp h with ⟨unlockSlot, sU, hAdd, h⟩
      rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hUnlNat, hEqU⟩; subst sU
      have ⟨hGeB, h⟩ := peel_req h; have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSpCNat : sC.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hSpC, u64_sub_toNat_noWrap (by omega), h40]
      obtain ⟨ins, hK⟩ := hPeelIns sC _ h; rcases (do_bind_ok_iff ..).mp hK with ⟨payout, s3, hMD, _⟩
      refine ⟨sC, ins, payout, s3, ⟨by omega, by omega⟩, fun hRecM _ => ?_, hMD⟩
      have hBktMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 :=
        inAccMem_sub (off := InsRecOff.lastDepositBucket) (inAccMem_sub (off := 88) (w := InsRecOff.size.toNat) hRecM (by decide)) (by decide)
      have hBktEq : sC.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) = s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) :=
        readU32_eq_of_mem_eq_outside (Nat.le_of_lt hBktMem.2) hClkOut (fun x hx => by unfold inSpan at hx; have := hBktMem.1; omega)
      have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); rw [hUnlNat, hBktEq] at hGe; exact hGe
    · simp only [hCdPos, ↓reduceIte] at h; obtain ⟨ins, hK⟩ := hPeelIns s _ h; rcases (do_bind_ok_iff ..).mp hK with ⟨payout, s3, hMD, _⟩
      exact ⟨s, ins, payout, s3, ⟨by omega, hSpHi⟩, fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hCdPos, hMD⟩
  rcases hPostCd with ⟨s1, ins, payout, s3, hS1Sp, hCdOk, hMD⟩
  have ⟨hTotPos, hPayEq, _, _, _, _, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ payout s1 s3 hS1Sp hMD
  have hBurnPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hBurnPosB)
  have hCurLeTot := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
  have hBurnLeCur := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
  have hPayLe : payout.toNat ≤ ins.toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; exact SharePool.redemptionOf_le_nav _ _ _ hTotPos (Nat.le_trans hBurnLeCur hCurLeTot)
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, ins, payout, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hRecOwn, beq_iff_eq.mp hRecMagB, hRecPool, hRecUser,
    hBurnPos, hBurnLeCur, hCurLeTot, hCdOk, hPayEq, hPayLe, fun hDead => by omega⟩

/-- **T11D (`compiled_closeReceipt_auth`)**:
    Every succeeding `handleCloseReceipt` verifies `owner` signed, `receipt.owner = owner.key`,
    `receipt.shares = 0`, and permanently stamps `MAGIC_CLOSED` ("DEAD") into `receipt.magic`. -/
theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
       (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
       spansDisjoint (owner + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       spansDisjoint (receipt + ABI.accLamportsOffset) 8 (AccountView.dataPtr receipt + InsRecOff.magic) 4 →
       s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  rcases (do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts) _ _ s s').mp h with ⟨⟨receipt, owner, ix, progId⟩, hP2, h⟩
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h; have ⟨hRecOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h); have ⟨hRecMagB, h⟩ := peel_req (peel_load32 h)
  have ⟨hRecUser, h⟩ := peel_keyEq h; have ⟨hSh0B, h⟩ := peel_req (peel_load64 h)
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, _, h⟩; replace h := peel_store32 h
  unfold AccountView.lamports AccountView.setLamports at h; replace h := peel_raw64 h; replace h := peel_raw64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨sumLam, _, hAdd, h⟩; rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, _, rfl⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetOwn, h⟩; rw [rawStoreU64_ok_iff] at hSetOwn; subst hSetOwn
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, hSetRec, hLog⟩; rw [rawStoreU64_ok_iff] at hSetRec; subst hSetRec
  unfold log64 sysLog64 at hLog; injection hLog with _ hs'; subst hs'
  refine ⟨receipt, owner, ix, progId, hP2, hOwnSig, hRecOwn, beq_iff_eq.mp hRecMagB, hRecUser, beq_iff_eq.mp hSh0B,
    fun hRNW hONW hRLNW hDisjO hDisjR => ?_⟩
  have hMNW : (AccountView.dataPtr receipt + InsRecOff.magic).toNat + 4 ≤ 2 ^ 64 := by
    rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega
  let s0 := sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_CLOSED
  let s1 := s0.writeU64 (owner + ABI.accLamportsOffset) sumLam
  let s2 := s1.writeU64 (receipt + ABI.accLamportsOffset) 0
  have h1 : s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s1 _ x 0 hRLNW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjR hx)
  have h2 : s1.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = s0.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) :=
    readU32_eq_of_mem_eq_outside hMNW (fun x hx => mem_writeU64_outside_span s0 _ x sumLam hONW hx) (fun x hx => not_inSpan_of_spansDisjoint hDisjO hx)
  show s2.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED; rw [h1, h2, readU32_writeU32_same]

/-- **T11E (`compiled_deadOp_rejects`)**:
    In `InsuranceModule.dispatch`, EVERY opcode `op ≥ 4` unconditionally fails. -/
theorem compiled_deadOp_rejects {input : Ptr} {s s1 s' : SvmState}
    {n : UInt64} {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1) (hDead : 4 ≤ (s.readU8 ix.ptr).toNat) :
    InsuranceModule.dispatch input s ≠ .ok () s' ∧
    (1 ≤ ix.len.toNat → InsuranceModule.dispatch input s = .err PErr.invalidInstruction s) := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse; subst s1
  have hNe : ∀ c : UInt8, c.toNat < 4 → (s.readU8 ix.ptr == c) = false := fun c hc => by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hDead; omega
  have hErr : 1 ≤ ix.len.toNat → InsuranceModule.dispatch input s = .err PErr.invalidInstruction s := fun hLen => by
    unfold InsuranceModule.dispatch
    have hBind : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {st st1 : SvmState},
        m st = .ok a st1 → (m >>= f) st = f a st1 := fun hm => by change SolanaM.bind _ _ _ = _; unfold SolanaM.bind; rw [hm]
    rw [hBind hParse]; dsimp only
    have hGe : decide (ix.len ≥ 1) = true := decide_eq_true ((UInt64.le_iff_toNat_le (a := 1)).mpr hLen)
    rw [hBind (require_succeeds _ _ s hGe)]
    have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
    rw [hBind hLd, hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide)]; rfl
  refine ⟨?_, hErr⟩
  by_cases hLen : 1 ≤ ix.len.toNat
  · rw [hErr hLen]; intro h; cases h
  · intro hOk; unfold InsuranceModule.dispatch at hOk
    obtain ⟨_, _, ix', _, hP, hOk⟩ := peel_parseIx hOk; rw [hParse] at hP; cases hP
    exact hLen (UInt64.le_iff_toNat_le.mp (of_decide_eq_true (peel_req hOk).1))

/-! ### Section 3: Pure Share-Pool & Fronting Economic Theorems -/

/-- **T11F (`deposit_at_combined_nav_preserves_both`)**:
    Depositing `amt` at combined NAV `I + F > 0` (`S > 0`) keeps BOTH `(I + F) / S` and cash floor `I / S` non-decreasing. -/
theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S := by
  dsimp only
  have hComb : (I + F) * (S + (amt * S) / (I + F)) ≤ (I + F + amt) * S := SharePool.mint_nav_monotone amt S (I + F) hS hNav
  have hCash : I * (S + (amt * S) / (I + F)) ≤ (I + amt) * S := by
    have hMul : ((amt * S) / (I + F)) * (I + F) ≤ amt * S := SharePool.sharesOf_mul_le amt S (I + F)
    have hLe : I * ((amt * S) / (I + F)) ≤ (I + F) * ((amt * S) / (I + F)) := Nat.mul_le_mul_right _ (Nat.le_add_right I F)
    rw [Nat.mul_comm (I + F)] at hLe; rw [Nat.mul_add, Nat.add_mul]; omega
  exact ⟨hComb, hCash⟩

/-- **T11G (`withdraw_cash_only_preserves_both`)**:
    Cash-only exit burning `b ≤ S` (`0 < S`) pays `payout ≤ I`, keeps cash floor `I / S` non-decreasing,
    and keeps combined NAV `(I + F) / S` non-decreasing (strictly increasing whenever `0 < F` and `0 < b`). -/
theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧
    (I + F) * (S - b) ≤ (I - payout + F) * S ∧ (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  dsimp only
  have hPayLe : (b * I) / S ≤ I := SharePool.redemptionOf_le_nav b S I hS hLe
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe : F * (S - b) ≤ F * S := Nat.mul_le_mul_left F (Nat.sub_le S b)
  refine ⟨hPayLe, hCash, by rw [Nat.add_mul, Nat.add_mul]; omega, fun hF hB => ?_⟩
  have hFLt : F * (S - b) < F * S := Nat.mul_lt_mul_of_pos_left (by omega) hF; rw [Nat.add_mul, Nat.add_mul]; omega

/-- **T11H (`deposit_withdraw_no_roundtrip_profit`)**:
    Depositing `amt` at `I + F` and immediately withdrawing `minted` shares at cash `I + amt` yields `≤ amt` even when `F > 0`. -/
theorem deposit_withdraw_no_roundtrip_profit (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F); (minted * (I + amt)) / (S + minted) ≤ amt :=
  Nat.le_trans (SharePool.redemptionOf_mono_nav (by omega : I + amt ≤ I + F + amt))
    (SharePool.lp_roundtrip_no_profit amt S (I + F) hS hNav)

/-! ### Section 4: Headline Unconditional Worst-Case LP Cash-Floor Trace Theorem -/

/-- Exact 6-transition coupled Core + `InsuranceModule` state step on `(I, F, S, resolved)`. -/
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b : Nat) (res : Bool) (hLt : b < S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - (b * I) / S, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) : InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)

/-- Reflexive-transitive trace of coupled Core + `InsuranceModule` transitions. -/
inductive InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : InsPoolTrace maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      InsPoolTrace maxFrontBps st0 st1 → InsPoolStep maxFrontBps st1 st2 → InsPoolTrace maxFrontBps st0 st2

private theorem insPoolStep_preserves_inv {maxFrontBps I₀ F₀ S₀ I₁ F₁ S₁ I₂ F₂ S₂ : Nat} {res₁ res₂ : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hStep : InsPoolStep maxFrontBps (I₁, F₁, S₁, res₁) (I₂, F₂, S₂, res₂))
    (hS1 : 0 < S₁) (hNav1 : res₁ = false → (I₀ + F₀) * S₁ ≤ (I₁ + F₁) * S₀)
    (hFlr1 : (I₀ + F₀) * (10_000 - maxFrontBps) * S₁ ≤ I₁ * 10_000 * S₀) :
    0 < S₂ ∧ (res₂ = false → (I₀ + F₀) * S₂ ≤ (I₂ + F₂) * S₀) ∧
    (I₀ + F₀) * (10_000 - maxFrontBps) * S₂ ≤ I₂ * 10_000 * S₀ := by
  cases hStep with
  | deposit _ _ _ amt _ hNav =>
    have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both I₁ F₁ S₁ amt hNav hS1
    refine ⟨Nat.lt_of_lt_of_le hS1 (Nat.le_add_right _ _), fun hRes => by
      have hC := SharePool.nav_monotone_trans (hNav1 hRes) hComb hS1; rwa [show I₁ + F₁ + amt = I₁ + amt + F₁ by omega] at hC, ?_⟩
    have hCash10k : (I₁ * 10_000) * (S₁ + (amt * S₁) / (I₁ + F₁)) ≤ ((I₁ + amt) * 10_000) * S₁ := by
      calc (I₁ * 10_000) * (S₁ + (amt * S₁) / (I₁ + F₁)) = (I₁ * (S₁ + (amt * S₁) / (I₁ + F₁))) * 10_000 := by ac_rfl
        _ ≤ ((I₁ + amt) * S₁) * 10_000 := Nat.mul_le_mul_right 10_000 hCash
        _ = ((I₁ + amt) * 10_000) * S₁ := by ac_rfl
    exact SharePool.nav_monotone_trans hFlr1 hCash10k hS1
  | donate _ _ _ amt _ =>
    exact ⟨hS1, fun hRes => Nat.le_trans (hNav1 hRes) (Nat.mul_le_mul_right S₀ (by omega)),
      Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 (Nat.le_add_right I₁ amt)))⟩
  | withdraw _ _ _ b _ hLt =>
    have ⟨_, hCash, hComb, _⟩ := withdraw_cash_only_preserves_both I₁ F₁ S₁ b hS1 (Nat.le_of_lt hLt)
    refine ⟨by omega, fun hRes => SharePool.nav_monotone_trans (hNav1 hRes) hComb hS1, ?_⟩
    have hCash10k : (I₁ * 10_000) * (S₁ - b) ≤ ((I₁ - (b * I₁) / S₁) * 10_000) * S₁ := by
      calc (I₁ * 10_000) * (S₁ - b) = (I₁ * (S₁ - b)) * 10_000 := by ac_rfl
        _ ≤ ((I₁ - (b * I₁) / S₁) * S₁) * 10_000 := Nat.mul_le_mul_right 10_000 hCash
        _ = ((I₁ - (b * I₁) / S₁) * 10_000) * S₁ := by ac_rfl
    exact SharePool.nav_monotone_trans hFlr1 hCash10k hS1
  | fronting _ _ _ fromIns hLe hCap =>
    have hSumEq : (I₁ - fromIns) + (F₁ + fromIns) = I₁ + F₁ := by omega
    have hK : (I₁ + F₁) * (10_000 - maxFrontBps) ≤ (I₁ - fromIns) * 10_000 := by
      have h1 : (I₁ + F₁) * (10_000 - maxFrontBps) + (I₁ + F₁) * maxFrontBps = (I₁ + F₁) * 10_000 := by rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
      have h2 : (I₁ - fromIns) * 10_000 + (F₁ + fromIns) * 10_000 = (I₁ + F₁) * 10_000 := by rw [← Nat.add_mul, hSumEq]
      omega
    refine ⟨hS1, fun _ => by rw [hSumEq]; exact hNav1 rfl, ?_⟩
    calc (I₀ + F₀) * (10_000 - maxFrontBps) * S₁ = ((I₀ + F₀) * S₁) * (10_000 - maxFrontBps) := by ac_rfl
      _ ≤ ((I₁ + F₁) * S₀) * (10_000 - maxFrontBps) := Nat.mul_le_mul_right _ (hNav1 rfl)
      _ = ((I₁ + F₁) * (10_000 - maxFrontBps)) * S₀ := by ac_rfl
      _ ≤ ((I₁ - fromIns) * 10_000) * S₀ := Nat.mul_le_mul_right S₀ hK
  | repay _ _ _ rep _ hLe =>
    have hSumEq : (I₁ + rep) + (F₁ - rep) = I₁ + F₁ := by omega
    exact ⟨hS1, fun hRes => by rw [hSumEq]; exact hNav1 hRes,
      Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 (Nat.le_add_right I₁ rep)))⟩
  | resolveSweep _ _ _ _ => exact ⟨hS1, fun h => Bool.noConfusion h, hFlr1⟩

/-- **HEADLINE THEOREM (`insurance_lp_unconditional_cash_floor`)**:
    For ANY `maxFrontBps ≤ 10_000`, `0 < S₀`, initial cash floor `I₀ * 10_000 ≥ (I₀ + F₀) * (10_000 - maxFrontBps)`
    (trivially satisfied whenever `F₀ = 0`), and ANY arbitrary `InsPoolTrace` mixing deposits, donations,
    panic withdrawals, fronting, repayments, AND even bankruptcy + `ResolveMarket` (`resₙ = true`):
      1. `0 < Sₙ`,
      2. If `resₙ = false`: `(I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀` (combined NAV non-decreasing),
      3. UNCONDITIONALLY: `(I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀`,
      4. Per-LP floored cash redemption: `(sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ`,
      5. Zero-loss specialization (`maxFrontBps = 0`): `I₀ * Sₙ ≤ Iₙ * S₀ ∧ (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ`. -/
theorem insurance_lp_unconditional_cash_floor
    {maxFrontBps I₀ F₀ S₀ Iₙ Fₙ Sₙ : Nat} {resₙ : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S₀)
    (hInitFloor : (I₀ + F₀) * (10_000 - maxFrontBps) ≤ I₀ * 10_000)
    (hTr : InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) (Iₙ, Fₙ, Sₙ, resₙ)) :
    0 < Sₙ ∧
    (resₙ = false → (I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀) ∧
    (I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀ ∧
    (∀ sh : Nat, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ) ∧
    (maxFrontBps = 0 → I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh : Nat, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ) := by
  have hInv : ∀ st, InsPoolTrace maxFrontBps (I₀, F₀, S₀, false) st →
      0 < st.2.2.1 ∧ (st.2.2.2 = false → (I₀ + F₀) * st.2.2.1 ≤ (st.1 + st.2.1) * S₀) ∧
      (I₀ + F₀) * (10_000 - maxFrontBps) * st.2.2.1 ≤ st.1 * 10_000 * S₀ := by
    intro st hT; induction hT with
    | refl => exact ⟨hS0, fun _ => Nat.le_refl _, Nat.mul_le_mul_right S₀ hInitFloor⟩
    | @step st1 st2 _ hSt ih =>
      rcases st1 with ⟨I1, F1, S1, res1⟩; rcases st2 with ⟨I2, F2, S2, res2⟩
      exact insPoolStep_preserves_inv hBps hSt ih.1 ih.2.1 ih.2.2
  have ⟨hSn, hNav, hFloor⟩ := hInv (Iₙ, Fₙ, Sₙ, resₙ) hTr
  refine ⟨hSn, hNav, hFloor, fun sh => ?_, fun hZero => ?_⟩
  · have hFloor' : ((I₀ + F₀) * (10_000 - maxFrontBps)) * Sₙ ≤ Iₙ * (10_000 * S₀) := by simpa [Nat.mul_assoc] using hFloor
    simpa [SharePool.redemptionOf, Nat.mul_assoc] using
      SharePool.nav_monotone_implies_redemption_monotone sh (by omega : 0 < 10_000 * S₀) hSn hFloor'
  · subst hZero
    have h10k : ((I₀ + F₀) * Sₙ) * 10_000 ≤ (Iₙ * S₀) * 10_000 := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hFloor
    have hI0Le : I₀ * Sₙ ≤ Iₙ * S₀ := Nat.le_trans (Nat.mul_le_mul_right Sₙ (Nat.le_add_right I₀ F₀)) (Nat.le_of_mul_le_mul_right h10k (by decide))
    exact ⟨hI0Le, fun sh => SharePool.nav_monotone_implies_redemption_monotone sh hS0 hSn hI0Le⟩

/-! ### Section 5: Compiled-to-Model Refinement & Combined Core+Module Trace (PDD Gap 10) -/

/-- Lift a single `InsPoolStep` to a 1-step `InsPoolTrace`. -/
theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 :=
  .step (.refl st1) h

/-- Transitive composition of two `InsPoolTrace` derivations. -/
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | step _ hSt ih => exact .step ih hSt

/-- Core `Op 8 DepositInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.depositInsurance, amt]`
    and `mktInfo` at account index 1 (`dataLen ≥ MktOff.size`), Core `Op 8` increments
    `mkt.insurance` by `amt` without overflow and preserves `mkt.insFronted` and `mkt.status`. -/
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.depositInsurance →
    inv.infos[1]? = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    ins.toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins + amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Core `Op 9 WithdrawInsurance` CPI semantics contract for `s.cpiHandler`:
    whenever a CPI targets `percProgId` with 9-byte instruction `[IxOp.withdrawInsurance, amt]`
    and `mktInfo` at account index 1 (`dataLen ≥ MktOff.size`), Core `Op 9` requires `amt ≤ mkt.insurance`,
    decrements `mkt.insurance` by `amt`, and preserves `mkt.insFronted` and `mkt.status`. -/
def CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  ∀ (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (mktInfo : CpiAccountInfo),
    hCpi mem inv = (0, proposedMem) →
    isProgInv percProgId mem inv →
    inv.dataLen = 9 →
    mem inv.dataPtr = IxOp.withdrawInsurance →
    inv.infos[1]? = some mktInfo →
    MktOff.size.toNat ≤ mktInfo.dataLen.toNat →
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let ins := memReadU64 mem (mktInfo.dataPtr + MktOff.insurance)
    amt.toNat ≤ ins.toNat ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insurance) = ins - amt ∧
    memReadU64 proposedMem (mktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mktInfo.dataPtr + MktOff.insFronted) ∧
    proposedMem (mktInfo.dataPtr + MktOff.status) = mem (mktInfo.dataPtr + MktOff.status)

/-- Agave account slot `[acc, acc + 88 + dataLen + MAX_PERMITTED_DATA_INCREASE)` resides in
    account memory (`≥ STACK_MEM_HI`, no 64-bit wrap) and is disjoint from `[p, p + w)`. -/
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧
  dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨
   p.toNat + w ≤ acc.toNat)

/-- Agave non-overlapping account layout for `InsuranceModule.handleDeposit`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx`). -/
structure InsDepositLayoutOk (s : SvmState)
    (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  cpiDisjPool : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt) InsRecOff.size.toNat

/-- Agave non-overlapping account layout for `InsuranceModule.handleWithdraw`'s 10 accounts
    (automatically satisfied by `ValidSerializedInput` / `serializeTx` with distinct module/core programs). -/
structure InsWithdrawLayoutOk (s : SvmState)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem  : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem  : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj  : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj  : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
  cpiDisjPool : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
  cpiDisjRec  : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg],
    accSlotDisjointFrom s a (AccountView.dataPtr receipt + InsRecOff.shares) 8

private theorem getClockSlot_meta {r : UInt64} {s s' : SvmState}
    (h : InsuranceModule.getClockSlot s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold InsuranceModule.getClockSlot at h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 40 buf s s0).mp hAl with ⟨_, rfl⟩
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, s1, hClk, h⟩
  have hClkMeta : s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId := by
    unfold sysGetClock at hClk
    split at hClk <;> (cases hClk; exact ⟨rfl, rfl⟩)
  have ⟨_, h⟩ := peel_req h
  rcases do_readU64_ok h with ⟨_, rfl⟩
  exact hClkMeta

private theorem pubkeyCopy_meta {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold pubkeyCopy at h
  simp only [bind_ok_iff, rawLoadU64_ok_iff, rawStoreU64_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, _, _, rfl, _, _, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem zeroWords_meta (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' →
        s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId from
    this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok
    exact ⟨congrArg SvmState.cpiHandler hok.2, congrArg SvmState.callerProgramId hok.2⟩
  | succ k ih =>
    intro o nw hnw s s' hok
    have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega)
      (s.writeU64 (base + o) 0) s' (peel_store64 hok)

private theorem u64_sub_ge_of_disj {a p w : UInt64}
    (hp : p.toNat + w.toNat ≤ 2 ^ 64) (hD : a.toNat < p.toNat ∨ p.toNat + w.toNat ≤ a.toNat) :
    ¬ (a - p < w) := by
  intro hlt
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  rcases hD with hLo | hHi
  · have ha := a.toNat_lt; have hpL := p.toNat_lt
    have hsub : (a - p).toNat = 2 ^ 64 - p.toNat + a.toNat := by
      rw [UInt64.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · rw [u64_sub_toNat_noWrap (by omega)] at hltN; omega

private theorem cpiAccountWritable_false_of_disj
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {acc : AccountView} {a p : UInt64} {w : Nat} {s : SvmState}
    (hDisj : accSlotDisjointFrom s acc p w)
    (hInfoStk : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hInfoFields : info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      info.dataLen = s.readU64 (acc + ABI.accDataLenOffset) ∧
      info.dataPtr = AccountView.dataPtr acc ∧ info.ownerPtr = AccountView.ownerPtr acc)
    (hPa : p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + w)
    (hPGe : STACK_MEM_HI.toNat ≤ p.toNat) :
    cpiAccountWritable origMem proposedMem inv info a = false := by
  unfold cpiAccountWritable
  cases hw : cpiWriteWindowOf origMem proposedMem inv info with
  | none => rfl
  | some win =>
    unfold cpiWriteWindowOf at hw
    split at hw
    · cases hw
    · injection hw with hwin; subst hwin
      rcases hDisj with ⟨hAccGe, hDlNW, hAccHi, hOut⟩
      rcases hInfoFields with ⟨hLam, hDl, hDp, hOwn⟩
      have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
      have hLamNat : info.lamportsPtr.toNat = acc.toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hLam8Nat : (info.lamportsPtr + 8).toNat = acc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hLamNat]; rfl
      have hOwnNat : info.ownerPtr.toNat = acc.toNat + 40 := by
        rw [hOwn]; change (acc + 40).toNat = acc.toNat + 40
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
      have hDpNat : info.dataPtr.toNat = acc.toNat + 88 := by
        rw [hDp]; change (acc + 88).toNat = acc.toNat + 88
        rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
      have hInfo16Nat : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
        rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; rfl
      have hNotLam : ¬ (a - info.lamportsPtr < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hNotOwn : ¬ (a - info.ownerPtr < 32) :=
        u64_sub_ge_of_disj (a := a) (p := info.ownerPtr) (w := 32)
          (by have : (32 : UInt64).toNat = 32 := rfl; omega) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
      have hNotInfo16 : ¬ (a - (info.infoPtr + 16) < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.infoPtr + 16) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hNotLam8 : ¬ (a - (info.lamportsPtr + 8) < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr + 8) (w := 8)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      let maxL : UInt64 :=
        if !memEq32 origMem info.ownerPtr inv.progKeyPtr then (0 : UInt64)
        else if memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen then
          if memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
            memReadU64 proposedMem (info.infoPtr + 16)
          else info.dataLen + MAX_PERMITTED_DATA_INCREASE
        else info.dataLen
      have hMaxLe : maxL.toNat ≤ (s.readU64 (acc + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
        have hAddNat : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
            (s.readU64 (acc + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          rw [hDl, u64_add_toNat_noWrap hDlNW]
        dsimp only [maxL]
        split
        · simp
        · split
          · split
            · rename_i hle; have := UInt64.le_iff_toNat_le.mp hle; omega
            · omega
          · rw [hDl]; omega
      have hNotData : ¬ (a - info.dataPtr < maxL) :=
        u64_sub_ge_of_disj (a := a) (p := info.dataPtr) (w := maxL) (by omega) (by omega)
      simp only [CpiWriteWindow.contains, decide_eq_false hNotLam, decide_eq_false hNotOwn,
        decide_eq_false hNotInfo16, decide_eq_false hNotLam8]
      have hNotData' : decide (a - info.dataPtr < maxL) = false := decide_eq_false hNotData
      change ((_ && false) || (_ && (false || false || false || decide (a - info.dataPtr < maxL)))) = false
      rw [hNotData']; simp

private theorem cpiAccountWritable_false_of_not_owned_and_data
    {origMem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {pool : AccountView} {a : UInt64}
    (hPoolMem : inAccMem pool (88 + InsPoolOff.size.toNat))
    (hLam : info.lamportsPtr = pool + ABI.accLamportsOffset)
    (hNotOwned : memEq32 origMem info.ownerPtr inv.progKeyPtr = false)
    (hInData : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat ≤ a.toNat ∧
               a.toNat < (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8) :
    cpiAccountWritable origMem proposedMem inv info a = false := by
  unfold cpiAccountWritable
  cases hw : cpiWriteWindowOf origMem proposedMem inv info with
  | none => rfl
  | some win =>
    unfold cpiWriteWindowOf at hw
    split at hw
    · cases hw
    · injection hw with hwin; subst hwin
      have hPSz : InsPoolOff.size.toNat = 152 := rfl
      have hLamNat : info.lamportsPtr.toNat = pool.toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by have := hPoolMem.2; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; rfl
      have hTotNat : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
        have hDP : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
          change (pool + 88).toNat = pool.toNat + 88
          rw [u64_add_toNat_noWrap (by have := hPoolMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
        rw [u64_add_toNat_noWrap (by have := hPoolMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; omega), hDP]; rfl
      have hNotLam : ¬ (a - info.lamportsPtr < 8) :=
        u64_sub_ge_of_disj (a := a) (p := info.lamportsPtr) (w := 8)
          (by have := hPoolMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      simp [CpiWriteWindow.contains, hNotOwned, hNotLam]

private theorem peel_accs7_alloc {β : Type} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {f : Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (hSpLo : 56 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  a0
      storeU64 accs7 8  a1
      storeU64 accs7 16 a2
      storeU64 accs7 24 a3
      storeU64 accs7 32 a4
      storeU64 accs7 40 a5
      storeU64 accs7 48 a6
      f accs7) s = .ok r s') :
    ∃ (accs7 : Ptr) (s1 : SvmState),
      accs7 = s.stackSp - 56 ∧ s1.stackSp = accs7 ∧ s1.stackSp.toNat = s.stackSp.toNat - 56 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧
      s1.readU64 (accs7 + 0) = a0 ∧ s1.readU64 (accs7 + 8) = a1 ∧
      s1.readU64 (accs7 + 16) = a2 ∧ s1.readU64 (accs7 + 24) = a3 ∧
      s1.readU64 (accs7 + 32) = a4 ∧ s1.readU64 (accs7 + 40) = a5 ∧
      s1.readU64 (accs7 + 48) = a6 ∧ f accs7 s1 = .ok r s' := by
  rcases (do_bind_ok_iff ..).mp h with ⟨accs7, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 56 accs7 s s0).mp hAl with ⟨hEqA, hs0⟩
  have h56 : ((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  rw [h56] at hEqA; subst hs0
  have hANat : accs7.toNat = s.stackSp.toNat - 56 := by
    rw [hEqA, u64_sub_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; rfl
  have hAHi : accs7.toNat + 56 ≤ STACK_MEM_HI.toNat := by omega
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store64 h
  replace h := peel_store64 h
  have hAdd : ∀ k : UInt64, k.toNat ≤ 56 → (accs7 + k).toNat = accs7.toNat + k.toNat :=
    fun k hk => u64_add_toNat_noWrap (by omega)
  have hOut1 : ∀ (st : SvmState) (k v x : UInt64), k.toNat + 8 ≤ 56 → STACK_MEM_HI.toNat ≤ x.toNat →
      (st.writeU64 (accs7 + k) v).mem x = st.mem x := fun st k v x hk hx =>
    mem_writeU64_outside_span st _ x v (by rw [hAdd k (by omega)]; omega)
      (fun hin => by unfold inSpan at hin; rw [hAdd k (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hRd : ∀ (st : SvmState) (k1 k2 v : UInt64), k1.toNat + 8 ≤ 56 → k2.toNat + 8 ≤ 56 →
      (k1.toNat + 8 ≤ k2.toNat ∨ k2.toNat + 8 ≤ k1.toNat) →
      (st.writeU64 (accs7 + k1) v).readU64 (accs7 + k2) = st.readU64 (accs7 + k2) := fun st k1 k2 v hk1 hk2 hD =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hAdd k1 (by omega)]; omega) (by rw [hAdd k2 (by omega)]; omega)
      (by unfold spansDisjoint; rw [hAdd k1 (by omega), hAdd k2 (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  let s1 := ((((((({ s with stackSp := accs7 }.writeU64 (accs7 + 0) a0).writeU64
    (accs7 + 8) a1).writeU64 (accs7 + 16) a2).writeU64 (accs7 + 24) a3).writeU64
    (accs7 + 32) a4).writeU64 (accs7 + 40) a5).writeU64 (accs7 + 48) a6)
  refine ⟨accs7, s1, hEqA, rfl, hANat, rfl, rfl, fun x hx => by
      dsimp only [s1]
      rw [hOut1 _ 48 _ x (by decide) hx, hOut1 _ 40 _ x (by decide) hx, hOut1 _ 32 _ x (by decide) hx,
          hOut1 _ 24 _ x (by decide) hx, hOut1 _ 16 _ x (by decide) hx, hOut1 _ 8 _ x (by decide) hx,
          hOut1 _ 0 _ x (by decide) hx],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> (
    dsimp only [s1]; repeat rw [hRd _ _ _ _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _)

private def cpi7CoreSetup (buf : Ptr) (percProg a0 a1 a2 a3 a4 a5 a6 : AccountView)
    (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  storeU8  data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas        a0 1 0
  CPI.writeMeta (metas + 16) a1 1 0
  CPI.writeMeta (metas + 32) a2 0 1
  CPI.writeMeta (metas + 48) a3 1 0
  CPI.writeMeta (metas + 64) a4 0 0
  CPI.writeMeta (metas + 80) a5 1 0
  CPI.writeMeta (metas + 96) a6 0 0
  CPI.writeAccountInfo infos         a0
  CPI.writeAccountInfo (infos + 56)  a1
  CPI.writeAccountInfo (infos + 112) a2
  CPI.writeAccountInfo (infos + 168) a3
  CPI.writeAccountInfo (infos + 224) a4
  CPI.writeAccountInfo (infos + 280) a5
  CPI.writeAccountInfo (infos + 336) a6
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9

private def mkAccInfo (s : SvmState) (infoPtr : Ptr) (a : AccountView) : CpiAccountInfo :=
  { infoPtr     := infoPtr
    keyPtr      := AccountView.keyPtr a
    lamportsPtr := a + ABI.accLamportsOffset
    dataLen     := s.readU64 (a + ABI.accDataLenOffset)
    dataPtr     := AccountView.dataPtr a
    ownerPtr    := AccountView.ownerPtr a
    isSigner    := s.mem (a + ABI.accIsSignerOffset) != 0
    isWritable  := s.mem (a + ABI.accIsWritableOffset) != 0 }

private theorem cpi7CoreSetup_ok {β : Type} {buf : Ptr} {percProg a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {op : UInt8} {amount : UInt64} {f : Unit → SolanaM β} {r : β} {s0 s' : SvmState}
    (hB : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hAccMem : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6], inAccMem a 88)
    (h : (cpi7CoreSetup buf percProg a0 a1 a2 a3 a4 a5 a6 op amount >>= f) s0 = .ok r s') :
    ∃ s1, s1.stackSp = s0.stackSp ∧ s1.cpiHandler = s0.cpiHandler ∧
      s1.callerProgramId = s0.callerProgramId ∧ s1.txDataAllocated = s0.txDataAllocated ∧
      (∀ x : UInt64, ¬ inSpanNat buf 560 x → s1.mem x = s0.mem x) ∧
      s1.readU64 buf = AccountView.keyPtr percProg ∧ s1.readU64 (buf + 8) = buf + 40 ∧
      s1.readU64 (buf + 16) = 7 ∧ s1.readU64 (buf + 24) = buf + 544 ∧ s1.readU64 (buf + 32) = 9 ∧
      s1.mem (buf + 544) = op ∧ s1.readU64 (buf + 545) = amount ∧
      s1.readU64 (buf + 56) = AccountView.keyPtr a1 ∧ s1.mem (buf + 64) = 1 ∧
      decodeCpiInfos s1.mem (buf + 152) 7 =
        [mkAccInfo s0 (buf + 152) a0, mkAccInfo s0 (buf + 208) a1, mkAccInfo s0 (buf + 264) a2,
         mkAccInfo s0 (buf + 320) a3, mkAccInfo s0 (buf + 376) a4, mkAccInfo s0 (buf + 432) a5,
         mkAccInfo s0 (buf + 488) a6] ∧
      f () s1 = .ok r s' := by
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hAdd : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn ≤ 560 → (buf + k).toNat = buf.toNat + kn :=
    fun k kn hk hle => cpiBuf_add hB k kn hk hle
  have hSubOut : ∀ (sA sB : SvmState) (k : UInt64) (kn len : Nat), k.toNat = kn → kn + len ≤ 560 →
      (∀ x, ¬ inSpanNat (buf + k) len x → sB.mem x = sA.mem x) →
      ∀ x, (x.toNat < buf.toNat + kn ∨ buf.toNat + kn + len ≤ x.toNat) → sB.mem x = sA.mem x :=
    fun sA sB k kn len hk hle hF x hx => hF x (fun hin => by
      have hkn := hAdd k kn hk (by omega); have := hin.1; have := hin.2; omega)
  have hSub560 : ∀ (sA sB : SvmState) (k : UInt64) (kn len : Nat), k.toNat = kn → kn + len ≤ 560 →
      (∀ x, ¬ inSpanNat (buf + k) len x → sB.mem x = sA.mem x) →
      ∀ x, ¬ inSpanNat buf 560 x → sB.mem x = sA.mem x :=
    fun sA sB k kn len hk hle hF x hx => hSubOut sA sB k kn len hk hle hF x (by
      unfold inSpanNat at hx; omega)
  have hAccPres : ∀ (sA : SvmState) (a : AccountView), inAccMem a 88 →
      (∀ x, ¬ inSpanNat buf 560 x → sA.mem x = s0.mem x) →
      sA.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) ∧
      sA.mem (a + ABI.accIsSignerOffset) = s0.mem (a + ABI.accIsSignerOffset) ∧
      sA.mem (a + ABI.accIsWritableOffset) = s0.mem (a + ABI.accIsWritableOffset) := by
    intro sA a hAM hOut
    have hDl : inAccMem (a + ABI.accDataLenOffset) 8 := inAccMem_sub hAM (by decide)
    have hSg : inAccMem (a + ABI.accIsSignerOffset) 1 := inAccMem_sub hAM (by decide)
    have hWr : inAccMem (a + ABI.accIsWritableOffset) 1 := inAccMem_sub hAM (by decide)
    exact ⟨readU64_eq_of_memEqRange (Nat.le_of_lt hDl.2) (fun x hx => hOut x (fun hin => by
        unfold inSpan at hx; have := hDl.1; have := hin.2; omega)),
      hOut _ (fun hin => by have := hSg.1; have := hin.2; omega),
      hOut _ (fun hin => by have := hWr.1; have := hin.2; omega)⟩
  unfold cpi7CoreSetup at h
  simp only [bind_assoc, u64_add_assoc,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (40 : UInt64) + 64 = 104 from rfl,
    show (40 : UInt64) + 80 = 120 from rfl, show (40 : UInt64) + 96 = 136 from rfl,
    show (152 : UInt64) + 56 = 208 from rfl, show (152 : UInt64) + 112 = 264 from rfl,
    show (152 : UInt64) + 168 = 320 from rfl, show (152 : UInt64) + 224 = 376 from rfl,
    show (152 : UInt64) + 280 = 432 from rfl, show (152 : UInt64) + 336 = 488 from rfl] at h
  replace h := peel_store8 h
  replace h := peel_store64 h
  simp only [u64_add_assoc, show (544 : UInt64) + 0 = 544 from rfl, show (544 : UInt64) + 1 = 545 from rfl] at h
  let sD := (s0.writeU8 (buf + 544) op).writeU64 (buf + 545) amount
  have hDOut : ∀ x, ¬ inSpanNat (buf + 544) 9 x → sD.mem x = s0.mem x := fun x hx => by
    have h544 := hAdd 544 544 rfl (by decide); have h545 := hAdd 545 545 rfl (by decide)
    rw [mem_writeU64_outside_span _ _ x amount (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x op (fun heq => hx ⟨by rw [heq]; omega, by rw [heq]; omega⟩)]
  have hDOp : sD.mem (buf + 544) = op := by
    have h544 := hAdd 544 544 rfl (by decide); have h545 := hAdd 545 545 rfl (by decide)
    rw [mem_writeU64_outside_span _ _ (buf + 544) amount (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega),
        mem_writeU8_same]
  have hDAmt : sD.readU64 (buf + 545) = amount := SvmState.readU64_writeU64_same _ _ _
  have hD560 : ∀ x, ¬ inSpanNat buf 560 x → sD.mem x = s0.mem x := hSub560 s0 sD 544 544 9 rfl (by decide) hDOut
  obtain ⟨sM0, hSpM0, hCpM0, hCaM0, hTxM0, _, _, _, hOutM0, h⟩ := peel_writeMeta_s (by rw [hAdd 40 40 rfl (by decide)]; omega) h
  obtain ⟨sM1, hSpM1, hCpM1, hCaM1, hTxM1, hM1Pk, hM1W, _, hOutM1, h⟩ := peel_writeMeta_s (by rw [hAdd 56 56 rfl (by decide)]; omega) h
  obtain ⟨sM2, hSpM2, hCpM2, hCaM2, hTxM2, _, _, _, hOutM2, h⟩ := peel_writeMeta_s (by rw [hAdd 72 72 rfl (by decide)]; omega) h
  obtain ⟨sM3, hSpM3, hCpM3, hCaM3, hTxM3, _, _, _, hOutM3, h⟩ := peel_writeMeta_s (by rw [hAdd 88 88 rfl (by decide)]; omega) h
  obtain ⟨sM4, hSpM4, hCpM4, hCaM4, hTxM4, _, _, _, hOutM4, h⟩ := peel_writeMeta_s (by rw [hAdd 104 104 rfl (by decide)]; omega) h
  obtain ⟨sM5, hSpM5, hCpM5, hCaM5, hTxM5, _, _, _, hOutM5, h⟩ := peel_writeMeta_s (by rw [hAdd 120 120 rfl (by decide)]; omega) h
  obtain ⟨sM6, hSpM6, hCpM6, hCaM6, hTxM6, _, _, _, hOutM6, h⟩ := peel_writeMeta_s (by rw [hAdd 136 136 rfl (by decide)]; omega) h
  obtain ⟨sI0, hSpI0, hCpI0, hCaI0, hTxI0, hI0k, hI0l, hI0dl, hI0d, hI0o, hI0s, hI0w, hOutI0, h⟩ := peel_writeAccInfo_s (by rw [hAdd 152 152 rfl (by decide)]; omega) h
  obtain ⟨sI1, hSpI1, hCpI1, hCaI1, hTxI1, hI1k, hI1l, hI1dl, hI1d, hI1o, hI1s, hI1w, hOutI1, h⟩ := peel_writeAccInfo_s (by rw [hAdd 208 208 rfl (by decide)]; omega) h
  obtain ⟨sI2, hSpI2, hCpI2, hCaI2, hTxI2, hI2k, hI2l, hI2dl, hI2d, hI2o, hI2s, hI2w, hOutI2, h⟩ := peel_writeAccInfo_s (by rw [hAdd 264 264 rfl (by decide)]; omega) h
  obtain ⟨sI3, hSpI3, hCpI3, hCaI3, hTxI3, hI3k, hI3l, hI3dl, hI3d, hI3o, hI3s, hI3w, hOutI3, h⟩ := peel_writeAccInfo_s (by rw [hAdd 320 320 rfl (by decide)]; omega) h
  obtain ⟨sI4, hSpI4, hCpI4, hCaI4, hTxI4, hI4k, hI4l, hI4dl, hI4d, hI4o, hI4s, hI4w, hOutI4, h⟩ := peel_writeAccInfo_s (by rw [hAdd 376 376 rfl (by decide)]; omega) h
  obtain ⟨sI5, hSpI5, hCpI5, hCaI5, hTxI5, hI5k, hI5l, hI5dl, hI5d, hI5o, hI5s, hI5w, hOutI5, h⟩ := peel_writeAccInfo_s (by rw [hAdd 432 432 rfl (by decide)]; omega) h
  obtain ⟨sI6, hSpI6, hCpI6, hCaI6, hTxI6, hI6k, hI6l, hI6dl, hI6d, hI6o, hI6s, hI6w, hOutI6, h⟩ := peel_writeAccInfo_s (by rw [hAdd 488 488 rfl (by decide)]; omega) h
  obtain ⟨s1, hSp1, hCp1, hCa1, hTx1, hPk1, hMp1, hNm1, hDp1, hDl1, hOut1, h⟩ := peel_writeInst_s (by omega) h
  have hOut1' : ∀ x, (x.toNat < buf.toNat ∨ buf.toNat + 40 ≤ x.toNat) → s1.mem x = sI6.mem x := fun x hx =>
    hOut1 x (fun hin => by have := hin.1; have := hin.2; omega)
  have h560M6 : ∀ x, ¬ inSpanNat buf 560 x → sM6.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 136 136 10 rfl (by decide) hOutM6 x hx, hSub560 _ _ 120 120 10 rfl (by decide) hOutM5 x hx,
        hSub560 _ _ 104 104 10 rfl (by decide) hOutM4 x hx, hSub560 _ _ 88 88 10 rfl (by decide) hOutM3 x hx,
        hSub560 _ _ 72 72 10 rfl (by decide) hOutM2 x hx, hSub560 _ _ 56 56 10 rfl (by decide) hOutM1 x hx,
        hSub560 _ _ 40 40 10 rfl (by decide) hOutM0 x hx, hD560 x hx]
  have h560I0 : ∀ x, ¬ inSpanNat buf 560 x → sI0.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 152 152 51 rfl (by decide) hOutI0 x hx, h560M6 x hx]
  have h560I1 : ∀ x, ¬ inSpanNat buf 560 x → sI1.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 208 208 51 rfl (by decide) hOutI1 x hx, h560I0 x hx]
  have h560I2 : ∀ x, ¬ inSpanNat buf 560 x → sI2.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 264 264 51 rfl (by decide) hOutI2 x hx, h560I1 x hx]
  have h560I3 : ∀ x, ¬ inSpanNat buf 560 x → sI3.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 320 320 51 rfl (by decide) hOutI3 x hx, h560I2 x hx]
  have h560I4 : ∀ x, ¬ inSpanNat buf 560 x → sI4.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 376 376 51 rfl (by decide) hOutI4 x hx, h560I3 x hx]
  have h560I5 : ∀ x, ¬ inSpanNat buf 560 x → sI5.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 432 432 51 rfl (by decide) hOutI5 x hx, h560I4 x hx]
  have h560I6 : ∀ x, ¬ inSpanNat buf 560 x → sI6.mem x = s0.mem x := fun x hx => by
    rw [hSub560 _ _ 488 488 51 rfl (by decide) hOutI6 x hx, h560I5 x hx]
  have h560All : ∀ x, ¬ inSpanNat buf 560 x → s1.mem x = s0.mem x := fun x hx => by
    rw [hOut1' x (by unfold inSpanNat at hx; omega), h560I6 x hx]
  have hEqData : ∀ x, buf.toNat + 544 ≤ x.toNat → x.toNat < buf.toNat + 553 → s1.mem x = sD.mem x := fun x hLo hHi => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inr (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inr (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inr (by omega)),
        hSubOut _ _ 320 320 51 rfl (by decide) hOutI3 x (Or.inr (by omega)), hSubOut _ _ 264 264 51 rfl (by decide) hOutI2 x (Or.inr (by omega)),
        hSubOut _ _ 208 208 51 rfl (by decide) hOutI1 x (Or.inr (by omega)), hSubOut _ _ 152 152 51 rfl (by decide) hOutI0 x (Or.inr (by omega)),
        hSubOut _ _ 136 136 10 rfl (by decide) hOutM6 x (Or.inr (by omega)), hSubOut _ _ 120 120 10 rfl (by decide) hOutM5 x (Or.inr (by omega)),
        hSubOut _ _ 104 104 10 rfl (by decide) hOutM4 x (Or.inr (by omega)), hSubOut _ _ 88 88 10 rfl (by decide) hOutM3 x (Or.inr (by omega)),
        hSubOut _ _ 72 72 10 rfl (by decide) hOutM2 x (Or.inr (by omega)), hSubOut _ _ 56 56 10 rfl (by decide) hOutM1 x (Or.inr (by omega)),
        hSubOut _ _ 40 40 10 rfl (by decide) hOutM0 x (Or.inr (by omega))]
  have hEqMeta1 : ∀ x, buf.toNat + 56 ≤ x.toNat → x.toNat < buf.toNat + 66 → s1.mem x = sM1.mem x := fun x hLo hHi => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inl (by omega)),
        hSubOut _ _ 320 320 51 rfl (by decide) hOutI3 x (Or.inl (by omega)), hSubOut _ _ 264 264 51 rfl (by decide) hOutI2 x (Or.inl (by omega)),
        hSubOut _ _ 208 208 51 rfl (by decide) hOutI1 x (Or.inl (by omega)), hSubOut _ _ 152 152 51 rfl (by decide) hOutI0 x (Or.inl (by omega)),
        hSubOut _ _ 136 136 10 rfl (by decide) hOutM6 x (Or.inl (by omega)), hSubOut _ _ 120 120 10 rfl (by decide) hOutM5 x (Or.inl (by omega)),
        hSubOut _ _ 104 104 10 rfl (by decide) hOutM4 x (Or.inl (by omega)), hSubOut _ _ 88 88 10 rfl (by decide) hOutM3 x (Or.inl (by omega)),
        hSubOut _ _ 72 72 10 rfl (by decide) hOutM2 x (Or.inl (by omega))]
  have hInfoEq : ∀ (sBase : SvmState) (k : UInt64) (kn : Nat) (a : AccountView),
      k.toNat = kn → kn + 56 ≤ 560 →
      (∀ x, buf.toNat + kn ≤ x.toNat → x.toNat < buf.toNat + kn + 51 → s1.mem x = sBase.mem x) →
      sBase.readU64 (buf + k) = AccountView.keyPtr a →
      sBase.readU64 (buf + k + 8) = a + ABI.accLamportsOffset →
      sBase.readU64 (buf + k + 16) = s0.readU64 (a + ABI.accDataLenOffset) →
      sBase.readU64 (buf + k + 24) = AccountView.dataPtr a →
      sBase.readU64 (buf + k + 32) = AccountView.ownerPtr a →
      sBase.mem (buf + k + 48) = s0.mem (a + ABI.accIsSignerOffset) →
      sBase.mem (buf + k + 49) = s0.mem (a + ABI.accIsWritableOffset) →
      ({ infoPtr := buf + k, keyPtr := memReadU64 s1.mem (buf + k),
         lamportsPtr := memReadU64 s1.mem (buf + k + 8), dataLen := memReadU64 s1.mem (buf + k + 16),
         dataPtr := memReadU64 s1.mem (buf + k + 24), ownerPtr := memReadU64 s1.mem (buf + k + 32),
         isSigner := s1.mem (buf + k + 48) != 0, isWritable := s1.mem (buf + k + 49) != 0 } : CpiAccountInfo) =
      mkAccInfo s0 (buf + k) a := by
    intro sBase k kn a hk hkn hEq hkP hlP hdlP hdP hoP hsP hwP
    have hK := hAdd k kn hk (by omega)
    have h8 : (buf + k + 8).toNat = buf.toNat + kn + 8 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hK]; rfl
    have h16 : (buf + k + 16).toNat = buf.toNat + kn + 16 := by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), hK]; rfl
    have h24 : (buf + k + 24).toNat = buf.toNat + kn + 24 := by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega), hK]; rfl
    have h32 : (buf + k + 32).toNat = buf.toNat + kn + 32 := by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), hK]; rfl
    have h48 : (buf + k + 48).toNat = buf.toNat + kn + 48 := by rw [u64_add_toNat_noWrap (by have : (48 : UInt64).toNat = 48 := rfl; omega), hK]; rfl
    have h49 : (buf + k + 49).toNat = buf.toNat + kn + 49 := by rw [u64_add_toNat_noWrap (by have : (49 : UInt64).toNat = 49 := rfl; omega), hK]; rfl
    have r0 : s1.readU64 (buf + k) = sBase.readU64 (buf + k) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have r1 : s1.readU64 (buf + k + 8) = sBase.readU64 (buf + k + 8) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have r2 : s1.readU64 (buf + k + 16) = sBase.readU64 (buf + k + 16) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have r3 : s1.readU64 (buf + k + 24) = sBase.readU64 (buf + k + 24) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have r4 : s1.readU64 (buf + k + 32) = sBase.readU64 (buf + k + 32) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
    simp only [mkAccInfo, memReadU64_eq_readU64, r0, r1, r2, r3, r4,
      hEq (buf + k + 48) (by omega) (by omega), hEq (buf + k + 49) (by omega) (by omega),
      hkP, hlP, hdlP, hdP, hoP, hsP, hwP]
  have hP0 := hAccPres sM6 a0 (hAccMem a0 (by simp)) h560M6
  have hP1 := hAccPres sI0 a1 (hAccMem a1 (by simp)) h560I0
  have hP2 := hAccPres sI1 a2 (hAccMem a2 (by simp)) h560I1
  have hP3 := hAccPres sI2 a3 (hAccMem a3 (by simp)) h560I2
  have hP4 := hAccPres sI3 a4 (hAccMem a4 (by simp)) h560I3
  have hP5 := hAccPres sI4 a5 (hAccMem a5 (by simp)) h560I4
  have hP6 := hAccPres sI5 a6 (hAccMem a6 (by simp)) h560I5
  have hInfo0 := hInfoEq sI0 152 152 a0 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inl (by omega)),
        hSubOut _ _ 320 320 51 rfl (by decide) hOutI3 x (Or.inl (by omega)), hSubOut _ _ 264 264 51 rfl (by decide) hOutI2 x (Or.inl (by omega)),
        hSubOut _ _ 208 208 51 rfl (by decide) hOutI1 x (Or.inl (by omega))])
    hI0k hI0l (hI0dl.trans hP0.1) hI0d hI0o (hI0s.trans hP0.2.1) (hI0w.trans hP0.2.2)
  have hInfo1 := hInfoEq sI1 208 208 a1 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inl (by omega)),
        hSubOut _ _ 320 320 51 rfl (by decide) hOutI3 x (Or.inl (by omega)), hSubOut _ _ 264 264 51 rfl (by decide) hOutI2 x (Or.inl (by omega))])
    hI1k hI1l (hI1dl.trans hP1.1) hI1d hI1o (hI1s.trans hP1.2.1) (hI1w.trans hP1.2.2)
  have hInfo2 := hInfoEq sI2 264 264 a2 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inl (by omega)),
        hSubOut _ _ 320 320 51 rfl (by decide) hOutI3 x (Or.inl (by omega))])
    hI2k hI2l (hI2dl.trans hP2.1) hI2d hI2o (hI2s.trans hP2.2.1) (hI2w.trans hP2.2.2)
  have hInfo3 := hInfoEq sI3 320 320 a3 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega)), hSubOut _ _ 376 376 51 rfl (by decide) hOutI4 x (Or.inl (by omega))])
    hI3k hI3l (hI3dl.trans hP3.1) hI3d hI3o (hI3s.trans hP3.2.1) (hI3w.trans hP3.2.2)
  have hInfo4 := hInfoEq sI4 376 376 a4 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega)),
        hSubOut _ _ 432 432 51 rfl (by decide) hOutI5 x (Or.inl (by omega))])
    hI4k hI4l (hI4dl.trans hP4.1) hI4d hI4o (hI4s.trans hP4.2.1) (hI4w.trans hP4.2.2)
  have hInfo5 := hInfoEq sI5 432 432 a5 rfl (by decide) (fun x hL hH => by
    rw [hOut1' x (Or.inr (by omega)), hSubOut _ _ 488 488 51 rfl (by decide) hOutI6 x (Or.inl (by omega))])
    hI5k hI5l (hI5dl.trans hP5.1) hI5d hI5o (hI5s.trans hP5.2.1) (hI5w.trans hP5.2.2)
  have hInfo6 := hInfoEq sI6 488 488 a6 rfl (by decide) (fun x hL hH => hOut1' x (Or.inr (by omega)))
    hI6k hI6l (hI6dl.trans hP6.1) hI6d hI6o (hI6s.trans hP6.2.1) (hI6w.trans hP6.2.2)
  refine ⟨s1, by rw [hSp1, hSpI6, hSpI5, hSpI4, hSpI3, hSpI2, hSpI1, hSpI0, hSpM6, hSpM5, hSpM4, hSpM3, hSpM2, hSpM1, hSpM0]; rfl,
    by rw [hCp1, hCpI6, hCpI5, hCpI4, hCpI3, hCpI2, hCpI1, hCpI0, hCpM6, hCpM5, hCpM4, hCpM3, hCpM2, hCpM1, hCpM0]; rfl,
    by rw [hCa1, hCaI6, hCaI5, hCaI4, hCaI3, hCaI2, hCaI1, hCaI0, hCaM6, hCaM5, hCaM4, hCaM3, hCaM2, hCaM1, hCaM0]; rfl,
    by rw [hTx1, hTxI6, hTxI5, hTxI4, hTxI3, hTxI2, hTxI1, hTxI0, hTxM6, hTxM5, hTxM4, hTxM3, hTxM2, hTxM1, hTxM0]; rfl,
    h560All, hPk1, hMp1, hNm1, hDp1, hDl1, ?_, ?_, ?_, ?_, ?_, h⟩
  · rw [hEqData (buf + 544) (by rw [hAdd 544 544 rfl (by decide)]; omega) (by rw [hAdd 544 544 rfl (by decide)]; omega), hDOp]
  · rw [readU64_eq_of_memEqRange (s2 := sD) (by rw [hAdd 545 545 rfl (by decide)]; omega)
      (fun x hx => hEqData x (by unfold inSpan at hx; rw [hAdd 545 545 rfl (by decide)] at hx; omega)
        (by unfold inSpan at hx; rw [hAdd 545 545 rfl (by decide)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)), hDAmt]
  · rw [readU64_eq_of_memEqRange (s2 := sM1) (by rw [hAdd 56 56 rfl (by decide)]; omega)
      (fun x hx => hEqMeta1 x (by unfold inSpan at hx; rw [hAdd 56 56 rfl (by decide)] at hx; omega)
        (by unfold inSpan at hx; rw [hAdd 56 56 rfl (by decide)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)), hM1Pk]
  · have h64 : buf + 64 = buf + 56 + 8 := by rw [u64_add_assoc]; rfl
    rw [hEqMeta1 (buf + 64) (by rw [hAdd 64 64 rfl (by decide)]; omega) (by rw [hAdd 64 64 rfl (by decide)]; omega), h64, hM1W]
  · simp only [decodeCpiInfos, u64_add_assoc,
      show (152 : UInt64) + 56 = 208 from rfl, show (208 : UInt64) + 56 = 264 from rfl,
      show (264 : UInt64) + 56 = 320 from rfl, show (320 : UInt64) + 56 = 376 from rfl,
      show (376 : UInt64) + 56 = 432 from rfl, show (432 : UInt64) + 56 = 488 from rfl]
    simp only [← u64_add_assoc]
    rw [hInfo0, hInfo1, hInfo2, hInfo3, hInfo4, hInfo5, hInfo6]

private theorem cpi_mkt_readU64_eq_proposed {origMem proposedMem s'Mem : UInt64 → UInt8}
    {inv : CpiInvocation} {mkt : AccountView} {mktInfo : CpiAccountInfo} {off : UInt64}
    (hMem : mktInfo ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv mktInfo = true)
    (hOwn : memEq32 origMem mktInfo.ownerPtr inv.progKeyPtr = true)
    (hDp : mktInfo.dataPtr = AccountView.dataPtr mkt)
    (hDlGe : MktOff.size.toNat ≤ mktInfo.dataLen.toNat)
    (hDlNW : mktInfo.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hMktMem : inAccMem mkt (88 + MktOff.size.toNat))
    (hOffFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hCommit : ∀ a : UInt64, s'Mem a = if cpiAddrWritable origMem proposedMem inv a then proposedMem a else origMem a) :
    memReadU64 s'Mem (AccountView.dataPtr mkt + off) = memReadU64 proposedMem (AccountView.dataPtr mkt + off) := by
  have hDP : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    change (mkt + 88).toNat = mkt.toNat + 88
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hOffNat : (AccountView.dataPtr mkt + off).toNat = mkt.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; omega), hDP]
  have hByte : ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) 8 x → s'Mem x = proposedMem x := fun x hx => by
    unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIn : x - mktInfo.dataPtr < mktInfo.dataLen := by
      rw [UInt64.lt_iff_toNat_lt, hDp, u64_sub_toNat_noWrap (by omega), hDP]; omega
    rw [hCommit x, cpiAddrWritable_of_owned_data origMem proposedMem inv mktInfo x hMem hWrt hOwn hDlNW hIn]; rfl
  let sA : SvmState := { SvmState.empty with mem := s'Mem }
  let sB : SvmState := { SvmState.empty with mem := proposedMem }
  exact readU64_eq_of_memEqRange (s1 := sA) (s2 := sB) (by have := hMktMem.2; omega) hByte

private theorem cpi_mkt_readU8_eq_proposed {origMem proposedMem s'Mem : UInt64 → UInt8}
    {inv : CpiInvocation} {mkt : AccountView} {mktInfo : CpiAccountInfo} {off : UInt64}
    (hMem : mktInfo ∈ inv.infos) (hWrt : cpiMetaAllowsWrite origMem inv mktInfo = true)
    (hOwn : memEq32 origMem mktInfo.ownerPtr inv.progKeyPtr = true)
    (hDp : mktInfo.dataPtr = AccountView.dataPtr mkt)
    (hDlGe : MktOff.size.toNat ≤ mktInfo.dataLen.toNat)
    (hDlNW : mktInfo.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hMktMem : inAccMem mkt (88 + MktOff.size.toNat))
    (hOffFit : off.toNat < MktOff.size.toNat)
    (hCommit : ∀ a : UInt64, s'Mem a = if cpiAddrWritable origMem proposedMem inv a then proposedMem a else origMem a) :
    s'Mem (AccountView.dataPtr mkt + off) = proposedMem (AccountView.dataPtr mkt + off) := by
  have hDP : (AccountView.dataPtr mkt).toNat = mkt.toNat + 88 := by
    change (mkt + 88).toNat = mkt.toNat + 88
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  have hOffNat : (AccountView.dataPtr mkt + off).toNat = mkt.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := hMktMem.2; omega), hDP]
  have hIn : (AccountView.dataPtr mkt + off) - mktInfo.dataPtr < mktInfo.dataLen := by
    rw [UInt64.lt_iff_toNat_lt, hDp, u64_sub_toNat_noWrap (by omega), hDP]; omega
  rw [hCommit _, cpiAddrWritable_of_owned_data origMem proposedMem inv mktInfo _ hMem hWrt hOwn hDlNW hIn]; rfl

private theorem cpiMetaAllowsWrite_mkt_at_1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {buf : Ptr} {mkt : AccountView} {mktInfo : CpiAccountInfo}
    (hMp : inv.metasPtr = buf + 40) (hMl : inv.metasLen = 7) (hBuf40 : buf + 40 ≠ 0)
    (hMeta1Pk : memReadU64 mem (buf + 56) = AccountView.keyPtr mkt)
    (hMeta1W : mem (buf + 64) = 1) (hMktW : mktInfo.isWritable = true)
    (hMktK : mktInfo.keyPtr = AccountView.keyPtr mkt) :
    cpiMetaAllowsWrite mem inv mktInfo = true := by
  unfold cpiMetaAllowsWrite
  have hNotF : (!mktInfo.isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    rw [hMktW, hMl, hMp]; simp [beq_eq_false_iff_ne.mpr hBuf40]
  rw [hNotF]; simp only [Bool.false_eq_true, ↓reduceIte, hMl, hMp]
  rw [show (7 : UInt64).toNat = 7 from rfl]
  simp only [decodeCpiMetas, List.any_cons, Bool.or_eq_true, Bool.and_eq_true]
  right; left
  have h56 : buf + 40 + 16 = buf + 56 := by rw [u64_add_assoc]; rfl
  have h64 : buf + 40 + 16 + 8 = buf + 64 := by rw [u64_add_assoc, u64_add_assoc]; rfl
  rw [h64, h56, hMeta1W, hMeta1Pk, hMktK]
  exact ⟨by decide, memEq32_self mem _⟩

private theorem inAccMem_of_slotDisj {s : SvmState} {acc : AccountView} {p : UInt64} {w : Nat}
    (h : accSlotDisjointFrom s acc p w) : inAccMem acc 88 :=
  ⟨h.1, by have := h.2.2.1; omega⟩

private theorem cpiDepositInsurance_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {amount : UInt64} {s s' : SvmState}
    (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = owner) (hA3 : s.readU64 (accs7 + 24) = srcTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount s = .ok () s') :
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat + amount.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) + amount ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) := by
  unfold cpiDepositInsurance at h
  replace h := peel_load64 h; rw [hA0] at h
  replace h := peel_load64 h; rw [hA1] at h
  replace h := peel_load64 h; rw [hA2] at h
  replace h := peel_load64 h; rw [hA3] at h
  replace h := peel_load64 h; rw [hA4] at h
  replace h := peel_load64 h; rw [hA5] at h
  replace h := peel_load64 h; rw [hA6] at h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 560 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h560 : ((560 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 560 := by decide
  rw [h560] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 560 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (560 : UInt64).toNat = 560 := rfl; omega)]; rfl
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by omega
  have hAccMem7 : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
  have hSetup : (cpi7CoreSetup buf percProg dex mkt owner srcTok mint vaultPda tokProg IxOp.depositInsurance amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with stackSp := buf } = .ok () s' := by
    simpa [cpi7CoreSetup, bind_assoc] using h
  obtain ⟨s1, _, hCp1, _, _, h560Out, hPk1, hMp1, hNm1, hDp1, hDl1, hOp1, hAmt1, hM1Pk, hM1W, hInfos1, h⟩ :=
    cpi7CoreSetup_ok hBufHi hAccMem7 hSetup
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, s2, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRc0B, rfl⟩
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B; subst hRc0
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
    h560Out x (fun hin => by have := hin.2; omega)
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hCommit⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 152) 7 0 0 s1 s' hInv
  let inv := decodeCpiInvocation s1.mem buf (buf + 152) 7 0 0 s1.callerProgramId s1.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr percProg := hPk1
  have hInvMp : inv.metasPtr = buf + 40 := hMp1
  have hInvMl : inv.metasLen = 7 := hNm1
  have hInvDp : inv.dataPtr = buf + 544 := hDp1
  have hInvDl : inv.dataLen = 9 := hDl1
  have hInvInfos : inv.infos =
      [mkAccInfo s (buf + 152) dex, mkAccInfo s (buf + 208) mkt, mkAccInfo s (buf + 264) owner,
       mkAccInfo s (buf + 320) srcTok, mkAccInfo s (buf + 376) mint, mkAccInfo s (buf + 432) vaultPda,
       mkAccInfo s (buf + 488) tokProg] := by
    change decodeCpiInfos s1.mem (buf + 152) (7 : UInt64).toNat = _
    rw [show (7 : UInt64).toNat = 7 from rfl]; exact hInfos1
  have hPercKeyPres : readPubkey s1 (AccountView.keyPtr percProg) = accKey s percProg := by
    have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
    exact readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hK.2)
      (fun x hx => hOutAcc x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; have := hK.1; omega)
  have hMktOwnPres : accOwner s1 mkt = accOwner s mkt := by
    have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
    exact readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hO.2)
      (fun x hx => hOutAcc x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; have := hO.1; omega)
  have hProgInv : isProgInv (accKey s percProg) s1.mem inv :=
    (isProgInv_iff_readPubkey (accKey s percProg) s1 inv).mpr (by rw [hInvProg, hPercKeyPres])
  have hMktAt1 : inv.infos[1]? = some (mkAccInfo s (buf + 208) mkt) := by rw [hInvInfos]; rfl
  have hCoreRes := hCore s1.mem proposedMem inv (mkAccInfo s (buf + 208) mkt)
    (by rw [← hCp1]; exact hCall) hProgInv hInvDl (by rw [hInvDp]; exact hOp1) hMktAt1 hMktLen
  have hAmtRead : memReadU64 s1.mem (inv.dataPtr + 1) = amount := by
    rw [hInvDp, u64_add_assoc, show (544 : UInt64) + 1 = 545 from rfl]; exact hAmt1
  have hMktDataPres : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ MktOff.size.toNat →
      ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) (UInt64.ofNat w) x → s1.mem x = s.mem x := by
    intro off w hw x hx
    have hMD : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat := inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
    have hM : inAccMem (AccountView.dataPtr mkt + off) w := inAccMem_sub hMD (off := off) (w := w) hw
    exact hOutAcc x (by unfold inSpan at hx; have := hM.1; omega)
  have hInsEq1 : s1.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insurance) (w := 8) (by decide)).2)
      (hMktDataPres MktOff.insurance 8 (by decide))
  have hFrEq1 : s1.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insFronted) (w := 8) (by decide)).2)
      (hMktDataPres MktOff.insFronted 8 (by decide))
  have hStEq1 : s1.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    have hM := inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.status) (w := 1) (by decide)
    exact hOutAcc _ hM.1
  have hBuf40Ne0 : buf + 40 ≠ 0 := fun h0 => by
    have h40 := cpiBuf_add hBufHi 40 40 rfl (by decide)
    have := congrArg UInt64.toNat h0; rw [h40] at this; simp at this
  have hMktMetaW : cpiMetaAllowsWrite s1.mem inv (mkAccInfo s (buf + 208) mkt) = true :=
    cpiMetaAllowsWrite_mkt_at_1 hInvMp hInvMl hBuf40Ne0 hM1Pk hM1W (bne_iff_ne.mpr hMktWrt) rfl
  have hMktOwned : memEq32 s1.mem (mkAccInfo s (buf + 208) mkt).ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_readPubkey s1 _ _).mpr (by rw [hInvProg, hPercKeyPres]; exact hMktOwnPres.trans hMktOwn)
  have hMktIn : mkAccInfo s (buf + 208) mkt ∈ inv.infos := by rw [hInvInfos]; simp
  have hPostIns := cpi_mkt_readU64_eq_proposed (off := MktOff.insurance) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostFr := cpi_mkt_readU64_eq_proposed (off := MktOff.insFronted) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostSt := cpi_mkt_readU8_eq_proposed (off := MktOff.status) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPresSpan : ∀ (p : UInt64), inAccMem p 8 →
      (∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg], accSlotDisjointFrom s a p 8) →
      s'.readU64 p = s.readU64 p := by
    intro p hpM hDisjAll
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hpM.2) fun x hx => ?_
    have hxRange : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s1.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s1.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hDisjAll a ha)
          (by dsimp only [mkAccInfo]; rw [cpiBuf_add hBufHi k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hpM.1
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach owner 264 264 (by simp) rfl (by decide), hEach srcTok 320 320 (by simp) rfl (by decide),
        hEach mint 376 376 (by simp) rfl (by decide), hEach vaultPda 432 432 (by simp) rfl (by decide),
        hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hpM.1; omega)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub (inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)) (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub (inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)) (off := InsRecOff.shares) (w := 8) (by decide)
  rcases hCoreRes with ⟨hNW, hPropI, hPropF, hPropS⟩
  dsimp only [mkAccInfo] at hNW hPropI hPropF hPropS
  rw [hAmtRead, memReadU64_eq_readU64, hInsEq1] at hNW hPropI
  rw [memReadU64_eq_readU64, hFrEq1] at hPropF
  have hRecDisjSh : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      accSlotDisjointFrom s a (AccountView.dataPtr receipt + InsRecOff.shares) 8 := fun a ha => by
    have ⟨h1, h2, h3, h4⟩ := hLayout.cpiDisjRec a ha
    have hRD : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
      inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
    have hShNat : (AccountView.dataPtr receipt + InsRecOff.shares).toNat = (AccountView.dataPtr receipt).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by have := hRD.2; have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; rfl
    exact ⟨h1, h2, h3, by have : InsRecOff.size.toNat = 88 := rfl; omega⟩
  refine ⟨hNW, ?_, ?_, ?_, hPresSpan _ hPoolTotMem hLayout.cpiDisjPool, hPresSpan _ hRecShMem hRecDisjSh⟩
  · change memReadU64 s'.mem _ = _; rw [hPostIns, hPropI]
  · change memReadU64 s'.mem _ = _; rw [hPostFr, hPropF]
  · change s'.mem _ = _; rw [hPostSt, hPropS]; exact hStEq1

private theorem cpiWithdrawInsurance_ok
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {accs7 : Ptr} {payout : UInt64} {bump : UInt8} {s s' : SvmState}
    (hSpLo : 640 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA0 : s.readU64 (accs7 + 0) = dex) (hA1 : s.readU64 (accs7 + 8) = mkt)
    (hA2 : s.readU64 (accs7 + 16) = pool) (hA3 : s.readU64 (accs7 + 24) = destTok)
    (hA4 : s.readU64 (accs7 + 32) = mint) (hA5 : s.readU64 (accs7 + 40) = vaultPda)
    (hA6 : s.readU64 (accs7 + 48) = tokProg)
    (hMktWrt : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hCore : CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) bump s = .ok () s') :
    payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - payout ∧
    s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
    s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
    s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
    s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ∧
    (∃ (sCpi : SvmState) (inv : CpiInvocation),
      isProgInv (accKey s percProg) sCpi.mem inv ∧
      inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
      memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
      inv.seedsLen = 1 ∧
      decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
        (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
        some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++ [bump])) := by
  unfold cpiWithdrawInsurance at h
  replace h := peel_load64 h; rw [hA0] at h
  replace h := peel_load64 h; rw [hA1] at h
  replace h := peel_load64 h; rw [hA2] at h
  replace h := peel_load64 h; rw [hA3] at h
  replace h := peel_load64 h; rw [hA4] at h
  replace h := peel_load64 h; rw [hA5] at h
  replace h := peel_load64 h; rw [hA6] at h
  rcases (do_bind_ok_iff ..).mp h with ⟨buf, s0, hAl, h⟩
  rcases (stackAlloc_ok_iff 640 buf s s0).mp hAl with ⟨hBufEq, hs0⟩
  have h640 : ((640 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 640 := by decide
  rw [h640] at hBufEq; subst hs0
  have hBufNat : buf.toNat = s.stackSp.toNat - 640 := by
    rw [hBufEq, u64_sub_toNat_noWrap (by have : (640 : UInt64).toNat = 640 := rfl; omega)]; rfl
  have hBufHi640 : buf.toNat + 640 ≤ STACK_MEM_HI.toNat := by omega
  have hBufHi560 : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by omega
  have hAccMem7 : ∀ a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg], inAccMem a 88 :=
    fun a ha => inAccMem_of_slotDisj (hLayout.cpiDisjRec a ha)
  have hSetup : (cpi7CoreSetup buf percProg dex mkt pool destTok mint vaultPda tokProg IxOp.withdrawInsurance payout >>=
      fun _ => writeInsPoolPdaSeeds (buf + 560) (AccountView.keyPtr mkt) bump >>=
      fun signersArr => sysInvokeSignedC buf (buf + 152) 7 signersArr 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with stackSp := buf } = .ok () s' := by
    simpa [cpi7CoreSetup, bind_assoc] using h
  obtain ⟨s1, _, hCp1, _, _, h560Out, hPk1, hMp1, hNm1, hDp1, hDl1, hOp1, hAmt1, hM1Pk, hM1W, hInfos1, h⟩ :=
    cpi7CoreSetup_ok hBufHi560 hAccMem7 hSetup
  rcases (do_bind_ok_iff ..).mp h with ⟨signersArr, s2, hSeeds, h⟩
  have h560Nat := cpiBuf_add hBufHi640 560 560 rfl (by decide)
  have hSbufNe0 : buf + 560 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [h560Nat] at this; simp at this
  have hMktKeyMem : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accKeyOffset) (w := 32) (by decide)
  have ⟨hRetEq, _, hCp2, _, _, h80Out, hSgPtr, hSgLen, hSeedGrp⟩ :=
    writeInsPoolPdaSeeds_ok hSbufNe0 (by rw [h560Nat]; omega) hMktKeyMem hSeeds
  subst hRetEq
  rcases (do_bind_ok_iff ..).mp h with ⟨rc, s3, hInv, hReq⟩
  rcases (do_require_ok_iff ..).mp hReq with ⟨hRc0B, rfl⟩
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B; subst hRc0
  have hS2EqS1Low : ∀ x : UInt64, x.toNat < buf.toNat + 560 → s2.mem x = s1.mem x := fun x hx =>
    h80Out x (fun hin => by have := hin.1; rw [h560Nat] at this; omega)
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx => by
    rw [h80Out x (fun hin => by have := hin.2; rw [h560Nat] at this; omega),
        h560Out x (fun hin => by have := hin.2; omega)]
  have hLowU64 : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn + 8 ≤ 560 → s2.readU64 (buf + k) = s1.readU64 (buf + k) := by
    intro k kn hk hkn
    have hK := cpiBuf_add hBufHi560 k kn hk (by omega)
    have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hS2EqS1Low x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hLowMem : ∀ (k : UInt64) (kn : Nat), k.toNat = kn → kn < 560 → s2.mem (buf + k) = s1.mem (buf + k) :=
    fun k kn hk hkn => hS2EqS1Low (buf + k) (by rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hCommit⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 152) 7 (buf + 560 + 64) 1 s2 s' hInv
  let inv := decodeCpiInvocation s2.mem buf (buf + 152) 7 (buf + 560 + 64) 1 s2.callerProgramId s2.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr percProg := by
    change s2.readU64 buf = _; rw [show buf = buf + 0 from (u64_add_0 buf).symm, hLowU64 0 0 rfl (by decide), u64_add_0]; exact hPk1
  have hInvMp : inv.metasPtr = buf + 40 := (hLowU64 8 8 rfl (by decide)).trans hMp1
  have hInvMl : inv.metasLen = 7 := (hLowU64 16 16 rfl (by decide)).trans hNm1
  have hInvDp : inv.dataPtr = buf + 544 := (hLowU64 24 24 rfl (by decide)).trans hDp1
  have hInvDl : inv.dataLen = 9 := (hLowU64 32 32 rfl (by decide)).trans hDl1
  have hInfos2 : decodeCpiInfos s2.mem (buf + 152) 7 = decodeCpiInfos s1.mem (buf + 152) 7 := by
    have hInfoStep : ∀ (p : UInt64) (pn : Nat), p.toNat = buf.toNat + pn → pn + 56 ≤ 560 →
        ({ infoPtr := p, keyPtr := memReadU64 s2.mem p, lamportsPtr := memReadU64 s2.mem (p + 8),
           dataLen := memReadU64 s2.mem (p + 16), dataPtr := memReadU64 s2.mem (p + 24),
           ownerPtr := memReadU64 s2.mem (p + 32), isSigner := s2.mem (p + 48) != 0,
           isWritable := s2.mem (p + 49) != 0 } : CpiAccountInfo) =
        { infoPtr := p, keyPtr := memReadU64 s1.mem p, lamportsPtr := memReadU64 s1.mem (p + 8),
          dataLen := memReadU64 s1.mem (p + 16), dataPtr := memReadU64 s1.mem (p + 24),
          ownerPtr := memReadU64 s1.mem (p + 32), isSigner := s1.mem (p + 48) != 0,
          isWritable := s1.mem (p + 49) != 0 } := by
      intro p pn hp hpn
      have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
      have hR : ∀ (o : UInt64) (on : Nat), o.toNat = on → on + 8 ≤ 56 → s2.readU64 (p + o) = s1.readU64 (p + o) := fun o on ho hon =>
        readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), ho]; omega)
          (fun x hx => hS2EqS1Low x (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by omega), ho] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
      have hB : ∀ (o : UInt64) (on : Nat), o.toNat = on → on < 56 → s2.mem (p + o) = s1.mem (p + o) := fun o on ho hon =>
        hS2EqS1Low (p + o) (by rw [u64_add_toNat_noWrap (by omega), ho]; omega)
      simp only [memReadU64_eq_readU64, show s2.readU64 p = s1.readU64 p from by simpa [u64_add_0] using hR 0 0 rfl (by decide),
        hR 8 8 rfl (by decide), hR 16 16 rfl (by decide), hR 24 24 rfl (by decide), hR 32 32 rfl (by decide),
        hB 48 48 rfl (by decide), hB 49 49 rfl (by decide)]
    simp only [decodeCpiInfos, u64_add_assoc,
      show (152 : UInt64) + 56 = 208 from rfl, show (208 : UInt64) + 56 = 264 from rfl,
      show (264 : UInt64) + 56 = 320 from rfl, show (320 : UInt64) + 56 = 376 from rfl,
      show (376 : UInt64) + 56 = 432 from rfl, show (432 : UInt64) + 56 = 488 from rfl]
    simp only [← u64_add_assoc]
    rw [hInfoStep (buf + 152) 152 (cpiBuf_add hBufHi560 152 152 rfl (by decide)) (by decide),
        hInfoStep (buf + 208) 208 (cpiBuf_add hBufHi560 208 208 rfl (by decide)) (by decide),
        hInfoStep (buf + 264) 264 (cpiBuf_add hBufHi560 264 264 rfl (by decide)) (by decide),
        hInfoStep (buf + 320) 320 (cpiBuf_add hBufHi560 320 320 rfl (by decide)) (by decide),
        hInfoStep (buf + 376) 376 (cpiBuf_add hBufHi560 376 376 rfl (by decide)) (by decide),
        hInfoStep (buf + 432) 432 (cpiBuf_add hBufHi560 432 432 rfl (by decide)) (by decide),
        hInfoStep (buf + 488) 488 (cpiBuf_add hBufHi560 488 488 rfl (by decide)) (by decide)]
  have hInvInfos : inv.infos =
      [mkAccInfo s (buf + 152) dex, mkAccInfo s (buf + 208) mkt, mkAccInfo s (buf + 264) pool,
       mkAccInfo s (buf + 320) destTok, mkAccInfo s (buf + 376) mint, mkAccInfo s (buf + 432) vaultPda,
       mkAccInfo s (buf + 488) tokProg] := by
    change decodeCpiInfos s2.mem (buf + 152) (7 : UInt64).toNat = _
    rw [show (7 : UInt64).toNat = 7 from rfl, hInfos2]; exact hInfos1
  have hPercKeyPres : readPubkey s2 (AccountView.keyPtr percProg) = accKey s percProg := by
    have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
    exact readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hK.2)
      (fun x hx => hOutAcc x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; have := hK.1; omega)
  have hMktOwnPres : accOwner s2 mkt = accOwner s mkt := by
    have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
    exact readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hO.2)
      (fun x hx => hOutAcc x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; have := hO.1; omega)
  have hPoolOwnPres : accOwner s2 pool = accOwner s pool := by
    have hO : inAccMem (AccountView.ownerPtr pool) 32 := inAccMem_sub hLayout.poolMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
    exact readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hO.2)
      (fun x hx => hOutAcc x (Nat.le_of_not_lt hx)) (fun x hx => by unfold inSpan at hx; have := hO.1; omega)
  have hMktKeyPres1 : readPubkey s1 (AccountView.keyPtr mkt) = accKey s mkt :=
    readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat) (Nat.le_of_lt hMktKeyMem.2)
      (fun x hx => h560Out x (fun hin => by have := hin.2; have : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx; omega))
      (fun x hx => by unfold inSpan at hx; have := hMktKeyMem.1; omega)
  have hProgInv : isProgInv (accKey s percProg) s2.mem inv :=
    (isProgInv_iff_readPubkey (accKey s percProg) s2 inv).mpr (by rw [hInvProg, hPercKeyPres])
  have hMktAt1 : inv.infos[1]? = some (mkAccInfo s (buf + 208) mkt) := by rw [hInvInfos]; rfl
  have hOp2 : s2.mem inv.dataPtr = IxOp.withdrawInsurance := by rw [hInvDp, hLowMem 544 544 rfl (by decide)]; exact hOp1
  have hAmt2 : memReadU64 s2.mem (inv.dataPtr + 1) = payout := by
    rw [hInvDp, u64_add_assoc, show (544 : UInt64) + 1 = 545 from rfl, memReadU64_eq_readU64, hLowU64 545 545 rfl (by decide)]; exact hAmt1
  have hCoreRes := hCore s2.mem proposedMem inv (mkAccInfo s (buf + 208) mkt)
    (by rw [← hCp1, ← hCp2]; exact hCall) hProgInv hInvDl hOp2 hMktAt1 hMktLen
  have hMktDataPres : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ MktOff.size.toNat →
      ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) (UInt64.ofNat w) x → s2.mem x = s.mem x := by
    intro off w hw x hx
    have hMD : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat := inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
    have hM : inAccMem (AccountView.dataPtr mkt + off) w := inAccMem_sub hMD (off := off) (w := w) hw
    exact hOutAcc x (by unfold inSpan at hx; have := hM.1; omega)
  have hInsEq2 : s2.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insurance) (w := 8) (by decide)).2)
      (hMktDataPres MktOff.insurance 8 (by decide))
  have hFrEq2 : s2.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insFronted) (w := 8) (by decide)).2)
      (hMktDataPres MktOff.insFronted 8 (by decide))
  have hStEq2 : s2.readU8 (AccountView.dataPtr mkt + MktOff.status) =
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    have hM := inAccMem_sub (inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.status) (w := 1) (by decide)
    exact hOutAcc _ hM.1
  have hBuf40Ne0 : buf + 40 ≠ 0 := fun h0 => by
    have h40 := cpiBuf_add hBufHi560 40 40 rfl (by decide)
    have := congrArg UInt64.toNat h0; rw [h40] at this; simp at this
  have hMktMetaW : cpiMetaAllowsWrite s2.mem inv (mkAccInfo s (buf + 208) mkt) = true :=
    cpiMetaAllowsWrite_mkt_at_1 hInvMp hInvMl hBuf40Ne0 ((hLowU64 56 56 rfl (by decide)).trans hM1Pk)
      ((hLowMem 64 64 rfl (by decide)).trans hM1W) (bne_iff_ne.mpr hMktWrt) rfl
  have hMktOwned : memEq32 s2.mem (mkAccInfo s (buf + 208) mkt).ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_readPubkey s2 _ _).mpr (by rw [hInvProg, hPercKeyPres]; exact hMktOwnPres.trans hMktOwn)
  have hPoolNotOwned : memEq32 s2.mem (mkAccInfo s (buf + 264) pool).ownerPtr inv.progKeyPtr = false := by
    cases hEq : memEq32 s2.mem (mkAccInfo s (buf + 264) pool).ownerPtr inv.progKeyPtr with
    | false => rfl
    | true =>
      have hPk := (memEq32_iff_readPubkey s2 _ _).mp hEq
      rw [hInvProg, hPercKeyPres] at hPk
      exact absurd (hPoolOwnPres.symm.trans hPk) hLayout.poolNotCoreOwned
  have hMktIn : mkAccInfo s (buf + 208) mkt ∈ inv.infos := by rw [hInvInfos]; simp
  have hPostIns := cpi_mkt_readU64_eq_proposed (off := MktOff.insurance) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostFr := cpi_mkt_readU64_eq_proposed (off := MktOff.insFronted) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPostSt := cpi_mkt_readU8_eq_proposed (off := MktOff.status) hMktIn hMktMetaW hMktOwned rfl
    hMktLen hLayout.mktDlNW hLayout.mktMem (by decide) hCommit
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub (inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)) (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub (inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)) (off := InsRecOff.shares) (w := 8) (by decide)
  have hPoolPres : s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hPoolTotMem.2) fun x hx => ?_
    have hxRange : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s2.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hLayout.cpiDisjPool a ha)
          (by dsimp only [mkAccInfo]; rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hPoolTotMem.1
      have hPoolF : cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + 264) pool) x = false :=
        cpiAccountWritable_false_of_not_owned_and_data hLayout.poolMem rfl hPoolNotOwned hxRange
      simp only [List.any_cons, List.any_nil, Bool.or_false, hPoolF,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach destTok 320 320 (by simp) rfl (by decide), hEach mint 376 376 (by simp) rfl (by decide),
        hEach vaultPda 432 432 (by simp) rfl (by decide), hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hPoolTotMem.1; omega)
  have hRecPres : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt hRecShMem.2) fun x hx => ?_
    have hxRange : (AccountView.dataPtr receipt + InsRecOff.shares).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr receipt + InsRecOff.shares).toNat + 8 := by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, by omega⟩
    have hCwFalse : cpiAddrWritable s2.mem proposedMem inv x = false := by
      unfold cpiAddrWritable; rw [hInvInfos]
      have hEach : ∀ (a : AccountView) (k : UInt64) (kn : Nat),
          a ∈ [dex, mkt, pool, destTok, mint, vaultPda, tokProg] → k.toNat = kn → kn + 56 ≤ 560 →
          cpiAccountWritable s2.mem proposedMem inv (mkAccInfo s (buf + k) a) x = false := fun a k kn ha hk hkn =>
        cpiAccountWritable_false_of_disj (hLayout.cpiDisjRec a ha)
          (by dsimp only [mkAccInfo]; rw [cpiBuf_add hBufHi560 k kn hk (by omega)]; omega)
          ⟨rfl, rfl, rfl, rfl⟩ hxRange hRecShMem.1
      simp only [List.any_cons, List.any_nil, Bool.or_false,
        hEach dex 152 152 (by simp) rfl (by decide), hEach mkt 208 208 (by simp) rfl (by decide),
        hEach pool 264 264 (by simp) rfl (by decide), hEach destTok 320 320 (by simp) rfl (by decide),
        hEach mint 376 376 (by simp) rfl (by decide), hEach vaultPda 432 432 (by simp) rfl (by decide),
        hEach tokProg 488 488 (by simp) rfl (by decide)]
    rw [hCommit x, hCwFalse]; exact hOutAcc x (by have := hRecShMem.1; omega)
  rcases hCoreRes with ⟨hLe, hPropI, hPropF, hPropS⟩
  dsimp only [mkAccInfo] at hLe hPropI hPropF hPropS
  rw [hAmt2, memReadU64_eq_readU64, hInsEq2] at hLe hPropI
  rw [memReadU64_eq_readU64, hFrEq2] at hPropF
  refine ⟨hLe, ?_, ?_, ?_, hPoolPres, hRecPres, s2, inv, hProgInv, hInvDl, hOp2, hAmt2, rfl, ?_⟩
  · change memReadU64 s'.mem _ = _; rw [hPostIns, hPropI]
  · change memReadU64 s'.mem _ = _; rw [hPostFr, hPropF]
  · change s'.mem _ = _; rw [hPostSt, hPropS]; exact hStEq2
  · change decodeSignerSeedGroup s2.mem (s2.readU64 (buf + 560 + 64)) (s2.readU64 (buf + 560 + 64 + 8)).toNat = _
    rw [hSgPtr, u64_add_assoc (buf + 560) 64 8, show (64 : UInt64) + 8 = 72 from rfl, hSgLen, show (3 : UInt64).toNat = 3 from rfl, hSeedGrp, hMktKeyPres1]

private theorem log64_mem_eq {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') : s'.mem = s.mem := by
  unfold log64 sysLog64 at h; injection h with _ hs; subst hs; rfl

private theorem zeroWords_11_readU64_8 {base : Ptr} {s sZ : SvmState}
    (hNW : base.toNat + 88 ≤ 2 ^ 64)
    (hZ : LeanSVM.CPI.zeroWords base 0 (InsRecOff.size >>> 3) s = .ok () sZ) :
    sZ.readU64 (base + 8) = 0 := by
  have h11 : InsRecOff.size >>> 3 = 11 := by decide
  rw [h11] at hZ
  unfold LeanSVM.CPI.zeroWords at hZ
  simp only [show ((11 : UInt64) == 0) = false from rfl] at hZ
  replace hZ := peel_store64 hZ
  unfold LeanSVM.CPI.zeroWords at hZ
  simp only [show ((11 : UInt64) - 1 == 0) = false from rfl,
    show (0 : UInt64) + 8 = 8 from rfl] at hZ
  replace hZ := peel_store64 hZ
  have hTail := WritesWithin.zeroWords base (8 + 8) ((11 : UInt64) - 1 - 1)
    (by rw [show (8 : UInt64) + 8 = 16 from rfl, show ((11 : UInt64) - 1 - 1).toNat = 9 from rfl,
            u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; have : (16 : UInt64).toNat = 16 := rfl; omega)
    (by decide) _ () sZ hZ
  have h8Nat : (base + 8).toNat = base.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
  have h16Nat : (base + 16).toNat = base.toNat + 16 := by
    rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; rfl
  rw [readU64_eq_of_memEqRange (s2 := (s.writeU64 (base + 0) 0).writeU64 (base + 8) 0) (by omega)
    (fun x hx => hTail x (fun hin => by
      unfold inSpanNat at hin; unfold inSpan at hx
      rw [show (8 : UInt64) + 8 = 16 from rfl, h16Nat] at hin
      have : (8 : UInt64).toNat = 8 := rfl; omega)),
    SvmState.readU64_writeU64_same]

/-- **T11I (`compiled_insDeposit_refines_insPoolStep` — Gap 10 Compiled Deposit Refinement)**:
    Every succeeding compiled `InsuranceModule.handleDeposit input s = .ok () s'` (under Agave's
    non-overlapping account layout and Core `Op 8 DepositInsurance` CPI contract) yields exact
    pre→post `(I, F, S, res)` state correspondence:
    1. `I' = I + amt` (exact, no wrap), `F' = F`, `res' = res`,
       `receipt'.shares = (if fresh then 0 else receipt.shares) + minted`.
    2. **First deposit (`S = 0`)**: locks `DEAD_INS_SHARES = 1_000` (`DEAD_INS_SHARES < amt`,
       `minted = amt - DEAD_INS_SHARES`, `S' = I + F + amt = I' + F'`, `DEAD_INS_SHARES + minted ≤ S'`,
       `0 < S'`).
    3. **Subsequent deposit (`0 < S`)**: `0 < I + F`, `0 < minted = (amt * S) / (I + F)`,
       `S' = S + minted`, directly refines `InsPoolStep.deposit` for EVERY `maxFrontBps`:
         `InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')`,
       and preserves BOTH combined NAV and liquid cash-per-share ratios:
         `(I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S`. -/
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 664 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (minted newTotSh : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok srcTok s ∧ AccountView.nextCursor srcTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s mkt = accKey s percProg ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
       CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler →
       let amt  := (s.readU64 (ix.ptr + 1)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
         (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
          else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat ∧
       ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
          S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
        (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧
          minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
          (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
          (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))) := by
  unfold InsuranceModule.handleDeposit at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨srcTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨_, h⟩ := peel_writable h; have ⟨hMktWrt, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ s s').mp h with ⟨⟨⟩, _, h⟩
  have ⟨hAmtPosB, h⟩ := peel_req (peel_load64 h)
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMk, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMkOwn, h⟩ := peel_keyEq h
  unfold AccountView.dataLen at h; have ⟨hMktLenB, h⟩ := peel_req (peel_raw64 h)
  have ⟨hMkMagB, h⟩ := peel_req (peel_load32 h); have ⟨_, h⟩ := peel_req (peel_load8 h)
  replace h := peel_load64 h; replace h := peel_load64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨nav, sNav, hNav, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hNav with ⟨hNavNW, rfl, hNavNat, hNavSt⟩; subst sNav
  have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_req (peel_raw64 h); replace h := peel_load32 h
  let amount := s.readU64 (ix.ptr + 1); let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
  let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
  -- Peel receipt init + share calculation + post-CPI tail together
  have hPostRec : ∃ (s1 : SvmState),
      s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 →
        memEqOutside s1.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) ∧
        s1.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
          if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
          else s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) ∧
      (do
        let totSh ← loadU64 (AccountView.dataPtr pool) InsPoolOff.totalShares
        let (minted, newTotSh) ←
          if totSh == 0 then do
            SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
            let m := amount - DEAD_INS_SHARES
            let nTot ← checkedAdd64 (ins + fronted) amount
            pure (m, nTot)
          else do
            SolanaM.require (ins + fronted > 0) IErr.poolWipedOut
            let m ← Math.mulDiv64 amount totSh (ins + fronted)
            SolanaM.require (m > 0) PErr.invalidParams
            let nTot ← checkedAdd64 totSh m
            pure (m, nTot)
        let newRecSh ← checkedAdd64 (← loadU64 (AccountView.dataPtr receipt) InsRecOff.shares) minted
        let curSlot ← InsuranceModule.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
        storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
        storeU32 (AccountView.dataPtr receipt) InsRecOff.lastDepositBucket curBucket.toUInt32
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  dex
        storeU64 accs7 8  mkt
        storeU64 accs7 16 owner
        storeU64 accs7 24 srcTok
        storeU64 accs7 32 mint
        storeU64 accs7 40 vaultPda
        storeU64 accs7 48 tokProg
        cpiDepositInsurance percProg accs7 amount
        log64 EVT_INS_DEPOSIT amount minted newTotSh (ins + fronted)) s1 = .ok () s' := by
    by_cases hR0 : (s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) == 0) = true
    · simp only [hR0, ↓reduceIte] at h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sZ, hZ, h⟩
      have hSpZ := zeroWords_stackSp (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3) s sZ hZ
      have hMetaZ := zeroWords_meta (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3) s sZ hZ
      replace h := peel_store32 h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP1, hPk1, h⟩
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sP2, hPk2, h⟩
      have hSp2 : sP2.stackSp = s.stackSp := (pubkeyCopy_stackSp _ _ sP1 sP2 hPk2).trans ((pubkeyCopy_stackSp _ _ _ sP1 hPk1).trans hSpZ)
      have hCp2 : sP2.cpiHandler = s.cpiHandler := (pubkeyCopy_meta hPk2).1.trans ((pubkeyCopy_meta hPk1).1.trans hMetaZ.1)
      refine ⟨sP2, hSp2, hCp2, fun hRNW => ?_, h⟩
      have hSzEq : (InsRecOff.size >>> 3).toNat * 8 = InsRecOff.size.toNat := by decide
      have hW0 : memEqOutside sZ.mem s.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) :=
        memEqOutside_weaken (WritesWithin.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
          (by rw [u64_add_0, hSzEq]; exact hRNW) (by decide) s () sZ hZ)
          (fun x hx => by unfold inSpanNat at hx; unfold inSpan; rw [u64_add_0, hSzEq] at hx; exact hx)
      have hW1 : memEqOutside (sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_INS_RECPT).mem sZ.mem
          (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := fun x hx =>
        mem_writeU32_outside sZ _ x _ (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega)
          (fun hin => hx (inSpan_mono (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; omega)
            (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : (4 : UInt64).toNat = 4 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) hin))
      have hW2 : memEqOutside sP1.mem _ (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
        (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) _ () sP1 hPk1)
        (fun x hin => inSpan_sub_offset (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
      have hW3 : memEqOutside sP2.mem sP1.mem (inSpan (AccountView.dataPtr receipt) InsRecOff.size) := memEqOutside_weaken
        (WritesWithin.pubkeyCopy _ _ (by rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) sP1 () sP2 hPk2)
        (fun x hin => inSpan_sub_offset (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin)
      have hShNW : (AccountView.dataPtr receipt + InsRecOff.shares).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_toNat_noWrap (by have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]
        have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega
      have hShNat : (AccountView.dataPtr receipt + InsRecOff.shares).toNat = (AccountView.dataPtr receipt).toNat + 8 := by
        rw [u64_add_toNat_noWrap (by have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; rfl
      have hSh0 : sP2.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 := by
        have hP2Out := WritesWithin.pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner)
          (by rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) sP1 () sP2 hPk2
        have hP1Out := WritesWithin.pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool)
          (by rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]; have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) _ () sP1 hPk1
        have hE3 : sP2.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = sP1.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) :=
          readU64_eq_of_memEqRange hShNW (fun x hx => hP2Out x (fun hin => by
            unfold inSpan at hx hin; rw [u64_add_toNat_noWrap (by have : InsRecOff.owner.toNat = 48 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)] at hin
            have : InsRecOff.owner.toNat = 48 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
        have hE2 : sP1.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
            (sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_INS_RECPT).readU64 (AccountView.dataPtr receipt + InsRecOff.shares) :=
          readU64_eq_of_memEqRange hShNW (fun x hx => hP1Out x (fun hin => by
            unfold inSpan at hx hin; rw [u64_add_toNat_noWrap (by have : InsRecOff.pool.toNat = 16 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)] at hin
            have : InsRecOff.pool.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
        have hE1 : (sZ.writeU32 (AccountView.dataPtr receipt + InsRecOff.magic) MAGIC_INS_RECPT).readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
            sZ.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) :=
          readU64_eq_of_memEqRange hShNW (fun x hx => mem_writeU32_outside sZ _ x _
            (by rw [show InsRecOff.magic = 0 from rfl, u64_add_0]; have : InsRecOff.size.toNat = 88 := rfl; omega)
            (fun hin => by unfold inSpan at hx hin; rw [show InsRecOff.magic = 0 from rfl, u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega))
        rw [hE3, hE2, hE1, show InsRecOff.shares = 8 from rfl]
        exact zeroWords_11_readU64_8 (by have : InsRecOff.size.toNat = 88 := rfl; omega) hZ
      exact ⟨memEqOutside_trans hW3 (memEqOutside_trans hW2 (memEqOutside_trans hW1 hW0)),
             by simp [beq_iff_eq.mp hR0, hSh0]⟩
    · simp only [hR0, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, h⟩ := peel_req h; have ⟨_, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
      have hNe : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) ≠ 0 := by
        intro h0; rw [h0] at hR0; simp at hR0
      exact ⟨s, rfl, rfl, fun _ => ⟨memEqOutside_refl s.mem _, by simp [hNe]⟩, h⟩
  obtain ⟨s1, hSp1, hCp1, hS1Mem, h⟩ := hPostRec
  replace h := peel_load64 h
  have hPostMint : ∃ (minted newTotSh : UInt64) (s2 : SvmState),
      656 < s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s2.cpiHandler = s.cpiHandler ∧
      memEqOutside s2.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      (let totSh := s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
       let navN := ins.toNat + fronted.toNat
       (totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
         newTotSh.toNat = navN + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
       (0 < totSh.toNat ∧ 0 < navN ∧ 0 < minted.toNat ∧
         minted.toNat = (amount.toNat * totSh.toNat) / navN ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
      (do
        let newRecSh ← checkedAdd64 (← loadU64 (AccountView.dataPtr receipt) InsRecOff.shares) minted
        let curSlot ← InsuranceModule.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
        storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
        storeU32 (AccountView.dataPtr receipt) InsRecOff.lastDepositBucket curBucket.toUInt32
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  dex
        storeU64 accs7 8  mkt
        storeU64 accs7 16 owner
        storeU64 accs7 24 srcTok
        storeU64 accs7 32 mint
        storeU64 accs7 40 vaultPda
        storeU64 accs7 48 tokProg
        cpiDepositInsurance percProg accs7 amount
        log64 EVT_INS_DEPOSIT amount minted newTotSh (ins + fronted)) s2 = .ok () s' := by
    by_cases hT0 : (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) == 0) = true
    · simp only [hT0, ↓reduceIte] at h
      have ⟨hGtDeadB, h⟩ := peel_req h
      rcases (do_bind_ok_iff (checkedAdd64 (ins + fronted) amount) _ () s1 s').mp h with ⟨nT, sT, hAdd, h⟩
      rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, hST⟩; subst sT
      rcases (do_bind_ok_iff (pure (amount - DEAD_INS_SHARES, nT)) _ () s1 s').mp h with ⟨⟨m', nT'⟩, sP, hPu, h⟩
      rcases (do_pure_ok_iff ..).mp hPu with ⟨hEqP, hSP⟩; cases hEqP; subst sP
      have hGtDead : DEAD_INS_SHARES.toNat < amount.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtDeadB)
      have hSub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - DEAD_INS_SHARES.toNat := u64_sub_toNat_noWrap (by omega)
      have hNTEq : nT.toNat = ins.toNat + fronted.toNat + amount.toNat := by
        rw [hNTNat, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat]
      exact ⟨amount - DEAD_INS_SHARES, nT, s1, by rw [hSp1]; omega, by rw [hSp1]; exact hSpHi, hCp1, memEqOutside_refl s1.mem _,
        Or.inl ⟨beq_iff_eq.mp hT0, hGtDead, hSub, hNTEq, by omega⟩, h⟩
    · simp only [hT0, Bool.false_eq_true, ↓reduceIte] at h
      have hTPos : 0 < (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
        cases hN : (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat with
        | zero => have h0' : s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = 0 := UInt64.toNat_inj.mp (hN.trans (rfl : (0 : UInt64).toNat = 0).symm); rw [h0'] at hT0; simp at hT0
        | succ _ => exact Nat.succ_pos _
      have ⟨hNavPosB, h⟩ := peel_req h
      rcases (do_bind_ok_iff (Math.mulDiv64 amount (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) (ins + fronted)) _ () s1 s').mp h with ⟨m, sM, hMD, h⟩
      have hSpRoom1 : MathSpecs.StackRoom s1 8 := ⟨by rw [hSp1]; omega, by rw [hSp1]; exact hSpHi⟩
      have ⟨_, hMEq, _, _, hStepM, hMFrame, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ m s1 sM hSpRoom1 hMD
      have hMetaM := MathSpecs.mulDiv64_preservesMeta amount (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) (ins + fronted) s1 m sM hMD
      have ⟨hMPosB, h⟩ := peel_req h
      rcases (do_bind_ok_iff (checkedAdd64 (s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)) m) _ () sM s').mp h with ⟨nT, sT, hAdd, h⟩
      rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hNTNat, hST⟩; subst sT
      rcases (do_bind_ok_iff (pure (m, nT)) _ () sM s').mp h with ⟨⟨m', nT'⟩, sP, hPu, h⟩
      rcases (do_pure_ok_iff ..).mp hPu with ⟨hEqP, hSP⟩; cases hEqP; subst sP
      have hNavPos : 0 < ins.toNat + fronted.toNat := by
        have hLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavPosB)
        rw [show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat] at hLt; exact hLt
      exact ⟨m, nT, sM, by have := hStepM.1; rw [hSp1] at this; omega, by have := hStepM.2; rw [hSp1] at this; omega,
        hMetaM.2.2.2.2.2.2.2.trans hCp1, hMFrame,
        Or.inr ⟨hTPos, hNavPos, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPosB),
          by rw [hMEq, MathSpecs.floorMulDiv, show (ins + fronted).toNat = ins.toNat + fronted.toNat from hNavNat], hNTNat⟩, h⟩
  obtain ⟨minted, newTotSh, s2, hSp2Lo, hSp2Hi, hCp2, hS2Frame, hMintInfo, h⟩ := hPostMint
  replace h := peel_load64 h
  rcases (do_bind_ok_iff ..).mp h with ⟨newRecSh, sR, hAddRec, h⟩
  rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAddRec with ⟨_, _, hNewRecNat, hSR⟩; subst sR
  rcases (do_bind_ok_iff ..).mp h with ⟨curSlot, sClk, hClk, h⟩
  have ⟨_, _, hSpClk, hClkFrame, _⟩ := do_getSlot_ok (by omega) hSp2Hi (ins_getClockSlot_eq curSlot s2 sClk hClk)
  have hClkMeta := getClockSlot_meta hClk
  replace h := peel_store64 h; replace h := peel_store64 h; replace h := peel_store32 h
  have hSpClkNat : sClk.stackSp.toNat = s2.stackSp.toNat - 40 := by
    rw [hSpClk, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  obtain ⟨accs7, sAccs, _, _, hSpAccsNat, hCpAccs, _, hAccsOut, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
    peel_accs7_alloc (by show 56 < sClk.stackSp.toNat; omega) (by show sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat; omega) h
  rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sPostCpi, hCpi, hLog⟩
  have hLogMem := log64_mem_eq hLog
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, minted, newTotSh, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hMkOwn, beq_iff_eq.mp hMkMagB,
    fun hLayout hCore => ?_⟩
  -- Account memory preservation from s to sAccs outside receipt.data and pool.totalShares
  have hRecDatMem : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
    inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
  have hPoolDatMem : inAccMem (AccountView.dataPtr pool) InsPoolOff.size.toNat :=
    inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub hPoolDatMem (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.shares) (w := 8) (by decide)
  have hRecBktMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)
  have hMktDatMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat :=
    inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
  have hInRecBkt : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin
  have hInRecSh : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin
  have hInPoolTot : ∀ x, inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x →
      inSpan (AccountView.dataPtr pool) InsPoolOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; have : InsPoolOff.size.toNat = 152 := rfl; omega) (by decide) hin
  have ⟨hS1Out, hS1RecSh⟩ := hS1Mem (Nat.le_of_lt hRecDatMem.2)
  have hSClkAccOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x → sClk.mem x = s.mem x := fun x hx hNotR => by
    rw [hClkFrame x (by omega), hS2Frame x (by omega), hS1Out x hNotR]
  have hSAccsOutAll : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x →
      ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sAccs.mem x = s.mem x := fun x hx hNotR hNotP => by
    rw [hAccsOut x hx,
        mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (fun hin => hNotR (hInRecBkt x hin)),
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) (fun hin => hNotR (hInRecSh x hin)),
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2) hNotP,
        hSClkAccOut x hx hNotR]
  -- Exact reads at sAccs
  have hSAccsPoolTot : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by
    rw [readU64_eq_of_memEqRange (s2 := sClk.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) newTotSh)
        (Nat.le_of_lt hPoolTotMem.2) (fun x hx => by
      rw [hAccsOut x (by unfold inSpan at hx; have := hPoolTotMem.1; omega)]
      have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x :=
        not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hx)
      rw [mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (fun hin => hNotR (hInRecBkt x hin)),
          mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) (fun hin => hNotR (hInRecSh x hin))]),
      SvmState.readU64_writeU64_same]
  have hSAccsRecSh : sAccs.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = newRecSh := by
    have hBktDisjSh : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 (AccountView.dataPtr receipt + InsRecOff.shares) 8 := by
      unfold spansDisjoint
      rw [u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega),
          u64_add_toNat_noWrap (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega)]
      left; have : InsRecOff.lastDepositBucket.toNat = 4 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : InsRecOff.shares.toNat = 8 := rfl; omega
    rw [readU64_eq_of_memEqRange (s2 := (sClk.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) newTotSh).writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) newRecSh)
        (Nat.le_of_lt hRecShMem.2) (fun x hx => by
      rw [hAccsOut x (by unfold inSpan at hx; have := hRecShMem.1; omega),
          mem_writeU32_outside _ _ x _ (Nat.le_of_lt hRecBktMem.2) (not_inSpan_of_spansDisjoint hBktDisjSh hx)]),
      SvmState.readU64_writeU64_same]
  -- Lift account reads & layout to sAccs
  have hSlotMemEq : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat →
      sAccs.mem x = s.mem x := fun a ha x hxLo hxHi => by
    have ⟨hA1, _, _, hDisjP⟩ := hLayout.cpiDisjPool a ha
    have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec a ha
    exact hSAccsOutAll x (by omega)
      (fun hin => by unfold inSpan at hin; omega)
      (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hDlPres : ∀ a ∈ [dex, mkt, owner, srcTok, mint, vaultPda, tokProg],
      sAccs.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
    have hAM := inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
    have hDlM := inAccMem_sub hAM (off := ABI.accDataLenOffset) (w := 8) (by decide)
    have hDlNat : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have := hAM.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact hSlotMemEq a ha x (by omega) (by omega))
  have hLayoutAccs : InsDepositLayoutOk sAccs pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :=
    { poolMem := hLayout.poolMem, recMem := hLayout.recMem, mktMem := hLayout.mktMem, percMem := hLayout.percMem
      mktDlNW := by rw [hDlPres mkt (by simp)]; exact hLayout.mktDlNW
      poolRecDisj := hLayout.poolRecDisj, recMktDisj := hLayout.recMktDisj, poolMktDisj := hLayout.poolMktDisj
      percPoolDisj := hLayout.percPoolDisj, percRecDisj := hLayout.percRecDisj
      cpiDisjPool := fun a ha => by
        have hD := hLayout.cpiDisjPool a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres a ha]; exact hD
      cpiDisjRec := fun a ha => by
        have hD := hLayout.cpiDisjRec a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres a ha]; exact hD }
  have hMktWrtAccs : sAccs.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 := by
    have hW := hSlotMemEq mkt (by simp) (mkt + ABI.accIsWritableOffset)
      (by rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
    change sAccs.mem _ ≠ 0; rw [hW]; exact hMktWrt
  have hPercKeyAccs : accKey sAccs percProg = accKey s percProg := by
    have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
    have hKP : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
      change (percProg + 8).toNat = percProg.toNat + 8
      rw [u64_add_toNat_noWrap (by have := hLayout.percMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
    refine readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat ∨
        inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)
      (Nat.le_of_lt hK.2) (fun x hx => by
        simp only [not_or] at hx; exact hSAccsOutAll x (Nat.le_of_not_lt hx.1) hx.2.1 hx.2.2) (fun x hx => ?_)
    have hIn88 : inSpan percProg 88 x := inSpan_mono (by omega) (by have : (32 : UInt64).toNat = 32 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega) hx
    have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.percRecDisj hin hIn88
    have hNotP : ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.percPoolDisj (hInPoolTot x hin) hIn88
    simp only [not_or]; exact ⟨by unfold inSpan at hx; have := hK.1; omega, hNotR, hNotP⟩
  have hMktOwnAccs : accOwner sAccs mkt = accOwner s mkt := by
    have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
    have hOP : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by
      change (mkt + 40).toNat = mkt.toNat + 40
      rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
    exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
      (Nat.le_of_lt hO.2) (fun x hx => hSlotMemEq mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
      (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
  have hMktFieldAccs : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
      ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sAccs.mem x = s.mem x := by
    intro off w hw x hx
    have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
    have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x :=
      inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
    have hNotR : ¬ inSpan (AccountView.dataPtr receipt) InsRecOff.size x :=
      not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt
    have hNotP : ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x := fun hin =>
      not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin)
    exact hSAccsOutAll x (by unfold inSpan at hx; have := hM.1; omega) hNotR hNotP
  have hInsAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = ins :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
      (hMktFieldAccs MktOff.insurance 8 (by decide))
  have hFrAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = fronted :=
    readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
      (hMktFieldAccs MktOff.insFronted 8 (by decide))
  have hStAccs : sAccs.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
    hMktFieldAccs MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
      (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hMktLenS : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMktLenB)
  have hSpAccs' : sAccs.stackSp.toNat = sClk.stackSp.toNat - 56 := hSpAccsNat
  have ⟨hInsNW, hPostIns, hPostFr, hPostSt, hPostPool, hPostRec⟩ :=
    cpiDepositInsurance_ok (by omega) (by omega) hA0 hA1 hA2 hA3 hA4 hA5 hA6 hMktWrtAccs
      (by rw [hMktOwnAccs, hPercKeyAccs]; exact hMkOwn) (by rw [hDlPres mkt (by simp)]; exact hMktLenS)
      hLayoutAccs (by rw [hPercKeyAccs, hCpAccs]; exact (hClkMeta.1.trans hCp2) ▸ hCore) hCpi
  rw [hInsAccs] at hInsNW hPostIns; rw [hFrAccs] at hPostFr; rw [hStAccs] at hPostSt
  rw [hSAccsPoolTot] at hPostPool; rw [hSAccsRecSh] at hPostRec
  have hReadEqLog : ∀ p, s'.readU64 p = sPostCpi.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
  have hRead8Log : ∀ p, s'.readU8 p = sPostCpi.readU8 p := fun p => congrFun hLogMem p
  have hTotS1 : s1.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) :=
    readU64_eq_of_mem_eq_outside (Nat.le_of_lt hPoolTotMem.2) hS1Out
      (fun x hx => not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hx))
  have hRecS2 : s2.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = s1.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) :=
    readU64_eq_of_mem_eq_outside (Nat.le_of_lt hRecShMem.2) hS2Frame
      (fun x hx => by unfold inSpan at hx; have := hRecShMem.1; omega)
  have hI'Eq : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat = ins.toNat + amount.toNat := by
    rw [hReadEqLog, hPostIns, u64_add_toNat_noWrap hInsNW]
  have hF'Eq : (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat = fronted.toNat := by
    rw [hReadEqLog, hPostFr]
  have hSt'Eq : s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
    rw [hRead8Log, hPostSt]
  have hS'Eq : (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat = newTotSh.toNat := by
    rw [hReadEqLog, hPostPool]
  have hRec'Eq : (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat =
      (if s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 then 0
       else (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat) + minted.toNat := by
    rw [hReadEqLog, hPostRec, hNewRecNat, hRecS2, hS1RecSh]
    split <;> rfl
  refine ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB), hI'Eq, hF'Eq, by rw [hSt'Eq], hS'Eq, hRec'Eq, ?_⟩
  rw [hTotS1] at hMintInfo
  rcases hMintInfo with ⟨hS0, hGtD, hMEq, hNTEq, hDead⟩ | ⟨hSPos, hNavPos, hMPos, hMEq, hNTEq⟩
  · left
    refine ⟨by rw [hS0]; rfl, hGtD, hMEq, hS'Eq.trans hNTEq, by omega, by have : DEAD_INS_SHARES.toNat = 1_000 := rfl; omega⟩
  · right
    have hS'Val : (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat =
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat + minted.toNat := hS'Eq.trans hNTEq
    have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both ins.toNat fronted.toNat
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat amount.toNat hNavPos hSPos
    refine ⟨hSPos, hNavPos, hMPos, hMEq, hS'Val, fun maxFrontBps => ?_, ?_, ?_⟩
    · rw [hI'Eq, hF'Eq, hS'Val, hMEq, hSt'Eq]
      exact InsPoolStep.deposit ins.toNat fronted.toNat _ amount.toNat _ hNavPos
    · rw [hI'Eq, hF'Eq, hS'Val, hMEq]; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hComb
    · rw [hI'Eq, hS'Val, hMEq]; exact hCash

/-- **T11J (`compiled_insWithdraw_refines_insPoolStep` — Gap 10 Compiled Withdraw Refinement)**:
    Every succeeding compiled `InsuranceModule.handleWithdraw input s = .ok () s'` on a live Core
    market (under Agave's non-overlapping account layout and Core `Op 9 WithdrawInsurance` CPI
    contract) yields exact pre→post `(I, F, S, res)` state correspondence:
    1. Authorization & bounds: `owner` signed, `receipt.owner = owner.key`, `receipt.pool = pool.key`,
       `0 < burn ≤ curSh ≤ S`, `0 < S`.
    2. Cooldown enforced whenever `cooldownSlots > 0` (including whenever `status ≠ STATUS_RESOLVED`):
       `((receipt.lastDepositBucket <<< 4) + cooldownSlots) ≤ s.slot`.
    3. Exact post-state correspondence: `payout = mulDivNat burn I S ≤ I`,
       `I' = I - payout`, `F' = F`, `S' = S - burn`, `res' = res`, `receipt'.shares = curSh - burn`.
    4. Exact PDA-signed `Op 9` CPI restriction: whenever `payout > 0`, the CPI into `percProg`
       carries `[IxOp.withdrawInsurance, payout]` (NEVER withdraws more than `payout`!) signed by
       pool PDA seeds `["ins_pool", mkt.key, pool.bump]`.
    5. Exact `InsPoolStep.withdraw` refinement & zero dilution for staying LPs (whenever `burn < S`,
       automatically satisfied for 100% receipt burns since `curSh + DEAD_INS_SHARES ≤ S`):
       `∀ maxFrontBps, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')`
       and `I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S`. -/
theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 744 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (payout : UInt64),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s pool = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler →
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh  := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd   := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res  := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat + cd ≤ s.slot.toNat) ∧
       payout.toNat = mulDivNat burn I S ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat →
         ∃ (sCpi : SvmState) (inv : CpiInvocation),
           isProgInv (accKey s percProg) sCpi.mem inv ∧
           inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
           memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
           inv.seedsLen = 1 ∧
           decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
             (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
             some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
               [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) ∧
       (burn < S →
         (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  unfold InsuranceModule.handleWithdraw at h
  obtain ⟨n, pool, ix, progId, h0, h⟩ := peel_parseIx h
  have ⟨hNIxB, h⟩ := peel_req h; have ⟨hNB, hIxB⟩ := (Bool.and_eq_true _ _).mp hNIxB
  obtain ⟨receipt, h1, h⟩ := peel_cursor h; obtain ⟨owner, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨destTok, h5, h⟩ := peel_cursor h; obtain ⟨mint, h6, h⟩ := peel_cursor h
  obtain ⟨vaultPda, h7, h⟩ := peel_cursor h; obtain ⟨tokProg, h8, h⟩ := peel_cursor h; obtain ⟨percProg, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h; have ⟨hOwnSig, h⟩ := peel_signer h
  have ⟨hPoolOwn, _, hPoolMag, h⟩ := peel_checkInsPool h
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h; have ⟨hMk, h⟩ := peel_keyEq h; have ⟨_, h⟩ := peel_keyEq h
  have ⟨hRecOwn, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hRecMagB, h⟩ := peel_req (peel_load32 h); have ⟨hRecPool, h⟩ := peel_keyEq h; have ⟨hRecUser, h⟩ := peel_keyEq h
  have ⟨hBurnPosB, h⟩ := peel_req (peel_load64 h); replace h := peel_load64 h; replace h := peel_load64 h
  have ⟨hCurLeTotB, h⟩ := peel_req h; have ⟨hBurnLeCurB, h⟩ := peel_req h; have ⟨_, h⟩ := peel_req h; replace h := peel_load64 h
  let burnShares := s.readU64 (ix.ptr + 1)
  let curSh := s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  let cd := s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
  -- Peel optional cooldown block
  have hPostCd : ∃ (s1 : SvmState),
      704 < s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s1.cpiHandler = s.cpiHandler ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      (inAccMem receipt (88 + InsRecOff.size.toNat) → 0 < cd.toNat →
        ((s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket)).toUInt64 <<< 4).toNat + cd.toNat ≤ s.slot.toNat) ∧
      (do
        let ins ←
          if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
             (← rawLoadU64 (mkt + ABI.accDataLenOffset)) >= MktOff.size &&
             (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET then
            loadU64 (AccountView.dataPtr mkt) MktOff.insurance
          else pure 0
        let payout ← Math.mulDiv64 burnShares ins totSh
        let newRecSh := curSh - burnShares
        let newTotSh := totSh - burnShares
        storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
        storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
        if payout > 0 then
          SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
          CPI.checkTokenProg tokProg
          let accs7 ← stackAlloc 56
          storeU64 accs7 0  dex
          storeU64 accs7 8  mkt
          storeU64 accs7 16 pool
          storeU64 accs7 24 destTok
          storeU64 accs7 32 mint
          storeU64 accs7 40 vaultPda
          storeU64 accs7 48 tokProg
          let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
          cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) bump
        log64 EVT_INS_WITHDRAW burnShares payout newTotSh ins) s1 = .ok () s' := by
    by_cases hCdPos : cd > 0
    · simp only [cd, hCdPos, ↓reduceIte] at h
      rcases (do_bind_ok_iff ..).mp h with ⟨curSlot, sC, hClk, h⟩
      have ⟨hSlotEq, _, hSpC, hClkOut, _⟩ := do_getSlot_ok (by omega) hSpHi (ins_getClockSlot_eq curSlot s sC hClk)
      have hClkMeta := getClockSlot_meta hClk
      subst hSlotEq; replace h := peel_load32 h
      rcases (do_bind_ok_iff ..).mp h with ⟨unlockSlot, sU, hAdd, h⟩
      rcases MathSpecs.checkedAdd64_exact_spec _ _ _ _ _ hAdd with ⟨_, _, hUnlNat, hEqU⟩; subst sU
      have ⟨hGeB, h⟩ := peel_req h
      have hSpCNat : sC.stackSp.toNat = s.stackSp.toNat - 40 := by
        rw [hSpC, u64_sub_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
      refine ⟨sC, by omega, by omega, hClkMeta.1, hClkOut, fun hRecM _ => ?_, h⟩
      have hBktMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) 4 :=
        inAccMem_sub (inAccMem_sub hRecM (off := 88) (w := InsRecOff.size.toNat) (by decide)) (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)
      have hBktEq : sC.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) = s.readU32 (AccountView.dataPtr receipt + InsRecOff.lastDepositBucket) :=
        readU32_eq_of_mem_eq_outside (Nat.le_of_lt hBktMem.2) hClkOut (fun x hx => by unfold inSpan at hx; have := hBktMem.1; omega)
      have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); rw [hUnlNat, hBktEq] at hGe; exact hGe
    · simp only [cd, hCdPos, ↓reduceIte] at h
      exact ⟨s, by omega, hSpHi, rfl, memEqOutside_refl s.mem _,
        fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hCdPos, h⟩
  obtain ⟨s1, hSp1Lo, hSp1Hi, hCp1, hS1Out, hCdOk, h⟩ := hPostCd
  -- Peel live-market `ins` read
  rcases (do_bind_ok_iff ..).mp h with ⟨_, sA, hB1, h⟩; rcases (pubkeyEq_ok_iff ..).mp hB1 with ⟨rfl, hEqA⟩; subst sA
  replace h := peel_raw64 h; replace h := peel_load32 h
  have hPostIns : ∃ (ins : UInt64),
      (inAccMem mkt (88 + MktOff.size.toNat) → inAccMem percProg 88 →
       accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       ins = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)) ∧
      (do
        let payout ← Math.mulDiv64 burnShares ins totSh
        let newRecSh := curSh - burnShares
        let newTotSh := totSh - burnShares
        storeU64 (AccountView.dataPtr receipt) InsRecOff.shares newRecSh
        storeU64 (AccountView.dataPtr pool) InsPoolOff.totalShares newTotSh
        if payout > 0 then
          SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
          SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
          CPI.checkTokenProg tokProg
          let accs7 ← stackAlloc 56
          storeU64 accs7 0  dex
          storeU64 accs7 8  mkt
          storeU64 accs7 16 pool
          storeU64 accs7 24 destTok
          storeU64 accs7 32 mint
          storeU64 accs7 40 vaultPda
          storeU64 accs7 48 tokProg
          let bump ← loadU8 (AccountView.dataPtr pool) InsPoolOff.bump
          cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) bump
        log64 EVT_INS_WITHDRAW burnShares payout newTotSh ins) s1 = .ok () s' := by
    by_cases hLive : (decide (readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg)) &&
        decide (s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        (s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET)) = true
    · simp only [hLive, ↓reduceIte] at h
      refine ⟨s1.readU64 (AccountView.dataPtr mkt + MktOff.insurance), fun hMktM _ _ _ _ => ?_, peel_load64 h⟩
      have hIM : inAccMem (AccountView.dataPtr mkt + MktOff.insurance) 8 :=
        inAccMem_sub (inAccMem_sub hMktM (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.insurance) (w := 8) (by decide)
      exact readU64_eq_of_mem_eq_outside (Nat.le_of_lt hIM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hIM.1; omega)
    · simp only [hLive, Bool.false_eq_true, ↓reduceIte] at h
      rcases (do_bind_ok_iff ..).mp h with ⟨ins0, sB, hP0, h⟩
      rcases (do_pure_ok_iff ..).mp hP0 with ⟨rfl, hEqB⟩; subst sB
      refine ⟨0, fun hMktM hPercM hOwn hLen hMag => ?_, h⟩
      exfalso; apply hLive
      have hOM : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hMktM (off := ABI.accOwnerOffset) (w := 32) (by decide)
      have hKM : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hPercM (off := ABI.accKeyOffset) (w := 32) (by decide)
      have hDM : inAccMem (mkt + ABI.accDataLenOffset) 8 := inAccMem_sub hMktM (off := ABI.accDataLenOffset) (w := 8) (by decide)
      have hMM : inAccMem (AccountView.dataPtr mkt + MktOff.magic) 4 :=
        inAccMem_sub (inAccMem_sub hMktM (off := 88) (w := MktOff.size.toNat) (by decide)) (off := MktOff.magic) (w := 4) (by decide)
      have h1' : readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr percProg) := by
        rw [readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hOM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hOM.1; omega),
            readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt hKM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hKM.1; omega)]
        exact hOwn
      have h2' : s1.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size := by
        rw [readU64_eq_of_mem_eq_outside (Nat.le_of_lt hDM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hDM.1; omega)]
        exact UInt64.le_iff_toNat_le.mpr hLen
      have h3' : s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET := by
        rw [readU32_eq_of_mem_eq_outside (Nat.le_of_lt hMM.2) hS1Out (fun x hx => by unfold inSpan at hx; have := hMM.1; omega)]
        exact hMag
      simp [h1', h2', h3']
  obtain ⟨ins, hInsLive, h⟩ := hPostIns
  rcases (do_bind_ok_iff ..).mp h with ⟨payout, s2, hMD, h⟩
  have hSpRoom1 : MathSpecs.StackRoom s1 8 := ⟨by omega, hSp1Hi⟩
  have ⟨hTotPos, hPayEq, _, _, hStep2, hS2Out, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ payout s1 s2 hSpRoom1 hMD
  have hMeta2 := MathSpecs.mulDiv64_preservesMeta burnShares ins totSh s1 payout s2 hMD
  replace h := peel_store64 h; replace h := peel_store64 h
  have hBurnPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hBurnPosB)
  have hCurLeTot := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
  have hBurnLeCur := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, payout, h0,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNB), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hOwnSig, hPoolOwn, hPoolMag, hPP, hMk, hRecOwn, beq_iff_eq.mp hRecMagB,
    hRecPool, hRecUser, fun hMktOwn hMktLen hMktMag hLayout hCore => ?_⟩
  have hInsEq : ins = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
    hInsLive hLayout.mktMem hLayout.percMem hMktOwn hMktLen hMktMag
  subst hInsEq
  have hPayNat : payout.toNat = mulDivNat burnShares.toNat (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat totSh.toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; rfl
  have hPayLe : payout.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat := by
    rw [hPayEq, MathSpecs.floorMulDiv]; exact SharePool.redemptionOf_le_nav _ _ _ hTotPos (Nat.le_trans hBurnLeCur hCurLeTot)
  have hRecDatMem : inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat :=
    inAccMem_sub hLayout.recMem (off := 88) (w := InsRecOff.size.toNat) (by decide)
  have hPoolDatMem : inAccMem (AccountView.dataPtr pool) InsPoolOff.size.toNat :=
    inAccMem_sub hLayout.poolMem (off := 88) (w := InsPoolOff.size.toNat) (by decide)
  have hPoolTotMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 :=
    inAccMem_sub hPoolDatMem (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hRecShMem : inAccMem (AccountView.dataPtr receipt + InsRecOff.shares) 8 :=
    inAccMem_sub hRecDatMem (off := InsRecOff.shares) (w := 8) (by decide)
  have hMktDatMem : inAccMem (AccountView.dataPtr mkt) MktOff.size.toNat :=
    inAccMem_sub hLayout.mktMem (off := 88) (w := MktOff.size.toNat) (by decide)
  have hInRecSh : ∀ x, inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
      inSpan (AccountView.dataPtr receipt) InsRecOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hRecDatMem.2; have : InsRecOff.shares.toNat = 8 := rfl; have : InsRecOff.size.toNat = 88 := rfl; omega) (by decide) hin
  have hInPoolTot : ∀ x, inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x →
      inSpan (AccountView.dataPtr pool) InsPoolOff.size x := fun x hin =>
    inSpan_sub_offset (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; have : InsPoolOff.size.toNat = 152 := rfl; omega) (by decide) hin
  let sPre := (s2.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) (curSh - burnShares)).writeU64
    (AccountView.dataPtr pool + InsPoolOff.totalShares) (totSh - burnShares)
  have hSPreOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
      ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sPre.mem x = s.mem x := fun x hx hNotR hNotP => by
    dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2) hNotP,
        mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hRecShMem.2) hNotR,
        hS2Out x (by omega), hS1Out x (by omega)]
  have hSPrePool : sPre.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = totSh - burnShares :=
    SvmState.readU64_writeU64_same _ _ _
  have hSPreRec : sPre.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares := by
    dsimp only [sPre]
    rw [readU64_eq_of_memEqRange (s2 := s2.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) (curSh - burnShares))
        (Nat.le_of_lt hRecShMem.2) (fun x hx => mem_writeU64_outside_span _ _ x _ (Nat.le_of_lt hPoolTotMem.2)
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj (hInPoolTot x hin) (hInRecSh x hx))),
        SvmState.readU64_writeU64_same]
  have hPostBranch :
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat - payout.toNat ∧
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
      (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat = totSh.toNat - burnShares.toNat ∧
      s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
      (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = curSh.toNat - burnShares.toNat ∧
      (0 < payout.toNat →
        ∃ (sCpi : SvmState) (inv : CpiInvocation),
          isProgInv (accKey s percProg) sCpi.mem inv ∧
          inv.dataLen = 9 ∧ sCpi.mem inv.dataPtr = IxOp.withdrawInsurance ∧
          memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧
          inv.seedsLen = 1 ∧
          decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr)
            (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
            some (u64ToLeBytes TAG_INS_POOL ++ pubkeyToBytes (accKey s mkt) ++
              [s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)])) := by
    by_cases hPayPos : payout > 0
    · simp only [hPayPos, ↓reduceIte] at h
      have ⟨_, h⟩ := peel_writable h; have ⟨hMktWrtPre, h⟩ := peel_writable h
      have ⟨_, h⟩ := peel_writable h; have ⟨_, h⟩ := peel_writable h
      rcases (do_bind_pure_ok_iff (PureM.checkTokenProg tokProg) _ _ sPre s').mp h with ⟨⟨⟩, _, h⟩
      have hSpPreLo : 56 < sPre.stackSp.toNat := by show 56 < s2.stackSp.toNat; have := hStep2.1; omega
      have hSpPreHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by show s2.stackSp.toNat ≤ STACK_MEM_HI.toNat; have := hStep2.2; omega
      obtain ⟨accs7, sAccs, _, _, hSpAccsNat, hCpAccs, _, hAccsOut, hA0, hA1, hA2, hA3, hA4, hA5, hA6, h⟩ :=
        peel_accs7_alloc hSpPreLo hSpPreHi h
      replace h := peel_load8 h
      rcases (do_bind_ok_iff ..).mp h with ⟨⟨⟩, sPostCpi, hCpi, hLog⟩
      have hLogMem := log64_mem_eq hLog
      have hSAccsOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
          ¬ inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x →
          ¬ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x → sAccs.mem x = s.mem x :=
        fun x hx hNR hNP => (hAccsOut x hx).trans (hSPreOut x hx hNR hNP)
      have hBumpMem : inAccMem (AccountView.dataPtr pool + InsPoolOff.bump) 1 :=
        inAccMem_sub hPoolDatMem (off := InsPoolOff.bump) (w := 1) (by decide)
      have hBumpEq : sAccs.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) = s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
        have hBP : (AccountView.dataPtr pool + InsPoolOff.bump).toNat = (AccountView.dataPtr pool).toNat + 4 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.bump.toNat = 4 := rfl; have : InsPoolOff.size.toNat = 152 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = (AccountView.dataPtr pool).toNat + 16 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; have : InsPoolOff.size.toNat = 152 := rfl; omega)]; rfl
        have hInP : inSpan (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr pool + InsPoolOff.bump) := by
          unfold inSpan; have : InsPoolOff.size.toNat = 152 := rfl; omega
        exact hSAccsOut _ hBumpMem.1
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolRecDisj hInP (hInRecSh _ hin))
          (fun hin => by unfold inSpan at hin; omega)
      have hSlotMem6 : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
          ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat →
          sAccs.mem x = s.mem x := fun a ha x hxLo hxHi => by
        have ⟨hA1, _, _, hDisjP⟩ := hLayout.cpiDisjPool a ha
        have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec a (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        exact hSAccsOut x (by omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hDlPres6 : ∀ a ∈ [dex, mkt, destTok, mint, vaultPda, tokProg],
          sAccs.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha => by
        have hAM := inAccMem_of_slotDisj (hLayout.cpiDisjPool a ha)
        have hDlM := inAccMem_sub hAM (off := ABI.accDataLenOffset) (w := 8) (by decide)
        have hDlNat : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by have := hAM.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hSlotMem6 a ha x (by omega) (by omega))
      have hPoolHdrOut : ∀ x : UInt64, pool.toNat ≤ x.toNat → x.toNat < pool.toNat + 88 → sAccs.mem x = s.mem x := fun x hxLo hxHi => by
        have hDP : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
          change (pool + 88).toNat = pool.toNat + 88
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
        have hTP : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
          rw [u64_add_toNat_noWrap (by have := hPoolDatMem.2; have : InsPoolOff.totalShares.toNat = 16 := rfl; have : InsPoolOff.size.toNat = 152 := rfl; omega), hDP]; rfl
        have ⟨_, _, _, hDisjR⟩ := hLayout.cpiDisjRec pool (by simp)
        exact hSAccsOut x (by have := hLayout.poolMem.1; omega)
          (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; omega)
      have hPoolDlPres : sAccs.readU64 (pool + ABI.accDataLenOffset) = s.readU64 (pool + ABI.accDataLenOffset) := by
        have hDlM := inAccMem_sub hLayout.poolMem (off := ABI.accDataLenOffset) (w := 8) (by decide)
        have hDlNat : (pool + ABI.accDataLenOffset).toNat = pool.toNat + 80 := by
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
        exact readU64_eq_of_memEqRange (Nat.le_of_lt hDlM.2) (fun x hx => by
          unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hPoolHdrOut x (by omega) (by omega))
      have hPoolOwnAccs : accOwner sAccs pool = accOwner s pool := by
        have hO : inAccMem (AccountView.ownerPtr pool) 32 := inAccMem_sub hLayout.poolMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
        have hOP : (AccountView.ownerPtr pool).toNat = pool.toNat + 40 := by
          change (pool + 40).toNat = pool.toNat + 40
          rw [u64_add_toNat_noWrap (by have := hLayout.poolMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (pool.toNat ≤ x.toNat ∧ x.toNat < pool.toNat + 88))
          (Nat.le_of_lt hO.2) (fun x hx => hPoolHdrOut x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hPercKeyAccs : accKey sAccs percProg = accKey s percProg := by
        have hK : inAccMem (AccountView.keyPtr percProg) 32 := inAccMem_sub hLayout.percMem (off := ABI.accKeyOffset) (w := 32) (by decide)
        have hKP : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 := by
          change (percProg + 8).toNat = percProg.toNat + 8
          rw [u64_add_toNat_noWrap (by have := hLayout.percMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
        refine readPubkey_eq_of_mem_eq_outside (W := fun x => x.toNat < STACK_MEM_HI.toNat ∨
            inSpan (AccountView.dataPtr receipt + InsRecOff.shares) 8 x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x)
          (Nat.le_of_lt hK.2) (fun x hx => by
            simp only [not_or] at hx; exact hSAccsOut x (Nat.le_of_not_lt hx.1) hx.2.1 hx.2.2) (fun x hx => ?_)
        have hIn88 : inSpan percProg 88 x := inSpan_mono (by omega) (by have : (32 : UInt64).toNat = 32 := rfl; have : (88 : UInt64).toNat = 88 := rfl; omega) hx
        simp only [not_or]
        exact ⟨by unfold inSpan at hx; have := hK.1; omega,
          fun hin => not_inSpan_of_spansDisjoint hLayout.percRecDisj (hInRecSh x hin) hIn88,
          fun hin => not_inSpan_of_spansDisjoint hLayout.percPoolDisj (hInPoolTot x hin) hIn88⟩
      have hMktOwnAccs : accOwner sAccs mkt = accOwner s mkt := by
        have hO : inAccMem (AccountView.ownerPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accOwnerOffset) (w := 32) (by decide)
        have hOP : (AccountView.ownerPtr mkt).toNat = mkt.toNat + 40 := by
          change (mkt + 40).toNat = mkt.toNat + 40
          rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
          (Nat.le_of_lt hO.2) (fun x hx => hSlotMem6 mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hMktKeyAccs : accKey sAccs mkt = accKey s mkt := by
        have hK : inAccMem (AccountView.keyPtr mkt) 32 := inAccMem_sub hLayout.mktMem (off := ABI.accKeyOffset) (w := 32) (by decide)
        have hKP : (AccountView.keyPtr mkt).toNat = mkt.toNat + 8 := by
          change (mkt + 8).toNat = mkt.toNat + 8
          rw [u64_add_toNat_noWrap (by have := hLayout.mktMem.2; have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
        exact readPubkey_eq_of_mem_eq_outside (W := fun x => ¬ (mkt.toNat ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat))
          (Nat.le_of_lt hK.2) (fun x hx => hSlotMem6 mkt (by simp) x (Classical.not_not.mp hx).1 (Classical.not_not.mp hx).2)
          (fun x hx => Classical.not_not.mpr (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))
      have hMktWrtAccs : sAccs.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 := by
        have hW : sAccs.mem (mkt + ABI.accIsWritableOffset) = sPre.mem (mkt + ABI.accIsWritableOffset) :=
          hAccsOut _ (inAccMem_sub hLayout.mktMem (off := ABI.accIsWritableOffset) (w := 1) (by decide)).1
        change sAccs.mem _ ≠ 0; rw [hW]; exact hMktWrtPre
      have hLayoutAccs : InsWithdrawLayoutOk sAccs pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :=
        { poolMem := hLayout.poolMem, recMem := hLayout.recMem, mktMem := hLayout.mktMem, percMem := hLayout.percMem
          mktDlNW := by rw [hDlPres6 mkt (by simp)]; exact hLayout.mktDlNW
          poolRecDisj := hLayout.poolRecDisj, recMktDisj := hLayout.recMktDisj, poolMktDisj := hLayout.poolMktDisj
          percPoolDisj := hLayout.percPoolDisj, percRecDisj := hLayout.percRecDisj
          poolNotCoreOwned := by rw [hPoolOwnAccs, hPercKeyAccs]; exact hLayout.poolNotCoreOwned
          cpiDisjPool := fun a ha => by
            have hD := hLayout.cpiDisjPool a ha; unfold accSlotDisjointFrom at hD ⊢; rw [hDlPres6 a ha]; exact hD
          cpiDisjRec := fun a ha => by
            have hD := hLayout.cpiDisjRec a ha; unfold accSlotDisjointFrom at hD ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hPoolDlPres]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD
            · rw [hDlPres6 a (by simp)]; exact hD }
      have hMktFieldAccs : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sAccs.mem x = s.mem x := by
        intro off w hw x hx
        have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
        have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x := inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
        exact hSAccsOut x (by unfold inSpan at hx; have := hM.1; omega)
          (fun hin => not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt (hInRecSh x hin))
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin))
      have hInsAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
          (hMktFieldAccs MktOff.insurance 8 (by decide))
      have hFrAccs : sAccs.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
          (hMktFieldAccs MktOff.insFronted 8 (by decide))
      have hStAccs : sAccs.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        hMktFieldAccs MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
          (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hPoolTotAccs : sAccs.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = totSh - burnShares :=
        (readU64_eq_of_memEqRange (Nat.le_of_lt hPoolTotMem.2) (fun x hx => hAccsOut x (by unfold inSpan at hx; have := hPoolTotMem.1; omega))).trans hSPrePool
      have hRecShAccs : sAccs.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares :=
        (readU64_eq_of_memEqRange (Nat.le_of_lt hRecShMem.2) (fun x hx => hAccsOut x (by unfold inSpan at hx; have := hRecShMem.1; omega))).trans hSPreRec
      have hSpAccs' : sAccs.stackSp.toNat = s2.stackSp.toNat - 56 := hSpAccsNat
      have hCpAccs' : sAccs.cpiHandler = s.cpiHandler := by
        rw [hCpAccs]; exact hMeta2.2.2.2.2.2.2.2.trans hCp1
      have ⟨_, hPostIns, hPostFr, hPostSt, hPostPool, hPostRec, hCpiWit⟩ :=
        cpiWithdrawInsurance_ok (by have := hStep2.1; omega) (by have := hStep2.2; omega)
          hA0 hA1 hA2 hA3 hA4 hA5 hA6 hMktWrtAccs (by rw [hMktOwnAccs, hPercKeyAccs]; exact hMktOwn)
          (by rw [hDlPres6 mkt (by simp)]; exact hMktLen) hLayoutAccs
          (by rw [hPercKeyAccs, hCpAccs']; exact hCore) hCpi
      rw [hInsAccs] at hPostIns; rw [hFrAccs] at hPostFr; rw [hStAccs] at hPostSt
      rw [hPoolTotAccs] at hPostPool; rw [hRecShAccs] at hPostRec
      have hReadEqLog : ∀ p, s'.readU64 p = sPostCpi.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
      have hRead8Log : ∀ p, s'.readU8 p = sPostCpi.readU8 p := fun p => congrFun hLogMem p
      refine ⟨by rw [hReadEqLog, hPostIns, u64_sub_toNat_noWrap hPayLe],
        by rw [hReadEqLog, hPostFr],
        by rw [hReadEqLog, hPostPool, u64_sub_toNat_noWrap (Nat.le_trans hBurnLeCur hCurLeTot)],
        by rw [hRead8Log, hPostSt],
        by rw [hReadEqLog, hPostRec, u64_sub_toNat_noWrap hBurnLeCur],
        fun _ => ?_⟩
      rcases hCpiWit with ⟨sCpi, inv, hP, hDL, hOp, hAmt, hSL, hSG⟩
      rw [hPercKeyAccs] at hP; rw [hMktKeyAccs, hBumpEq] at hSG
      exact ⟨sCpi, inv, hP, hDL, hOp, hAmt, hSL, hSG⟩
    · simp only [hPayPos, ↓reduceIte] at h
      have hPay0 : payout.toNat = 0 := by
        have hLe0 : ¬ (0 < payout.toNat) := fun hgt => hPayPos ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hgt)
        omega
      have hLogMem : s'.mem = sPre.mem := log64_mem_eq h
      have hReadEqLog : ∀ p, s'.readU64 p = sPre.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; simp only [hLogMem]
      have hRead8Log : ∀ p, s'.readU8 p = sPre.readU8 p := fun p => congrFun hLogMem p
      have hMktFieldPre : ∀ (off w : UInt64), off.toNat + w.toNat ≤ MktOff.size.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr mkt + off) w x → sPre.mem x = s.mem x := by
        intro off w hw x hx
        have hM := inAccMem_sub hMktDatMem (off := off) (w := w.toNat) hw
        have hInMkt : inSpan (AccountView.dataPtr mkt) MktOff.size x := inSpan_sub_offset (by have := hMktDatMem.2; omega) hw hx
        exact hSPreOut x (by unfold inSpan at hx; have := hM.1; omega)
          (fun hin => not_inSpan_of_spansDisjoint hLayout.recMktDisj hInMkt (hInRecSh x hin))
          (fun hin => not_inSpan_of_spansDisjoint hLayout.poolMktDisj hInMkt (hInPoolTot x hin))
      have hInsPre : sPre.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = s.readU64 (AccountView.dataPtr mkt + MktOff.insurance) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insurance) (w := 8) (by decide)).2)
          (hMktFieldPre MktOff.insurance 8 (by decide))
      have hFrPre : sPre.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) = s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) :=
        readU64_eq_of_memEqRange (Nat.le_of_lt (inAccMem_sub hMktDatMem (off := MktOff.insFronted) (w := 8) (by decide)).2)
          (hMktFieldPre MktOff.insFronted 8 (by decide))
      have hStPre : sPre.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) :=
        hMktFieldPre MktOff.status 1 (by decide) (AccountView.dataPtr mkt + MktOff.status)
          (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
      refine ⟨by rw [hReadEqLog, hInsPre, hPay0]; omega,
        by rw [hReadEqLog, hFrPre],
        by rw [hReadEqLog, hSPrePool, u64_sub_toNat_noWrap (Nat.le_trans hBurnLeCur hCurLeTot)],
        by rw [hRead8Log, hStPre],
        by rw [hReadEqLog, hSPreRec, u64_sub_toNat_noWrap hBurnLeCur],
        fun hPos => by omega⟩
  obtain ⟨hI'Eq, hF'Eq, hS'Eq, hSt'Eq, hRec'Eq, hCpiWit⟩ := hPostBranch
  refine ⟨hBurnPos, hBurnLeCur, hCurLeTot, hTotPos, hCdOk hLayout.recMem, hPayNat, hPayLe,
    hI'Eq, hF'Eq, hS'Eq, by rw [hSt'Eq], hRec'Eq, hCpiWit, fun hBurnLt => ?_⟩
  have ⟨_, hCash, hComb, _⟩ := withdraw_cash_only_preserves_both
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
    (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
    totSh.toNat burnShares.toNat hTotPos (Nat.le_of_lt hBurnLt)
  refine ⟨fun maxFrontBps => ?_, ?_, ?_⟩
  · rw [hI'Eq, hF'Eq, hS'Eq, hSt'Eq, hPayNat]; unfold mulDivNat
    exact InsPoolStep.withdraw _ _ _ _ _ hBurnLt
  · rw [hI'Eq, hS'Eq, hPayNat]; unfold mulDivNat; exact hCash
  · rw [hI'Eq, hF'Eq, hS'Eq, hPayNat]; unfold mulDivNat; exact hComb

/-- **T11K-a (`core_mktInsStepLaw_refines_insPoolTrace` — Core-to-Model Refinement)**:
    Every non-withdrawal Core market transition (`Spec.MktInsStepLaw percProgId signers m1 m2`
    with `acctMktInsuranceAuth m1 ≠ Pubkey.zero` and `acctMktInsuranceAuth m1 ∉ signers`)
    directly refines an `InsPoolTrace` (of length 1 or 2 using ONLY `fronting`, `repay`,
    `donate`, and `resolveSweep`), keeping pool total shares `S` unchanged! -/
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : Spec.MktInsStepLaw percProgId signers m1 m2)
    (hL1 : Spec.isLiveMktAcct percProgId m1) (hL2 : Spec.isLiveMktAcct percProgId m2)
    (hAuthNZ : Spec.acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : Spec.acctMktInsuranceAuth m1 ∉ signers)
    (hResMono : Spec.acctMktStatus m1 = STATUS_RESOLVED → Spec.acctMktStatus m2 = STATUS_RESOLVED)
    (hNoSpontF : Spec.acctMktStatus m2 ≠ STATUS_RESOLVED →
      (Spec.acctMktInsurance m1).toNat ≤ (Spec.acctMktInsurance m2).toNat →
      (Spec.acctMktInsFronted m2).toNat ≤ (Spec.acctMktInsFronted m1).toNat)
    (hResZeroF : Spec.acctMktStatus m2 = STATUS_RESOLVED → (Spec.acctMktInsFronted m2).toNat = 0) :
    InsPoolTrace (Spec.acctMktMaxFrontBps m1).toNat
      ((Spec.acctMktInsurance m1).toNat, (Spec.acctMktInsFronted m1).toNat, S,
        decide (Spec.acctMktStatus m1 = STATUS_RESOLVED))
      ((Spec.acctMktInsurance m2).toNat, (Spec.acctMktInsFronted m2).toNat, S,
        decide (Spec.acctMktStatus m2 = STATUS_RESOLVED)) := by
  let I1 := (Spec.acctMktInsurance m1).toNat
  let F1 := (Spec.acctMktInsFronted m1).toNat
  let I2 := (Spec.acctMktInsurance m2).toNat
  let F2 := (Spec.acctMktInsFronted m2).toNat
  let maxBps := (Spec.acctMktMaxFrontBps m1).toNat
  rcases hLaw hL1 hL2 with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  · by_cases hSt2 : Spec.acctMktStatus m2 = STATUS_RESOLVED
    · have hCash : I1 ≤ I2 := hRes hSt2 hAuthNZ
      have hF20 : F2 = 0 := hResZeroF hSt2
      have hDec2 : decide (Spec.acctMktStatus m2 = STATUS_RESOLVED) = true := decide_eq_true hSt2
      change InsPoolTrace maxBps (I1, F1, S, decide (Spec.acctMktStatus m1 = STATUS_RESOLVED))
        (I2, F2, S, decide (Spec.acctMktStatus m2 = STATUS_RESOLVED))
      rw [hDec2, hF20]
      have h1 : InsPoolStep maxBps (I1, F1, S, decide (Spec.acctMktStatus m1 = STATUS_RESOLVED)) (I1, 0, S, true) :=
        InsPoolStep.resolveSweep I1 F1 S _
      have h2 : InsPoolStep maxBps (I1, 0, S, true) (I1 + (I2 - I1), 0, S, true) :=
        InsPoolStep.donate I1 0 S (I2 - I1) true
      rw [show I1 + (I2 - I1) = I2 by omega] at h2
      exact InsPoolTrace.trans (InsPoolTrace.single h1) (InsPoolTrace.single h2)
    · have hSt1 : Spec.acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
      have hDec1 : decide (Spec.acctMktStatus m1 = STATUS_RESOLVED) = false := decide_eq_false hSt1
      have hDec2 : decide (Spec.acctMktStatus m2 = STATUS_RESOLVED) = false := decide_eq_false hSt2
      change InsPoolTrace maxBps (I1, F1, S, decide (Spec.acctMktStatus m1 = STATUS_RESOLVED))
        (I2, F2, S, decide (Spec.acctMktStatus m2 = STATUS_RESOLVED))
      rw [hDec1, hDec2]
      rcases hNonRes hSt2 with ⟨hSumLe, hILe | ⟨hSumEq, hCap⟩⟩
      · have hFLe : F2 ≤ F1 := hNoSpontF hSt2 hILe
        have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 + (F1 - F2), F1 - (F1 - F2), S, false) :=
          InsPoolStep.repay I1 F1 S (F1 - F2) false (by omega)
        have h2 : InsPoolStep maxBps (I1 + (F1 - F2), F2, S, false) ((I1 + (F1 - F2)) + (I2 - (I1 + (F1 - F2))), F2, S, false) :=
          InsPoolStep.donate (I1 + (F1 - F2)) F2 S (I2 - (I1 + (F1 - F2))) false
        rw [show F1 - (F1 - F2) = F2 by omega] at h1
        rw [show (I1 + (F1 - F2)) + (I2 - (I1 + (F1 - F2))) = I2 by omega] at h2
        exact InsPoolTrace.trans (InsPoolTrace.single h1) (InsPoolTrace.single h2)
      · by_cases hI2Le : I2 ≤ I1
        · have hBpsEq : BPS_DEN.toNat = 10_000 := rfl
          have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 - (I1 - I2), F1 + (I1 - I2), S, false) :=
            InsPoolStep.fronting I1 F1 S (I1 - I2) (by omega) (by rw [show F1 + (I1 - I2) = F2 by omega, ← hSumEq]; rwa [hBpsEq] at hCap)
          rw [show I1 - (I1 - I2) = I2 by omega, show F1 + (I1 - I2) = F2 by omega] at h1
          exact InsPoolTrace.single h1
        · have h1 : InsPoolStep maxBps (I1, F1, S, false) (I1 + (F1 - F2), F1 - (F1 - F2), S, false) :=
            InsPoolStep.repay I1 F1 S (F1 - F2) false (by omega)
          rw [show I1 + (F1 - F2) = I2 by omega, show F1 - (F1 - F2) = F2 by omega] at h1
          exact InsPoolTrace.single h1

/-- **T11K-b (`core_mktInsStepLaw_preserves_cash_floor`)**:
    Even WITHOUT extra `F` hypotheses, bare `Spec.MktInsStepLaw` (with `insuranceAuth ∉ signers`
    and `insuranceAuth ≠ Pubkey.zero`) unconditionally preserves both the combined-NAV ratio
    (on non-resolved steps) and the worst-case `(10_000 - maxFrontBps) / 10_000` cash floor! -/
theorem core_mktInsStepLaw_preserves_cash_floor
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct}
    {I₀ F₀ S₀ S : Nat}
    (hLaw : Spec.MktInsStepLaw percProgId signers m1 m2)
    (hL1 : Spec.isLiveMktAcct percProgId m1) (hL2 : Spec.isLiveMktAcct percProgId m2)
    (hBps : (Spec.acctMktMaxFrontBps m1).toNat ≤ 10_000)
    (hAuthNZ : Spec.acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : Spec.acctMktInsuranceAuth m1 ∉ signers)
    (hResMono : Spec.acctMktStatus m1 = STATUS_RESOLVED → Spec.acctMktStatus m2 = STATUS_RESOLVED)
    (hNav1 : Spec.acctMktStatus m1 ≠ STATUS_RESOLVED →
      (I₀ + F₀) * S ≤ ((Spec.acctMktInsurance m1).toNat + (Spec.acctMktInsFronted m1).toNat) * S₀)
    (hFlr1 : (I₀ + F₀) * (10_000 - (Spec.acctMktMaxFrontBps m1).toNat) * S ≤
      (Spec.acctMktInsurance m1).toNat * 10_000 * S₀) :
    (Spec.acctMktStatus m2 ≠ STATUS_RESOLVED →
      (I₀ + F₀) * S ≤ ((Spec.acctMktInsurance m2).toNat + (Spec.acctMktInsFronted m2).toNat) * S₀) ∧
    (I₀ + F₀) * (10_000 - (Spec.acctMktMaxFrontBps m1).toNat) * S ≤
      (Spec.acctMktInsurance m2).toNat * 10_000 * S₀ := by
  let I1 := (Spec.acctMktInsurance m1).toNat
  let F1 := (Spec.acctMktInsFronted m1).toNat
  let I2 := (Spec.acctMktInsurance m2).toNat
  let F2 := (Spec.acctMktInsFronted m2).toNat
  let maxBps := (Spec.acctMktMaxFrontBps m1).toNat
  rcases hLaw hL1 hL2 with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  · by_cases hSt2 : Spec.acctMktStatus m2 = STATUS_RESOLVED
    · have hCash : I1 ≤ I2 := hRes hSt2 hAuthNZ
      exact ⟨fun hNe => absurd hSt2 hNe,
        Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 hCash))⟩
    · have hSt1 : Spec.acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
      rcases hNonRes hSt2 with ⟨hSumLe, hILe | ⟨hSumEq, hCap⟩⟩
      · exact ⟨fun _ => Nat.le_trans (hNav1 hSt1) (Nat.mul_le_mul_right S₀ hSumLe),
          Nat.le_trans hFlr1 (Nat.mul_le_mul_right S₀ (Nat.mul_le_mul_right 10_000 hILe))⟩
      · have hBpsEq : BPS_DEN.toNat = 10_000 := rfl
        rw [hBpsEq] at hCap
        have hK : (I1 + F1) * (10_000 - maxBps) ≤ I2 * 10_000 := by
          have h1 : (I1 + F1) * (10_000 - maxBps) + (I1 + F1) * maxBps = (I1 + F1) * 10_000 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hBps]
          have h2 : I2 * 10_000 + F2 * 10_000 = (I1 + F1) * 10_000 := by rw [← Nat.add_mul, hSumEq]
          have hCap' : F2 * 10_000 ≤ (I1 + F1) * maxBps := by
            change F2 * 10_000 ≤ (I2 + F2) * maxBps at hCap; rwa [hSumEq] at hCap
          omega
        refine ⟨fun _ => by change (I₀ + F₀) * S ≤ (I2 + F2) * S₀; rw [hSumEq]; exact hNav1 hSt1, ?_⟩
        change (I₀ + F₀) * (10_000 - maxBps) * S ≤ I2 * 10_000 * S₀
        calc (I₀ + F₀) * (10_000 - maxBps) * S = ((I₀ + F₀) * S) * (10_000 - maxBps) := by ac_rfl
          _ ≤ ((I1 + F1) * S₀) * (10_000 - maxBps) := Nat.mul_le_mul_right _ (hNav1 hSt1)
          _ = ((I1 + F1) * (10_000 - maxBps)) * S₀ := by ac_rfl
          _ ≤ (I2 * 10_000) * S₀ := Nat.mul_le_mul_right S₀ hK

/-- **Combined Core + Compiled `InsuranceModule` Coupled Transition (`CombinedInsStep`)**:
    Every step in the coupled `(I, F, S, res)` system is witnessed by EITHER:
    1. `modDeposit`: an ACTUAL succeeding compiled `InsuranceModule.handleDeposit input s = .ok () s'`
       (on an already-initialized pool `0 < S` with `CoreInsDepositCpiContract` and Agave layout),
    2. `modWithdraw`: an ACTUAL succeeding compiled `InsuranceModule.handleWithdraw input s = .ok () s'`
       (with `burn < S`, e.g., any LP burn under `DEAD_INS_SHARES` lock, live `mkt`,
       `CoreInsWithdrawCpiContract`, and Agave layout — the ONLY path where `poolKey` PDA-signs `Op 9`!),
    3. `coreMktStep`: an ACTUAL Core market transition satisfying `Spec.MktInsStepLaw percProgId signers m1 m2`
       with `acctMktInsuranceAuth m1 = poolKey ≠ Pubkey.zero` and `poolKey ∉ signers` (no external
       `insuranceAuth` spoof!), keeping `S` unchanged since Core does not own `pool`. -/
inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 664 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleDeposit input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok srcTok s)
      (hC6 : AccountView.nextCursor srcTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hInit : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
      (hCore : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | modWithdraw {input : Ptr} {s s' : SvmState}
      {n : UInt64} {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
      {ix : LeanSVM.ByteSlice} {progId : Ptr}
      (hSpLo : 744 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (hExec : InsuranceModule.handleWithdraw input s = .ok () s')
      (hP0 : parseIxOnly input s = .ok (n, pool, ix, progId) s)
      (hC1 : AccountView.nextCursor pool s = .ok receipt s)
      (hC2 : AccountView.nextCursor receipt s = .ok owner s)
      (hC3 : AccountView.nextCursor owner s = .ok dex s)
      (hC4 : AccountView.nextCursor dex s = .ok mkt s)
      (hC5 : AccountView.nextCursor mkt s = .ok destTok s)
      (hC6 : AccountView.nextCursor destTok s = .ok mint s)
      (hC7 : AccountView.nextCursor mint s = .ok vaultPda s)
      (hC8 : AccountView.nextCursor vaultPda s = .ok tokProg s)
      (hC9 : AccountView.nextCursor tokProg s = .ok percProg s)
      (hPoolKey : accKey s pool = poolKey)
      (hPercKey : accKey s percProg = percProgId)
      (hMktOwn : accOwner s mkt = percProgId)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hBurnLt : (s.readU64 (ix.ptr + 1)).toNat < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat)
      (hLayout : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hCore : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
        ((s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat,
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat,
         (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat,
         decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED))
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
      (hLaw : Spec.MktInsStepLaw percProgId signers m1 m2)
      (hL1 : Spec.isLiveMktAcct percProgId m1) (hL2 : Spec.isLiveMktAcct percProgId m2)
      (hAuthEq : Spec.acctMktInsuranceAuth m1 = poolKey)
      (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ signers)
      (hMaxBps : (Spec.acctMktMaxFrontBps m1).toNat = maxFrontBps)
      (hResMono : Spec.acctMktStatus m1 = STATUS_RESOLVED → Spec.acctMktStatus m2 = STATUS_RESOLVED)
      (hNoSpontF : Spec.acctMktStatus m2 ≠ STATUS_RESOLVED →
        (Spec.acctMktInsurance m1).toNat ≤ (Spec.acctMktInsurance m2).toNat →
        (Spec.acctMktInsFronted m2).toNat ≤ (Spec.acctMktInsFronted m1).toNat)
      (hResZeroF : Spec.acctMktStatus m2 = STATUS_RESOLVED → (Spec.acctMktInsFronted m2).toNat = 0) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((Spec.acctMktInsurance m1).toNat, (Spec.acctMktInsFronted m1).toNat, S,
          decide (Spec.acctMktStatus m1 = STATUS_RESOLVED))
        ((Spec.acctMktInsurance m2).toNat, (Spec.acctMktInsFronted m2).toNat, S,
          decide (Spec.acctMktStatus m2 = STATUS_RESOLVED))

/-- Reflexive-transitive interleaved trace of Core market transitions and compiled `InsuranceModule`
    `Deposit` / `Withdraw` transitions. -/
inductive CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (st : Nat × Nat × Nat × Bool) : CombinedInsTrace percProgId poolKey maxFrontBps st st
  | step {st0 st1 st2 : Nat × Nat × Nat × Bool} :
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st1 →
      CombinedInsStep percProgId poolKey maxFrontBps st1 st2 →
      CombinedInsTrace percProgId poolKey maxFrontBps st0 st2

/-- **T11L-a (`combinedInsStep_refines_insPoolTrace`)**:
    Every single `CombinedInsStep` (compiled `handleDeposit`, compiled `handleWithdraw`, or Core
    `MktInsStepLaw` non-withdrawal transition) refines an `InsPoolTrace`! -/
theorem combinedInsStep_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | modDeposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg',
      ix', progId', _, _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, hRef⟩ := compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    have ⟨_, _, _, _, _, _, hBr⟩ := hRef hLayout (by rw [hPercKey]; exact hCore)
    rcases hBr with ⟨h0, _⟩ | ⟨_, _, _, _, _, hSt, _, _⟩
    · omega
    · exact InsPoolTrace.single (hSt maxFrontBps)
  | modWithdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMktOwn hMktLen hMktMag hBurnLt hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg',
      ix', progId', _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    have hRes := hRef (by rw [hPercKey]; exact hMktOwn) hMktLen hMktMag hLayout (by rw [hPercKey]; exact hCore)
    exact InsPoolTrace.single ((hRes.2.2.2.2.2.2.2.2.2.2.2.2.2 hBurnLt).1 maxFrontBps)
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps hResMono hNoSpontF hResZeroF =>
    rw [← hMaxBps]
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2
      (by rw [hAuthEq]; exact hPoolNZ) (by rw [hAuthEq]; exact hNoSig) hResMono hNoSpontF hResZeroF

/-- **T11L-b (`combinedInsTrace_refines_insPoolTrace` — Gap 10 End-to-End Trace Refinement)**:
    ANY interleaved trace of compiled `InsuranceModule.handleDeposit`, compiled
    `InsuranceModule.handleWithdraw`, and Core `MktInsStepLaw` non-withdrawal transitions
    refines `InsPoolTrace`! -/
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN) :
    InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact .refl _
  | step _ hSt ih => exact InsPoolTrace.trans ih (combinedInsStep_refines_insPoolTrace hSt)

/-- **T11L-c (`combined_core_and_module_unconditional_cash_floor` — Gap 10 Headline Corollary)**:
    Across ANY interleaved sequence of compiled `InsuranceModule.handleDeposit`, compiled
    `InsuranceModule.handleWithdraw`, and Core non-withdrawal `MktInsStepLaw` market transitions
    (where `poolKey = mkt.insuranceAuth ≠ Pubkey.zero` never signs external Core withdrawals):
    1. `0 < Sₙ`,
    2. For all non-resolved states (`resₙ = false`): `(I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀`,
    3. Unconditional worst-case cash floor (even across fronting, panic exits, AND bankruptcy
       `ResolveMarket`): `(I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀`,
    4. Per-LP worst-case cash redemption floor:
       `∀ sh, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ`,
    5. Zero-loss specialization (`maxFrontBps = 0`):
       `I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ`,
    6. Zero LP-to-LP dilution on EVERY compiled module deposit or withdrawal step: no other LP's
       deposit or withdrawal can EVER dilute an incumbent LP's `I / S` or `(I + F) / S`! -/
theorem combined_core_and_module_unconditional_cash_floor
    {percProgId poolKey : Pubkey} {maxFrontBps I₀ F₀ S₀ Iₙ Fₙ Sₙ : Nat} {resₙ : Bool}
    (hBps : maxFrontBps ≤ 10_000) (hS0 : 0 < S₀)
    (hInitFloor : (I₀ + F₀) * (10_000 - maxFrontBps) ≤ I₀ * 10_000)
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps (I₀, F₀, S₀, false) (Iₙ, Fₙ, Sₙ, resₙ)) :
    0 < Sₙ ∧
    (resₙ = false → (I₀ + F₀) * Sₙ ≤ (Iₙ + Fₙ) * S₀) ∧
    (I₀ + F₀) * (10_000 - maxFrontBps) * Sₙ ≤ Iₙ * 10_000 * S₀ ∧
    (∀ sh : Nat, (sh * (I₀ + F₀) * (10_000 - maxFrontBps)) / (10_000 * S₀) ≤ (sh * Iₙ) / Sₙ) ∧
    (maxFrontBps = 0 → I₀ * Sₙ ≤ Iₙ * S₀ ∧ ∀ sh : Nat, (sh * I₀) / S₀ ≤ (sh * Iₙ) / Sₙ) ∧
    (∀ (I₁ F₁ S₁ I₂ F₂ S₂ : Nat) (res₁ res₂ : Bool),
      CombinedInsStep percProgId poolKey maxFrontBps (I₁, F₁, S₁, res₁) (I₂, F₂, S₂, res₂) →
      (S₂ ≠ S₁) →
      I₁ * S₂ ≤ I₂ * S₁ ∧ (I₁ + F₁) * S₂ ≤ (I₂ + F₂) * S₁) := by
  have hMain := insurance_lp_unconditional_cash_floor hBps hS0 hInitFloor
    (combinedInsTrace_refines_insPoolTrace hTr)
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2, ?_⟩
  intro I₁ F₁ S₁ I₂ F₂ S₂ res₁ res₂ hSt hSNe
  cases hSt with
  | modDeposit hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hInit hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', srcTok', mint', vaultPda', tokProg', percProg',
      ix', progId', _, _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, hRef⟩ := compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    have ⟨_, _, _, _, _, _, hBr⟩ := hRef hLayout (by rw [hPercKey]; exact hCore)
    rcases hBr with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hComb, hCash⟩
    · omega
    · exact ⟨hCash, hComb⟩
  | modWithdraw hSpLo hSpHi hExec hP0 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 _ hPercKey hMktOwn hMktLen hMktMag hBurnLt hLayout hCore =>
    obtain ⟨n', pool', receipt', owner', dex', mkt', destTok', mint', vaultPda', tokProg', percProg',
      ix', progId', _, hP0', _, _, hC1', hC2', hC3', hC4', hC5', hC6', hC7', hC8', hC9',
      _, _, _, _, _, _, _, _, _, hRef⟩ := compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi hExec
    rw [hP0] at hP0'; cases hP0'
    rw [hC1] at hC1'; cases hC1'; rw [hC2] at hC2'; cases hC2'; rw [hC3] at hC3'; cases hC3'
    rw [hC4] at hC4'; cases hC4'; rw [hC5] at hC5'; cases hC5'; rw [hC6] at hC6'; cases hC6'
    rw [hC7] at hC7'; cases hC7'; rw [hC8] at hC8'; cases hC8'; rw [hC9] at hC9'; cases hC9'
    have hRes := hRef (by rw [hPercKey]; exact hMktOwn) hMktLen hMktMag hLayout (by rw [hPercKey]; exact hCore)
    have ⟨_, hCash, hComb⟩ := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2 hBurnLt
    exact ⟨hCash, hComb⟩
  | coreMktStep => exact absurd rfl hSNe

end Percolator.Verify.T11
