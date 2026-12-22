import Percolator.Matchers.Proofs.FootKit

/-!
# Percolator.Matchers.Proofs.SvmKit

Shared read-only monad helpers (`ReadOnly`) and zero-`whnf` `pubkeyCopy` / span lemmas reused
across `LimitMatcherSvm` and `OracleAmmMatcherSvm`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec

def ReadOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ {s : SvmState} {a : α} {t : SvmState}, m s = .ok a t → t = s

theorem ReadOnly.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ReadOnly m) (hf : ∀ a, ReadOnly (f a)) : ReadOnly (m >>= f) := by
  intro s b t h
  obtain ⟨a, mid, h1, h2⟩ := step_bind h
  exact (hf a h2).trans (hm h1)

theorem ReadOnly.pure {α : Type} (a : α) : ReadOnly (Pure.pure a : SolanaM α) := by
  intro s b t h
  exact ((pure_ok_iff ..).mp h).2

theorem ReadOnly.require (c : Bool) (e : UInt64) : ReadOnly (SolanaM.require c e) := by
  intro s a t h
  unfold SolanaM.require at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · cases h

theorem ReadOnly.ite {α : Type} (c : Bool) {a b : SolanaM α}
    (ha : ReadOnly a) (hb : ReadOnly b) : ReadOnly (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem ReadOnly.loadU8 (p off : Ptr) : ReadOnly (loadU8 p off) := by
  intro s a t h
  cases h
  rfl

theorem ReadOnly.loadU16 (p off : Ptr) : ReadOnly (loadU16 p off) := by
  intro s a t h
  cases h
  rfl

theorem ReadOnly.loadU32 (p off : Ptr) : ReadOnly (loadU32 p off) := by
  intro s a t h
  cases h
  rfl

theorem ReadOnly.loadU64 (p off : Ptr) : ReadOnly (loadU64 p off) := by
  intro s a t h
  cases h
  rfl

theorem ReadOnly.dataLen (acc : AccountView) : ReadOnly (AccountView.dataLen acc) := by
  intro s a t h
  cases h
  rfl

theorem ReadOnly.pubkeyEq' (a b : Ptr) : ReadOnly (pubkeyEq a b) := by
  intro s v t h
  unfold pubkeyEq at h
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure] at h
  split at h
  · cases h
    rfl
  · simp only [SolanaM.bind, rawLoadU64] at h
    split at h
    · cases h
      rfl
    · simp only [SolanaM.bind, rawLoadU64] at h
      split at h
      · cases h
        rfl
      · simp only [SolanaM.bind, rawLoadU64] at h
        cases h
        rfl

theorem not_inSpanNat_sub {d p x : Ptr} {len n off : Nat}
    (hP : p.toNat = d.toNat + off) (hSub : off + n ≤ len) (hx : ¬ inSpanNat d len x) :
    x.toNat < p.toNat ∨ p.toNat + n ≤ x.toNat :=
  Classical.byContradiction fun h => hx ⟨by omega, by omega⟩

theorem pubkeyCopy_mem_outside {s t : SvmState} {dst src x : Ptr}
    (hDisj : spansDisjoint dst 32 src 32) (hDst : dst.toNat + 32 ≤ 2 ^ 64)
    (hSrc : src.toNat + 32 ≤ 2 ^ 64)
    (hOut : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat)
    (hCopy : pubkeyCopy dst src s = .ok () t) : t.mem x = s.mem x := by
  rw [(pubkeyCopy_ok_iff _ _ _ _ hDisj hDst hSrc).mp hCopy]
  exact writePubkey_mem_outside hDst hOut

theorem pubkeyCopy_read_same {s t : SvmState} {dst src : Ptr}
    (hDisj : spansDisjoint dst 32 src 32) (hDst : dst.toNat + 32 ≤ 2 ^ 64)
    (hSrc : src.toNat + 32 ≤ 2 ^ 64) (hCopy : pubkeyCopy dst src s = .ok () t) :
    readPubkey t dst = readPubkey s src := by
  rw [(pubkeyCopy_ok_iff _ _ _ _ hDisj hDst hSrc).mp hCopy]
  exact readPubkey_writePubkey_same _ _ _ hDst

theorem pubkeyCopy_read_disjoint {s t : SvmState} {dst src q : Ptr}
    (hDisj : spansDisjoint dst 32 src 32) (hDst : dst.toNat + 32 ≤ 2 ^ 64)
    (hSrc : src.toNat + 32 ≤ 2 ^ 64) (hQ : q.toNat + 32 ≤ 2 ^ 64)
    (hDQ : spansDisjoint dst 32 q 32) (hCopy : pubkeyCopy dst src s = .ok () t) :
    readPubkey t q = readPubkey s q := by
  rw [(pubkeyCopy_ok_iff _ _ _ _ hDisj hDst hSrc).mp hCopy]
  exact readPubkey_writePubkey_disjoint _ _ _ _ hDst hQ hDQ

theorem readPubkey_eq_of_mem_outside {st s : SvmState} {d k : Ptr} {sz : UInt64}
    (hOut : ∀ x, ¬ inSpanNat d sz.toNat x → st.mem x = s.mem x)
    (hFit : k.toNat + 32 ≤ 2 ^ 64) (hDj : spansDisjoint d sz k 32) :
    readPubkey st k = readPubkey s k := by
  apply readPubkey_eq_of_memEqRange hFit
  intro x hx
  have ⟨hxLo, hxHi⟩ : k.toNat ≤ x.toNat ∧ x.toNat < k.toNat + 32 := hx
  apply hOut
  intro hIn
  unfold inSpanNat at hIn
  unfold spansDisjoint at hDj
  omega

end Percolator.Matchers.Proofs
