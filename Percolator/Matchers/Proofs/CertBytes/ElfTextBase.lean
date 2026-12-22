import Percolator.Matchers.Proofs.CertBytes.ElfLabels

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler.ElfReplay

def encSegEq (lp : List (String × Nat)) (pc : Nat) (xs : List LeanSVM.SBPF.Insn)
    (bs : ByteArray) (ep : Nat) : Bool :=
  match encodeSegment lp 0 0 pc xs with
  | .ok (b, p) => b.data == bs.data && p == ep
  | .error _ => false

theorem encSegEq_sound {lp : List (String × Nat)} {pc : Nat} {xs : List LeanSVM.SBPF.Insn}
    {bs : ByteArray} {ep : Nat} (h : encSegEq lp pc xs bs ep = true) :
    encodeSegment lp 0 0 pc xs = .ok (bs, ep) := by
  unfold encSegEq at h
  cases hE : encodeSegment lp 0 0 pc xs with
  | error e =>
    rw [hE] at h
    cases h
  | ok r =>
    rcases r with ⟨b, p⟩
    rw [hE] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hb, hp⟩
    subst hp
    have hEq : b = bs := ByteArray.ext hb
    subst hEq
    rfl

end Percolator.Matchers.Proofs.CertBytes
