import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-
  Companions.Vendor.PdaBuf: readback and frame lemmas for the 104-byte stack buffer that `derivePdaL` writes.
  Copied from percolator-lean a653dcf, Percolator/Verify/TypedGovPdaBuf.lean lines 16-144 (upstream deleted the file in ca1d7ab6).
  Depends on lean-svm only.
-/
namespace Companions.Vendor.PdaBuf

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto

theorem u64_ne_zero_of_pos {x : UInt64} (h : 0 < x.toNat) : x ≠ 0 := fun e =>
  Nat.ne_of_gt h (congrArg UInt64.toNat e)

theorem memReadBytes_eq_of_eq {m1 m2 : UInt64 → UInt8} {p : UInt64} {n : Nat}
    (h : ∀ i, i < n → m1 (p + UInt64.ofNat i) = m2 (p + UInt64.ofNat i)) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := by
      have := h 0 (Nat.zero_lt_succ k)
      simpa using this
    rw [h0]
    congr 1
    apply ih
    intro i hi
    have := h (i + 1) (Nat.succ_lt_succ hi)
    simpa [UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm] using this

theorem s_readBytes_eq (s : SvmState) (p : UInt64) (n : Nat) :
    s.readBytes p n = memReadBytes s.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold SvmState.readBytes memReadBytes
    congr 1
    exact ih (p + 1)

private theorem buf_writeU64_other {s : SvmState} {b i j v : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (hi : i.toNat + 8 ≤ 104) (hj : j.toNat + 8 ≤ 104)
    (hDisj : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (b + i) v).readU64 (b + j) = s.readU64 (b + j) := by
  have ai := u64_add_toNat_noWrap (show b.toNat + i.toNat < 2 ^ 64 by omega)
  have aj := u64_add_toNat_noWrap (show b.toNat + j.toNat < 2 ^ 64 by omega)
  refine readU64_writeU64_disjoint_span s _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ai, aj, show (8 : UInt64).toNat = 8 from rfl]
  omega

private theorem buf_writeU64_out {s : SvmState} {b o v x : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (ho : o.toNat + 8 ≤ 104)
    (hOut : x.toNat < b.toNat ∨ b.toNat + 104 ≤ x.toNat) :
    (s.writeU64 (b + o) v).mem x = s.mem x := by
  have ao := u64_add_toNat_noWrap (show b.toNat + o.toNat < 2 ^ 64 by omega)
  exact mem_writeU64_outside_span s (b + o) x v (by omega) (by
    unfold inSpan
    rw [ao, show (8 : UInt64).toNat = 8 from rfl]
    omega)

private theorem readBytes_writeU64_buf4 {s : SvmState} {b o v : UInt64}
    (hFit : b.toNat + 104 < 2 ^ 64) (hlo : 4 ≤ o.toNat) (hhi : o.toNat + 8 ≤ 104) :
    memReadBytes (s.writeU64 (b + o) v).mem b 4 = memReadBytes s.mem b 4 :=
  memReadBytes_eq_of_eq fun i hi => by
    have ao := u64_add_toNat_noWrap (show b.toNat + o.toNat < 2 ^ 64 by omega)
    have hbi := u64_add_toNat_noWrap (show b.toNat + (UInt64.ofNat i).toNat < 2 ^ 64 by
      rw [UInt64.toNat_ofNat']
      omega)
    have hi' : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact mem_writeU64_outside_span s (b + o) (b + UInt64.ofNat i) v (by omega) (by
      unfold inSpan
      rw [ao, hbi, hi', show (8 : UInt64).toNat = 8 from rfl]
      omega)

theorem buf_chain_outside {s : SvmState} {b k1 k2 k2Len x : UInt64} {tag : UInt32}
    (hFit : b.toNat + 104 < 2 ^ 64) (hOut : x.toNat < b.toNat ∨ b.toNat + 104 ≤ x.toNat) :
    let s10 := ((((((((s.writeU32 b tag).writeU64 (b + 8) b).writeU64 (b + 16) 4).writeU64
      (b + 24) k1).writeU64 (b + 32) 32).writeU64 (b + 40) k2).writeU64
      (b + 48) k2Len).writeU64 (b + 56) (b + 4)).writeU64 (b + 64) 1
    s10.mem x = s.mem x := by
  dsimp only
  rw [buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    buf_writeU64_out hFit (by decide) hOut, buf_writeU64_out hFit (by decide) hOut,
    mem_writeU32_outside s b x tag (by omega) (by
      unfold inSpan
      rw [show (4 : UInt64).toNat = 4 from rfl]
      omega)]

theorem buf_chain_reads {s : SvmState} {b k1 k2 k2Len : UInt64} {tag : UInt32}
    (hFit : b.toNat + 104 < 2 ^ 64) :
    let s10 := ((((((((s.writeU32 b tag).writeU64 (b + 8) b).writeU64 (b + 16) 4).writeU64
      (b + 24) k1).writeU64 (b + 32) 32).writeU64 (b + 40) k2).writeU64
      (b + 48) k2Len).writeU64 (b + 56) (b + 4)).writeU64 (b + 64) 1
    memReadBytes s10.mem b 4 = u32ToLeBytes tag ∧
    s10.readU64 (b + 8) = b ∧ s10.readU64 (b + 16) = 4 ∧
    s10.readU64 (b + 24) = k1 ∧ s10.readU64 (b + 32) = 32 ∧
    s10.readU64 (b + 40) = k2 ∧ s10.readU64 (b + 48) = k2Len := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      readBytes_writeU64_buf4 hFit (by decide) (by decide),
      memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32, readU32_writeU32_same]
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']
  · rw [buf_writeU64_other hFit (by decide) (by decide) (by decide),
      buf_writeU64_other hFit (by decide) (by decide) (by decide), readU64_writeU64_same']

end Companions.Vendor.PdaBuf
