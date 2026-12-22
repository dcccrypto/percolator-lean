import Percolator.Audit.ExitStep

/-!
# Percolator.Audit.ExitStepShort

The two parser-level rejections behind the reject arms of `ExitStepIff`, proved once per parser:
too few accounts (`parseStrict2/3/4/7`, `parsePrefixStrict`, and the `num ≥ k` check that each of them
and Vault Op 5 run first) and a duplicated key in the strict prefix (`parseStrict2/3/4`).
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt

/-! ### 1. Too few accounts -/

/-- A parser that reads the account count and requires at least `k` accounts never succeeds on fewer. -/
theorem count_short {α : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {k : Nat} (hB : AgaveTxBounds c ms sg ix) (short : ms.length < k) (hk : k < 2 ^ 64)
    {s : SvmState} (mem : s.mem = (serializeTx c ms sg ix pid).mem) (e : UInt64) (g : UInt64 → SolanaM α) :
    ∀ r t, (Input.numAccounts ACC_MEM_LO >>= fun num =>
      SolanaM.require (num >= UInt64.ofNat k) e >>= fun _ => g num) s ≠ .ok r t := by
  intro r t h
  have hv := ValidSerializedInput.of_mem_eq mem (serializeTx_valid_input_of_bounds c ms sg ix pid hB)
  have lt : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
  have num : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat ms.length) s := by
    change SvmStep.ok (s.readU64 ACC_MEM_LO) s = _
    rw [hv.numAccsEq, txAccSpecs_length]
  have no : decide (UInt64.ofNat ms.length >= UInt64.ofNat k) = false := by
    rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hk]
    omega
  rw [bind_ok num] at h
  obtain ⟨_, _, req, _⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require, no, Bool.false_eq_true, ↓reduceIte] at req
  cases req

theorem err_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {e : UInt64}
    (h : m s = .err e t) : (m >>= f) s = .err e t := by
  simp only [Bind.bind, SolanaM.bind, h]

/-- A parser failure fails the whole handler that binds it. -/
theorem err_of_bind_parse {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState}
    (h : ∀ r t, m s ≠ .ok r t) : ∃ e t, (m >>= f) s = .err e t := by
  cases hm : m s with
  | ok r t => exact absurd hm (h r t)
  | err e t => exact ⟨e, t, err_bind hm⟩

theorem succeeded_false_of_parse {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState}
    (h : ∀ r t, m s ≠ .ok r t) : Contract.succeeded ((m >>= f) s) = false := by
  obtain ⟨e, t, he⟩ := err_of_bind_parse (f := f) h
  rw [he]
  rfl

section Short

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {s : SvmState}

theorem parseStrict2_short (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 2)
    (e : UInt64) (mem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∀ r t, Input.parseStrict2 ACC_MEM_LO e s ≠ .ok r t := by
  unfold Input.parseStrict2 Input.parse2
  simp only [bind_assoc]
  exact count_short (k := 2) hB short (by decide) mem _ _

theorem parseStrict3_short (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 3)
    (e : UInt64) (mem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∀ r t, Input.parseStrict3 ACC_MEM_LO e s ≠ .ok r t := by
  unfold Input.parseStrict3 Input.parse3
  simp only [bind_assoc]
  exact count_short (k := 3) hB short (by decide) mem _ _

theorem parseStrict4_short (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 4)
    (e : UInt64) (mem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∀ r t, Input.parseStrict4 ACC_MEM_LO e s ≠ .ok r t := by
  unfold Input.parseStrict4 Input.parse4
  simp only [bind_assoc]
  exact count_short (k := 4) hB short (by decide) mem _ _

theorem parseStrict7_short (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 7)
    (e : UInt64) (mem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∀ r t, Input.parseStrict7 ACC_MEM_LO e s ≠ .ok r t := by
  unfold Input.parseStrict7 Input.parse7
  simp only [bind_assoc]
  exact count_short (k := 7) hB short (by decide) mem _ _

theorem parsePrefixStrict_short {n : Nat} (hB : AgaveTxBounds c ms sg ix) (short : ms.length < n)
    (hn : n < 2 ^ 64) (e : UInt64) (mem : s.mem = (serializeTx c ms sg ix pid).mem) :
    ∀ r t, parsePrefixStrict n ACC_MEM_LO e s ≠ .ok r t := by
  unfold parsePrefixStrict
  exact count_short (k := n) hB short hn mem _ _

end Short

/-! ### 2. A duplicated key in the strict prefix -/

/-- Non-duplicate markers on the first `n` serialized accounts rule out a repeated prefix key. -/
theorem not_aliased_of_markers {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : n ≤ ms.length)
    (h : ∀ k < n, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) =
      ABI.nonDupMarker) : ¬ StrictInput.Aliased n ms := by
  intro hAl
  apply hAl
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.length_map, List.length_take] at hi hj
  have nd (k : Nat) (hk : k < n) : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false :=
    nonDup_of_marker_on_validInput hv (k := k) (by omega) (h k hk)
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
    (Nat.ne_of_lt hlt) (nd i (by omega)) (nd j (by omega))

/-- Peel one passed `requireNonDup` off a successful parse. -/
private theorem take_marker {α : Type} {p : AccountView} {e : UInt64} {f : Unit → SolanaM α} {s t : SvmState}
    {r : α} (h : (AccountView.requireNonDup p e >>= f) s = .ok r t) :
    s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨_, _, h0, h⟩ := (bind_ok_iff ..).mp h
  have m := (AccountView.requireNonDup_ok_iff _ e s _).mp h0
  exact ⟨m.1, m.2 ▸ h⟩

section Alias

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem parseStrict2_alias (hB : AgaveTxBounds c ms sg ix) (hLen : 2 ≤ ms.length)
    (hAl : StrictInput.Aliased 2 ms) (e : UInt64) :
    ∀ r t, Input.parseStrict2 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict2 at h
  rw [bind_ok (hv.parse2_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | k + 2, hk => absurd hk (by omega)) hAl

theorem parseStrict3_alias (hB : AgaveTxBounds c ms sg ix) (hLen : 3 ≤ ms.length)
    (hAl : StrictInput.Aliased 3 ms) (e : UInt64) :
    ∀ r t, Input.parseStrict3 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict3 at h
  rw [bind_ok (hv.parse3_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  obtain ⟨m2, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | k + 3, hk => absurd hk (by omega)) hAl

theorem parseStrict4_alias (hB : AgaveTxBounds c ms sg ix) (hLen : 4 ≤ ms.length)
    (hAl : StrictInput.Aliased 4 ms) (e : UInt64) :
    ∀ r t, Input.parseStrict4 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict4 at h
  rw [bind_ok (hv.parse4_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  obtain ⟨m2, h⟩ := take_marker h
  obtain ⟨m3, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | k + 4, hk => absurd hk (by omega)) hAl

end Alias

end Percolator.Audit
