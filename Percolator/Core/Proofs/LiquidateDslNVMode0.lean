import Percolator.Core.Proofs.LiquidateDslNVFix

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps

/-! ### Shared Non-Vacuity Step & Leg-Readback Combinators -/

theorem legAt_eq_read_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) {i : Fin k} (hnd : b.nonDup i = true)
    (hVp : SpanValid (b.dataPtr i.val) PflOff.size)
    (hSz : (b.acct i).data.size = PflOff.size.toNat) {j : Nat} (hj : j < 8) :
    legAt (b.acct i).data j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : codec.size.toNat = 104 := by decide
  have hEnd : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := hVp.2
  have hPtrEq : legPtrAt (b.dataPtr i.val) (UInt64.ofNat j) = b.dataPtr i.val + UInt64.ofNat (144 + j * 104) := by
    have hjN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      omega)
    change b.dataPtr i.val + (144 : UInt64) + UInt64.ofNat j * (104 : UInt64) =
      b.dataPtr i.val + UInt64.ofNat (144 + j * 104)
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
      rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by
        change j * 104 < 2 ^ 64
        omega)]
    rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by
      change 144 + j * 104 < 2 ^ 64
      omega), UInt64.toNat_ofNat_of_lt' (by
      change 144 + j * 104 < 2 ^ 64
      omega)]
  have hPtr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104) (by omega)
  change Leg.readBytes (sliceBytes (b.acct i).data (144 + j * 104) Leg.size.toNat) =
    Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))
  rw [hPtrEq]
  have hLegSpan : SpanValid (b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) codec.size := by
    refine ⟨?_, ?_⟩
    · rw [hPtr]
      have := hVp.1
      omega
    · rw [hPtr]
      omega
  apply codec.readBytes_eq hLegSpan
  intro m hm
  have hIdx : 144 + j * 104 + m < (b.acct i).data.size := by omega
  have hB := (serializeTx_slot_readU8 c ms sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) (144 + j * 104 + m) hIdx).symm
  rw [byteArrayRead_sliceBytes _ _ _ _ hm]
  change byteArrayRead (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data
    (144 + j * 104 + m) = _
  rw [hB]
  change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (144 + j * 104 + m)) = _
  congr 1
  apply UInt64.toNat_inj.mp
  have hK := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) (k := m) (by omega)
  have hAll := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104 + m) (by omega)
  omega

theorem legAt0_rawBasis_eq (d : ByteArray) : (legAt d 0).rawBasis = byteArrayReadU64 d 192 := by
  change byteArrayReadU64 (sliceBytes d 144 104) 48 = byteArrayReadU64 d 192
  unfold byteArrayReadU64 byteArrayReadU32
  have hb (k : Nat) (hk : k < 104) :
      byteArrayRead (sliceBytes d 144 104) k = byteArrayRead d (144 + k) :=
    byteArrayRead_sliceBytes d 144 104 k hk
  simp only [Nat.reduceAdd, hb 48 (by decide), hb 49 (by decide), hb 50 (by decide), hb 51 (by decide),
    hb 52 (by decide), hb 53 (by decide), hb 54 (by decide), hb 55 (by decide)]

theorem step_ok {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {a : α} {b : β}
    {s s1 s2 : SvmState} (h1 : m s = .ok a s1) (h2 : k a s1 = .ok b s2) :
    (m >>= k) s = .ok b s2 := by
  rw [bind_ok h1]
  exact h2

theorem if_true_ok {α : Type} {c : Bool} {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hc : c = true) (ht : t s = .ok a s') : (if c = true then t else e) s = .ok a s' := by
  rw [hc]
  exact ht

theorem if_pos_ok {α : Type} {p : Prop} [Decidable p] {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hp : p) (ht : t s = .ok a s') : (if p then t else e) s = .ok a s' := by
  cases ‹Decidable p› with
  | isTrue _ => exact ht
  | isFalse h => exact absurd hp h

theorem if_neg_ok {α : Type} {p : Prop} [Decidable p] {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hp : ¬ p) (he : e s = .ok a s') : (if p then t else e) s = .ok a s' := by
  cases ‹Decidable p› with
  | isTrue h => exact absurd h hp
  | isFalse _ => exact he

theorem route_op12 (s : SvmState) :
    Percolator.Verify.TypedChainComposition.route IxOp.liquidate ACC_MEM_LO s =
      handleLiquidateDsl ACC_MEM_LO s := rfl

end Percolator.Core.Proofs
