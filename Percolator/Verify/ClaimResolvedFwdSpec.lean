import Percolator.Verify.ClaimResolvedDslSpec
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Verify.ClaimResolvedFwdSpec

Forward execution lemma for `Core.Impl.claimPayoutHandler` (Op 17 `IxOp.claimResolved`),
so constructive forward proofs (`PromiseCoreCranksFwd.lean`) can execute the `#128` DSL
handler in one line and obtain the post-payout `Ctx` + `findLegLoop` preservation via
`ClaimResolvedDslSpec.claimPayout_ctx`.
-/
namespace Percolator.Verify.ClaimResolvedFwdSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.ClaimResolvedDslSpec

private theorem req_ok {p : Bool} {e : UInt64} {s : SvmState} (hp : p = true) :
    SolanaM.require p e s = SvmStep.ok () s := by
  simp [SolanaM.require, hp, SolanaM.pure]

private theorem bind_eq {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β}
    {s s1 s2 : SvmState} (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) :
    (m >>= f) s = .ok b s2 :=
  (bind_ok_iff ..).mpr ⟨a, s1, h1, h2⟩

private abbrev mkProgSpec {ι : Type} (sz : UInt64) (mg : UInt32) (errT : UInt64) : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := sz
    tag      := some (0, mg)
    errTag   := errT }

private theorem progSpec_fwd {ι : Type} {l : Nat} (i : ι) (sz : UInt64) (mg : UInt32) (errT : UInt64)
    (cur : Query.Cursor ι) (s : SvmState)
    (hWr : s.readU8 (cur.slot i + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : readPubkey s (cur.slot i).ownerPtr = readPubkey s cur.pid)
    (hSz : s.readU64 (cur.slot i + ABI.accDataLenOffset) ≥ sz)
    (hMag : s.readU32 (cur.slot i).dataPtr = mg)
    (hSzPos : sz > 0 := by decide) :
    ((mkProgSpec sz mg errT).check (l := l) i).run cur s = .ok () s := by
  simp only [AccountSpec.check, hSzPos, ↓reduceIte, Bool.false_eq_true]
  have hUnf :
      ((Query.writable (l := l) i >>= fun b => Query.check b Err.invalidAccountData) >>= fun _ =>
       (Pure.pure () : Query ι l Unit) >>= fun _ =>
       (Query.same (l := l) (.owner i) .program >>= fun b => Query.check b Err.illegalOwner) >>= fun _ =>
       (Query.size (l := l) i >>= fun v => Query.check (v >= sz) Err.invalidAccountData) >>= fun _ =>
       (Pure.pure () : Query ι l Unit) >>= fun _ =>
       (Query.tag (l := l) i 0 >>= fun tg => Query.check (tg == mg) errT)).run cur s =
      (do
        let _ ← (do
          let b ← AccountView.isWritable (cur.slot i)
          SolanaM.require b Err.invalidAccountData)
        let _ ← SolanaM.pure ()
        let _ ← (do
          let eq ← pubkeyEq (cur.slot i).ownerPtr cur.pid
          SolanaM.require eq Err.illegalOwner)
        let _ ← (do
          let len ← AccountView.dataLen (cur.slot i)
          SolanaM.require (len >= sz) Err.invalidAccountData)
        let _ ← SolanaM.pure ()
        let tag ← loadU32 (cur.slot i).dataPtr 0
        SolanaM.require (tag == mg) errT) s := rfl
  rw [hUnf]
  have hIsWr : AccountView.isWritable (cur.slot i) s =
      .ok (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0) s := by
    simp [AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  refine bind_eq (bind_eq hIsWr (req_ok (by simpa [bne_iff_ne] using hWr))) ?_
  refine bind_eq rfl ?_
  refine bind_eq (bind_eq ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (req_ok (decide_eq_true hOwn))) ?_
  refine bind_eq (bind_eq (a := s.readU64 (cur.slot i + ABI.accDataLenOffset)) rfl
    (req_ok (decide_eq_true hSz))) ?_
  refine bind_eq rfl ?_
  refine bind_eq (a := s.readU32 ((cur.slot i).dataPtr + 0)) rfl ?_
  rw [UInt64.add_zero]
  exact req_ok (beq_iff_eq.mpr hMag)

private theorem distinct_fwd {ι : Type} {l : Nat} (err : UInt64) (i j : ι) (rest : List (ι × ι))
    (cur : Query.Cursor ι) (s : SvmState)
    (hNe : readPubkey s (cur.slot i).keyPtr ≠ readPubkey s (cur.slot j).keyPtr)
    (hRest : (checkDistinct (l := l) err rest).run cur s = .ok () s) :
    (checkDistinct (l := l) err ((i, j) :: rest)).run cur s = .ok () s := by
  have hUnf : (checkDistinct (l := l) err ((i, j) :: rest)).run cur s =
      (do
        let eq ← pubkeyEq (cur.slot i).keyPtr (cur.slot j).keyPtr
        SolanaM.require (!eq) err
        (checkDistinct (l := l) err rest).run cur) s := rfl
  rw [hUnf]
  refine bind_eq ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine bind_eq (req_ok ?_) hRest
  simp [hNe]

private theorem sub64_fwd {a b : UInt64} {s : SvmState} (h : b.toNat ≤ a.toNat) :
    (checkedSub64 a b) s = .ok (a - b) s := by
  unfold checkedSub64
  refine bind_eq (req_ok (decide_eq_true (UInt64.le_iff_toNat_le.mpr h))) rfl

private theorem add64_fwd {a b : UInt64} {s : SvmState} (h : a.toNat + b.toNat < 2 ^ 64) :
    (checkedAdd64 a b) s = .ok (a + b) s := by
  unfold checkedAdd64
  have hGe : a ≤ a + b := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
    omega)
  refine bind_eq (req_ok (decide_eq_true hGe)) rfl

private theorem qSize_fwd {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {q : UInt64 → Query ι l α} {r : α} {s : SvmState}
    (h : (q (s.readU64 (cur.slot i + ABI.accDataLenOffset))).run cur s = .ok r s) :
    (Query.size i >>= q).run cur s = .ok r s :=
  bind_eq (a := s.readU64 (cur.slot i + ABI.accDataLenOffset)) rfl h

private theorem qCheck_fwd {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {p : Bool} {e : UInt64} {q : Unit → Query ι l α} {r : α} {s : SvmState}
    (hp : p = true) (h : (q ()).run cur s = .ok r s) :
    (Query.check p e >>= q).run cur s = .ok r s :=
  bind_eq (req_ok hp) h

private theorem qSame_fwd {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {k1 k2 : Query.Key ι} {q : Bool → Query ι l α} {r : α} {s : SvmState}
    (h : (q (decide (readPubkey s (k1.ptr cur) = readPubkey s (k2.ptr cur)))).run cur s = .ok r s) :
    (Query.same k1 k2 >>= q).run cur s = .ok r s :=
  bind_eq ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩) h

private theorem qByte_fwd {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {off : UInt64} {q : UInt8 → Query ι l α} {r : α} {s : SvmState}
    (h : (q (s.readU8 ((cur.slot i).dataPtr + off))).run cur s = .ok r s) :
    (Query.byte i off >>= q).run cur s = .ok r s :=
  bind_eq (a := s.readU8 ((cur.slot i).dataPtr + off)) rfl h

private theorem qWord_fwd {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {off : UInt64} {q : UInt64 → Query ι l α} {r : α} {s : SvmState}
    (h : (q (s.readU64 ((cur.slot i).dataPtr + off))).run cur s = .ok r s) :
    (Query.word i off >>= q).run cur s = .ok r s :=
  bind_eq (a := s.readU64 ((cur.slot i).dataPtr + off)) rfl h

private theorem qPure_fwd {ι : Type} {l : Nat} {α β : Type} {cur : Query.Cursor ι}
    {v : α} {q : α → Query ι l β} {r : β} {s : SvmState}
    (h : (q v).run cur s = .ok r s) :
    (Query.pure v >>= q).run cur s = .ok r s :=
  bind_eq rfl h

private theorem wordStoresN_fwd_ex {k : Nat} (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (s : SvmState) :
    ∃ t, wordStoresN k ps fs DeclEvent.silent.emit s = .ok () t := by
  induction k generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ n ih =>
    dsimp only [wordStoresN]
    have hW : ∀ (p : Ptr) (ws : Contract.Words) (tail : SolanaM Unit) (st : SvmState),
        (∃ t, tail (Contract.writeWords p st ws) = .ok () t) → ∃ t, wordStores p ws tail st = .ok () t := by
      intro p ws tail st hT
      induction ws generalizing st with
      | nil => exact hT
      | cons w rest ihW =>
        dsimp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
        exact ihW (st.writeU64 (p + w.1) w.2) hT
    exact hW (ps 0) (fs 0) _ s (ih (fun i => ps i.succ) (fun i => fs i.succ) _)

/-- Forward execution of `Core.Impl.claimPayoutHandler`: given valid account preconditions,
    resolved status, flat matched leg `i`, payout arithmetic bounds, `PFrame`, and `StackRoom 8`,
    the handler succeeds and produces the exact post-payout `Ctx` + `findLegLoop` preservation. -/
theorem claimPayout_run_forward {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s : SvmState} {i : UInt64}
    (hIx : 1 ≤ ix.len.toNat)
    (hWrD : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hWrM : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hWrP : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (hOwnD : readPubkey s dex.ownerPtr = readPubkey s pid)
    (hOwnM : readPubkey s mkt.ownerPtr = readPubkey s pid)
    (hOwnP : readPubkey s pfl.ownerPtr = readPubkey s pid)
    (hSzD : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hSzM : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hSzP : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hMagD : (Dex.read s dex.dataPtr).magic = MAGIC_DEX)
    (hMagM : (Market.read s mkt.dataPtr).magic = MAGIC_MARKET)
    (hMagP : (PortfolioHeader.read s pfl.dataPtr).magic = MAGIC_PORTFOLIO)
    (hNe01 : readPubkey s dex.keyPtr ≠ readPubkey s mkt.keyPtr)
    (hNe02 : readPubkey s dex.keyPtr ≠ readPubkey s pfl.keyPtr)
    (hNe12 : readPubkey s mkt.keyPtr ≠ readPubkey s pfl.keyPtr)
    (hMD : (Market.read s mkt.dataPtr).dex = readPubkey s dex.keyPtr)
    (hPD : (PortfolioHeader.read s pfl.dataPtr).dex = readPubkey s dex.keyPtr)
    (hRes : (Market.read s mkt.dataPtr).status = STATUS_RESOLVED)
    (hi : i.toNat < 8)
    (hFind : findLegLoop pfl.dataPtr (Market.read s mkt.dataPtr).marketId 0 s = .ok i s)
    (hLM : (Leg.read s (legPtrAt pfl.dataPtr i)).market = readPubkey s mkt.keyPtr)
    (hSide : (Leg.read s (legPtrAt pfl.dataPtr i)).side = SIDE_FLAT)
    (hRaw : (Leg.read s (legPtrAt pfl.dataPtr i)).rawBasis = 0)
    (hPool : (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s (legPtrAt pfl.dataPtr i)).posPnl.toNat *
          (Market.read s mkt.dataPtr).resolvedNum.toNat / (Market.read s mkt.dataPtr).resolvedDen.toNat) ≤
        (Market.read s mkt.dataPtr).realizedPool.toNat)
    (hResD : (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s (legPtrAt pfl.dataPtr i)).posPnl.toNat *
          (Market.read s mkt.dataPtr).resolvedNum.toNat / (Market.read s mkt.dataPtr).resolvedDen.toNat) ≤
        (Dex.read s dex.dataPtr).totalResidual.toNat)
    (hCapP : (PortfolioHeader.read s pfl.dataPtr).capital.toNat +
        (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s (legPtrAt pfl.dataPtr i)).posPnl.toNat *
          (Market.read s mkt.dataPtr).resolvedNum.toNat / (Market.read s mkt.dataPtr).resolvedDen.toNat) < 2 ^ 64)
    (hCapD : (Dex.read s dex.dataPtr).totalCapital.toNat +
        (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s (legPtrAt pfl.dataPtr i)).posPnl.toNat *
          (Market.read s mkt.dataPtr).resolvedNum.toNat / (Market.read s mkt.dataPtr).resolvedDen.toNat) < 2 ^ 64)
    (hPnlT : (Leg.read s (legPtrAt pfl.dataPtr i)).posPnl.toNat ≤ (Market.read s mkt.dataPtr).totalPosPnl.toNat)
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (room : MathSpecs.StackRoom s 8) :
    let d0 := Dex.read s dex.dataPtr
    let m0 := Market.read s mkt.dataPtr
    let p0 := PortfolioHeader.read s pfl.dataPtr
    let lp := legPtrAt pfl.dataPtr i
    let l0 := Leg.read s lp
    ∃ (pay : UInt64) (sMid : SvmState),
      claimPayoutHandler.run (SolanaM.pure 0) ⟨slot3 dex mkt pfl, ix, pid⟩ s = .ok () sMid ∧
      pay.toNat = (if m0.resolvedDen = 0 then 0 else l0.posPnl.toNat * m0.resolvedNum.toNat / m0.resolvedDen.toNat) ∧
      Ctx s sMid dex.dataPtr mkt.dataPtr pfl.dataPtr lp
        { d0 with totalCapital := d0.totalCapital + pay, totalResidual := d0.totalResidual - pay }
        { m0 with totalPosPnl := m0.totalPosPnl - l0.posPnl, realizedPool := m0.realizedPool - pay }
        { p0 with capital := p0.capital + pay }
        { l0 with posPnl := 0 } ∧
      findLegLoop pfl.dataPtr m0.marketId 0 sMid = .ok i sMid := by
  let cur : Query.Cursor (Fin 3) := ⟨slot3 dex mkt pfl, ix, pid⟩
  have hSp : (checkSpecs (l := 1) claimPayoutHandler.specs).run cur s = .ok () s := by
    have hU : (checkSpecs (l := 1) claimPayoutHandler.specs).run cur s =
        (do
          let _ ← (dexSpec.check (l := 1) 0).run cur
          let _ ← (marketSpec.check (l := 1) 1).run cur
          let _ ← (portfolioSpec.check (l := 1) 2).run cur
          SolanaM.pure ()) s := rfl
    rw [hU]
    refine bind_eq (progSpec_fwd (l := 1) 0 Dex.size MAGIC_DEX PErr.invalidMagic cur s hWrD hOwnD
      (hSzD ▸ UInt64.le_refl _) (by simpa [cur, slot3, Dex.read] using hMagD)) ?_
    refine bind_eq (progSpec_fwd (l := 1) 1 Market.size MAGIC_MARKET PErr.invalidMagic cur s hWrM hOwnM
      (hSzM ▸ UInt64.le_refl _) (by simpa [cur, slot3, Market.read] using hMagM)) ?_
    refine bind_eq (progSpec_fwd (l := 1) 2 PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic cur s hWrP hOwnP
      (hSzP ▸ UInt64.le_refl _) (by simpa [cur, slot3, PortfolioHeader.read] using hMagP)) rfl
  have hDist : (checkDistinct (l := 1) claimPayoutHandler.errAlias claimPayoutHandler.distinct).run cur s =
      .ok () s :=
    distinct_fwd _ 0 1 _ cur s hNe01 (distinct_fwd _ 0 2 _ cur s hNe02 (distinct_fwd _ 1 2 [] cur s hNe12 rfl))
  let lp := legPtrAt pfl.dataPtr i
  have hLegP : ∀ off : UInt64, pfl.dataPtr + (i * Leg.size + (PflOff.headerSize + off)) = lp + off :=
    fun off => leg_ptr_eq' pfl.dataPtr i off
  have hRd : claimPayoutHandler.read.run cur s = .ok
      ((i * Leg.size, (Leg.read s lp).posPnl, (Market.read s mkt.dataPtr).resolvedNum,
        (Market.read s mkt.dataPtr).resolvedDen),
       ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
        (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
        (PortfolioHeader.read s pfl.dataPtr).capital)) s := by
    dsimp only [claimPayoutHandler]
    apply qSize_fwd
    apply qCheck_fwd (beq_iff_eq.mpr hSzD)
    apply qSize_fwd
    apply qCheck_fwd (beq_iff_eq.mpr hSzM)
    apply qSize_fwd
    apply qCheck_fwd (beq_iff_eq.mpr hSzP)
    apply qSame_fwd
    apply qCheck_fwd (decide_eq_true (by simpa [cur, slot3, Query.Key.ptr, Market.read] using hMD))
    apply qSame_fwd
    apply qCheck_fwd (decide_eq_true (by simpa [cur, slot3, Query.Key.ptr, PortfolioHeader.read] using hPD))
    apply qByte_fwd
    apply qCheck_fwd (beq_iff_eq.mpr (by simpa [cur, slot3, Market.read] using hRes))
    apply qWord_fwd
    refine bind_eq ((findLegIdx3_run_iff _ cur s i s).mpr ⟨rfl, hi, by simpa [cur, slot3, Market.read] using hFind⟩) ?_
    apply qSame_fwd
    apply qCheck_fwd (decide_eq_true (by simpa [cur, slot3, Query.Key.ptr, Leg.read, lp, hLegP] using hLM))
    apply qByte_fwd
    apply qCheck_fwd (beq_iff_eq.mpr (by simpa [cur, slot3, Leg.read, lp, hLegP] using hSide))
    apply qWord_fwd
    apply qCheck_fwd (beq_iff_eq.mpr (by simpa [cur, slot3, Leg.read, lp, hLegP] using hRaw))
    apply qWord_fwd
    apply qWord_fwd
    apply qWord_fwd
    apply qPure_fwd
    apply qWord_fwd
    apply qWord_fwd
    apply qWord_fwd
    apply qWord_fwd
    apply qWord_fwd
    apply qPure_fwd
    simp only [cur, slot3, Fin.val_zero, Fin.val_one, Fin.val_two, Query.pure, Pure.pure,
      SolanaM.pure, Leg.read, Market.read, Dex.read, PortfolioHeader.read, lp, hLegP]
  have hPayEx : ∃ pay sPay,
      (if ((Market.read s mkt.dataPtr).resolvedDen == 0 ||
            (Leg.read s lp).posPnl == 0) = true then SolanaM.pure (0 : UInt64)
       else mulDiv64 (Leg.read s lp).posPnl (Market.read s mkt.dataPtr).resolvedNum
         (Market.read s mkt.dataPtr).resolvedDen) s = .ok pay sPay ∧
      pay.toNat = (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s lp).posPnl.toNat * (Market.read s mkt.dataPtr).resolvedNum.toNat /
          (Market.read s mkt.dataPtr).resolvedDen.toNat) := by
    by_cases hZ : ((Market.read s mkt.dataPtr).resolvedDen == 0 || (Leg.read s lp).posPnl == 0) = true
    · rw [ite_eq_left hZ]
      refine ⟨0, s, rfl, ?_⟩
      rcases (Bool.or_eq_true ..).mp hZ with h0 | h0
      · simp [beq_iff_eq.mp h0]
      · simp [beq_iff_eq.mp h0]
    · rw [ite_eq_right hZ]
      have hDenNe : (Market.read s mkt.dataPtr).resolvedDen ≠ 0 := fun h0 => hZ (by simp [h0])
      have hPool' : (Leg.read s lp).posPnl.toNat * (Market.read s mkt.dataPtr).resolvedNum.toNat /
          (Market.read s mkt.dataPtr).resolvedDen.toNat < 2 ^ 64 := by
        have hLt := (Market.read s mkt.dataPtr).realizedPool.toNat_lt
        rw [ite_eq_right hDenNe] at hPool
        dsimp only [lp]
        omega
      obtain ⟨pay, sPay, hMul, hp, -⟩ :=
        MathSpecs.mulDiv64_succeeds_full (Leg.read s lp).posPnl (Market.read s mkt.dataPtr).resolvedNum
          (Market.read s mkt.dataPtr).resolvedDen s hDenNe hPool' room
      exact ⟨pay, sPay, hMul, by
        rw [ite_eq_right hDenNe]
        exact hp⟩
  obtain ⟨pay, sPay, hPay, hPayNat⟩ := hPayEx
  have hComp : (claimCompute
      ((i * Leg.size, (Leg.read s lp).posPnl, (Market.read s mkt.dataPtr).resolvedNum,
        (Market.read s mkt.dataPtr).resolvedDen),
       ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
        (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
        (PortfolioHeader.read s pfl.dataPtr).capital)) 0).run s =
      .ok ((Market.read s mkt.dataPtr).realizedPool - pay,
           (Dex.read s dex.dataPtr).totalResidual - pay,
           (PortfolioHeader.read s pfl.dataPtr).capital + pay,
           (Dex.read s dex.dataPtr).totalCapital + pay,
           (Market.read s mkt.dataPtr).totalPosPnl - (Leg.read s lp).posPnl) sPay := by
    have hU : (claimCompute
        ((i * Leg.size, (Leg.read s lp).posPnl, (Market.read s mkt.dataPtr).resolvedNum,
          (Market.read s mkt.dataPtr).resolvedDen),
         ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
          (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
          (PortfolioHeader.read s pfl.dataPtr).capital)) 0).run s =
        ((if ((Market.read s mkt.dataPtr).resolvedDen == 0 ||
              (Leg.read s lp).posPnl == 0) = true then SolanaM.pure (0 : UInt64)
          else mulDiv64 (Leg.read s lp).posPnl (Market.read s mkt.dataPtr).resolvedNum
            (Market.read s mkt.dataPtr).resolvedDen) >>= fun pay => do
          let rPool' ← checkedSub64 (Market.read s mkt.dataPtr).realizedPool pay
          let dRes' ← checkedSub64 (Dex.read s dex.dataPtr).totalResidual pay
          let pCap' ← checkedAdd64 (PortfolioHeader.read s pfl.dataPtr).capital pay
          let dCap' ← checkedAdd64 (Dex.read s dex.dataPtr).totalCapital pay
          let totPnl' ← checkedSub64 (Market.read s mkt.dataPtr).totalPosPnl (Leg.read s lp).posPnl
          SolanaM.pure (rPool', dRes', pCap', dCap', totPnl')) s := rfl
    rw [hU]
    refine bind_eq hPay ?_
    refine bind_eq (sub64_fwd (hPayNat ▸ hPool)) ?_
    refine bind_eq (sub64_fwd (hPayNat ▸ hResD)) ?_
    refine bind_eq (add64_fwd (hPayNat ▸ hCapP)) ?_
    refine bind_eq (add64_fwd (hPayNat ▸ hCapD)) ?_
    refine bind_eq (sub64_fwd hPnlT) rfl
  obtain ⟨sMid, hWr⟩ := wordStoresN_fwd_ex
    (fun j => (slot3 dex mkt pfl (id j)).dataPtr)
    (fun j => (claimPayoutHandler.fields j
      ((i * Leg.size, (Leg.read s lp).posPnl, (Market.read s mkt.dataPtr).resolvedNum,
        (Market.read s mkt.dataPtr).resolvedDen),
       ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
        (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
        (PortfolioHeader.read s pfl.dataPtr).capital)) 0
      ((Market.read s mkt.dataPtr).realizedPool - pay,
       (Dex.read s dex.dataPtr).totalResidual - pay,
       (PortfolioHeader.read s pfl.dataPtr).capital + pay,
       (Dex.read s dex.dataPtr).totalCapital + pay,
       (Market.read s mkt.dataPtr).totalPosPnl - (Leg.read s lp).posPnl)).words) sPay
  have hRun : claimPayoutHandler.run (SolanaM.pure 0) cur s = .ok () sMid := by
    have hU : claimPayoutHandler.run (SolanaM.pure 0) cur s =
        (do
          SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
          let a ← (guardedRead claimPayoutHandler.specs claimPayoutHandler.errAlias
            claimPayoutHandler.distinct claimPayoutHandler.read).run cur
          let slot ← SolanaM.pure (0 : UInt64)
          let b ← (claimCompute a slot).run
          wordStoresN 3 (fun j => (slot3 dex mkt pfl (id j)).dataPtr)
            (fun j => (claimPayoutHandler.fields j a slot b).words) DeclEvent.silent.emit) s := rfl
    rw [hU]
    refine bind_eq (req_ok (decide_eq_true (UInt64.le_iff_toNat_le.mpr hIx))) ?_
    have hGRd : (guardedRead claimPayoutHandler.specs claimPayoutHandler.errAlias
        claimPayoutHandler.distinct claimPayoutHandler.read).run cur s = .ok _ s :=
      bind_eq hSp (bind_eq hDist hRd)
    refine bind_eq hGRd ?_
    refine bind_eq rfl ?_
    refine bind_eq hComp hWr
  obtain ⟨i', pay', _, hFind', hPay', -, -, -, -, -, cMid, hFind2⟩ := claimPayout_ctx hRun pf room
  have hIEq : i' = i := (SvmStep.ok.inj (hFind'.symm.trans hFind)).1
  subst hIEq
  exact ⟨pay', sMid, hRun, hPay', cMid, hFind2⟩

end Percolator.Verify.ClaimResolvedFwdSpec

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClaimResolvedFwdSpec."
