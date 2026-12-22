import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.WindDown
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.RefineWindDown
import LeanSVM.Verify.ConstructiveExitAuto

/-!
# Percolator.Core.Proofs.SimpleOpsDsl

Kernel-pure `#128` DSL safety, boundedness, and direct `Contract.Outcome` refinement proofs
for real compiled `Percolator.Core.dispatch` on Ops 5 (`initPortfolioHandler`), 16
(`resolveMarketHandler`), and 19 (`closeAccountHandler`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.DslBranch LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)

/-! ### 1. Word-List & Zero-Writes Fit Helpers -/

theorem zeroWordList_fits {sz : Nat} : ∀ (n : Nat) (off : UInt64),
    off.toNat + n * 8 ≤ sz → sz < 2 ^ 64 → Contract.Fits sz (zeroWordList n off)
  | 0, _, _, _, _, hm => nomatch hm
  | n + 1, off, hFit, hSz, f, hm => by
    simp only [zeroWordList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · dsimp only
      omega
    · have hOff : (off + 8).toNat = off.toNat + 8 := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      exact zeroWordList_fits n (off + 8) (by omega) hSz f hm

theorem zeroWrites_fits {sz n : Nat} {hn : n < UInt64.size} {next : LeanSVM.Writes}
    (hZero : n * 8 ≤ sz) (hSz : sz < 2 ^ 64) (hNext : Contract.Fits sz next.words) :
    Contract.Fits sz (zeroWrites n hn next).words := by
  intro f hf
  simp only [zeroWrites, List.mem_append] at hf
  rcases hf with hf | hf
  · exact zeroWordList_fits n 0 (by simpa using hZero) hSz f hf
  · exact hNext f hf

private theorem checkLegsFlatQuery_bounded {ι : Type} {l : Nat} {i : ι} {x : Inputs ι}
    (hSz : PflOff.size.toNat ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    ∀ n : Nat, n ≤ 8 → (checkLegsFlatQuery (l := l) i n).bounded x
  | 0, _ => trivial
  | n + 1, hn => by
    have hU : UInt64.size = 2 ^ 64 := rfl
    have hFits : ∀ off : UInt64, off.toNat + 1 ≤ 104 →
        Query.Fits x i (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off) 1 := by
      intro off ho
      have hMul : (UInt64.ofNat n * Leg.size).toNat = n * 104 := by
        have h104 : Leg.size.toNat = 104 := rfl
        rw [UInt64.toNat_mul, h104, UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      have hBase : (PortfolioHeader.size + UInt64.ofNat n * Leg.size).toNat = 144 + n * 104 := by
        have h144 : PortfolioHeader.size.toNat = 144 := rfl
        rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by omega)]
      have hAdd : (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat = 144 + n * 104 + off.toNat := by
        rw [UInt64.toNat_add, hBase, Nat.mod_eq_of_lt (by omega)]
      have hPfl : PflOff.size.toNat = 976 := rfl
      change (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat + 1 ≤
        (UInt64.ofNat (x.acct i).data.size).toNat
      rw [hAdd]
      omega
    refine ⟨hFits Leg.activeOff (by decide), fun _ _ => ⟨hFits Leg.sideOff (by decide), fun _ _ =>
      ⟨trivial, fun _ _ => checkLegsFlatQuery_bounded hSz n (by omega)⟩⟩⟩

private theorem readFieldKey_bounded {ι : Type} {l : Nat} {i : ι} {x : Inputs ι} {off : UInt64}
    (h0 : Query.Fits x i off 8) (h1 : Query.Fits x i (off + 8) 8)
    (h2 : Query.Fits x i (off + 16) 8) (h3 : Query.Fits x i (off + 24) 8) :
    (readFieldKey (l := l) i off).bounded x :=
  ⟨h0, fun _ _ => ⟨h1, fun _ _ => ⟨h2, fun _ _ => ⟨h3, fun _ _ => trivial⟩⟩⟩⟩

/-! ### 2. Op 5 (`initPortfolioHandler`) Bounded, Safe & `RefinesEv` -/

theorem initPortfolio_bounded : initPortfolioHandler.toUpdateEv.Bounded :=
  initPortfolioHandler.bounded
    (fun p hp => by
      simp only [initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩)

theorem initPortfolio_safe : initPortfolioHandler.toUpdateEv.Safe :=
  initPortfolioHandler.safe (specT := freshPflSpec) (by simp [initPortfolioHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => zeroWrites_fits (hn := by decide) (by decide) (by decide) fun f hf => by
      simp only [putPubkey, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        decide)

theorem initPortfolio_refines_dispatch : RefinesEv IxOp.initPortfolio initPortfolioHandler := by
  intro c pid ms sg ix hLen _ S hIx hOp
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (initPortfolioHandler.toUpdateEv.verifySlots initPortfolio_safe initPortfolio_bounded S.slots
      (prefixIndex 3 hLen) (fun j => S.nonDup _) STACK_MEM_HI 0 (fwd_pure _ 0) ?_).valid
  have hUnp := TxForward.fwd_unpack3 S.slots PErr.aliasedAccounts hLen (fun j _ => S.nonDup j)
  refine (dispatch_route S hIx).trans ((congrArg (route · ACC_MEM_LO S.slots.sPre) hOp).trans ?_)
  change Core.SimpleOps.handleInitPortfolio ACC_MEM_LO S.slots.sPre = _
  unfold Core.SimpleOps.handleInitPortfolio
  rw [CheckedDispatch.bind_ok hUnp.run]
  dsimp only
  refine (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) S.slots.sPre).trans ?_
  have hCur : (⟨slot3 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2),
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 3)) =
      Query.slotCursor S.slots (prefixIndex 3 hLen) := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  rw [hCur]
  rfl

/-! ### 3. Op 16 (`resolveMarketHandler`) Bounded, Safe & `RefinesNEv` -/

theorem resolveMarket_bounded : resolveMarketHandler.toUpdateNEv.Bounded :=
  resolveMarketHandler.bounded
    (fun p hp => by
      simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hD := hSat (0, simpleDexSpec true) (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      have hM := hSat (1, marketSpec) (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hM.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨readFieldKey_bounded (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
          trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem resolveMarket_safe : resolveMarketHandler.toUpdateNEv.Safe :=
  resolveMarketHandler.safe (tSpecs := fun i => match i.val with | 0 => simpleDexSpec true | _ => marketSpec)
    (fun i j hij => by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (by simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij)
    (fun i => by match i with | ⟨0, _⟩ => simp [resolveMarketHandler, VerifiedHandlerNEv.mk2]
                              | ⟨1, _⟩ => simp [resolveMarketHandler, VerifiedHandlerNEv.mk2])
    (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    (fun _ _ _ _ _ _ _ _ _ i f hf => by
      match i with
      | ⟨0, _⟩ =>
        simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, LeanSVM.Writes.put, LeanSVM.Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        all_goals
          dsimp only
          decide
      | ⟨1, _⟩ =>
        simp only [resolveMarketHandler, VerifiedHandlerNEv.mk2, LeanSVM.Writes.put, LeanSVM.Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          dsimp only
          decide)

theorem resolveMarket_refines_dispatch : RefinesNEv IxOp.resolveMarket resolveMarketHandler := by
  intro c pid ms sg ix hLen _ S hIx hOp
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (resolveMarketHandler.toUpdateNEv.verifySlots resolveMarket_safe resolveMarket_bounded S.slots
      (prefixIndex 2 hLen) (fun j => S.nonDup _) STACK_MEM_HI 0 (fwd_pure _ 0) ?_).valid
  have hUnp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen (fun j _ => S.nonDup j)
  refine (dispatch_route S hIx).trans ((congrArg (route · ACC_MEM_LO S.slots.sPre) hOp).trans ?_)
  change Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre = _
  unfold Core.SimpleOps.handleResolveMarket
  rw [CheckedDispatch.bind_ok hUnp.run]
  dsimp only
  refine (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) S.slots.sPre).trans ?_
  have hCur : (⟨slot2 (S.slots.slotPtr 0) (S.slots.slotPtr 1),
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 2)) =
      Query.slotCursor S.slots (prefixIndex 2 hLen) := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hCur]
  rfl

/-! ### 4. Op 19 (`closeAccountHandler`) Bounded, Safe & `RefinesModel` -/

theorem closeAccount_bounded : closeAccountHandler.Bounded :=
  closeAccountHandler.bounded
    (fun p hp => by
      simp only [closeAccountHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 := hSat (0, { writable := true, owner := .program, minSize := Market.size })
        (by simp [closeAccountHandler])
      simp only [closeAccountHandler]
      refine ⟨trivial, fun dlen hdlen => ⟨trivial, fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun magic _ => ?_⟩⟩⟩
      dsimp only [Impl.condQuery]
      by_cases hP : (magic == MAGIC_PORTFOLIO) = true
      · simp only [hP, ↓reduceIte]
        refine ⟨trivial, fun _ hSzEq => ?_⟩
        have hPflSz : PflOff.size.toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat := by
          have hd : dlen = UInt64.ofNat (x.acct 0).data.size := by
            simpa [Query.size] using hdlen.symm
          have heq : (dlen == PflOff.size) = true := by
            simp only [Query.check] at hSzEq
            split at hSzEq
            · assumption
            · cases hSzEq
          have hVal := beq_iff_eq.mp heq
          rw [hd] at hVal
          exact Nat.le_of_eq (congrArg UInt64.toNat hVal).symm
        have hFitP : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ PflOff.size.toNat → Query.Fits x 0 off w :=
          fun _ _ h => Nat.le_trans h hPflSz
        refine ⟨⟨hFitP PortfolioHeader.ownerOff 32 (by decide), trivial⟩, fun _ _ =>
          ⟨trivial, fun _ _ => ⟨hFitP PortfolioHeader.capitalOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalLockedMmOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalMmOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalImOff 8 (by decide), fun _ _ =>
          ⟨trivial, fun _ _ => ⟨checkLegsFlatQuery_bounded hPflSz maxLegsNat (by decide),
            fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        by_cases hM : (magic == MAGIC_MARKET) = true
        · simp only [hM, ↓reduceIte]
          refine ⟨trivial, fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · simp only [hM, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, fun _ _ => trivial⟩)

private theorem closeAccount_read_pfl_size {x : Inputs (Fin 3)}
    (hReadOk : closeAccountHandler.read.eval x = .ok true) :
    PflOff.size.toNat ≤ (x.acct 0).data.size := by
  have hMod := Nat.mod_le (x.acct 0).data.size UInt64.size
  unfold closeAccountHandler at hReadOk
  dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.tag, Impl.condQuery,
    Pure.pure, Query.pure, Except.bind] at hReadOk
  by_cases hSz : (UInt64.ofNat (x.acct 0).data.size == PflOff.size ||
      UInt64.ofNat (x.acct 0).data.size == Market.size) = true
  · simp only [hSz, ↓reduceIte] at hReadOk
    by_cases hP : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_PORTFOLIO) = true
    · simp only [hP, ↓reduceIte] at hReadOk
      by_cases hEqP : (UInt64.ofNat (x.acct 0).data.size == PflOff.size) = true
      · have hN := congrArg UInt64.toNat (beq_iff_eq.mp hEqP)
        rw [UInt64.toNat_ofNat'] at hN
        omega
      · simp only [hEqP, Bool.false_eq_true, ↓reduceIte] at hReadOk
        cases hReadOk
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hReadOk
      by_cases hM : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_MARKET) = true
      · simp only [hM, ↓reduceIte, Query.byte, Query.word] at hReadOk
        split at hReadOk
        · cases hReadOk
        · split at hReadOk
          · cases hReadOk
          · split at hReadOk
            · cases hReadOk
            · cases hReadOk
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hReadOk
        cases hReadOk
  · simp only [hSz, Bool.false_eq_true, ↓reduceIte] at hReadOk
    cases hReadOk

theorem closeAccount_safe : closeAccountHandler.Safe := by
  intro x slot fs hOk
  obtain ⟨hIx, _, isPfl, hFull, _, _, rfl⟩ := (Query.Close.eval_ok ..).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ :=
    (guardedRead_eval_ok_iff _ _ _ _ x isPfl).mp hFull
  have hSat0 := hSatAll (0, { writable := true, owner := .program, minSize := Market.size })
    (by simp [closeAccountHandler])
  have hSat2 := hSatAll (2, { writable := true })
    (by simp [closeAccountHandler])
  refine ⟨hDistAll (0, 2) (by simp [closeAccountHandler]),
    hSat0.writable rfl, hSat2.writable rfl, by
      change (x.acct 0).owner = x.pid
      simpa using hSat0.owner, ?_⟩
  intro f hf
  change f ∈ (condWrites isPfl
    (zeroWrites (PflOff.size.toNat / 8) (by decide)
      (Writes.nil.put PortfolioHeader.magicOff MAGIC_CLOSED.toUInt64))
    (zeroWrites (Market.size.toNat / 8) (by decide)
      (Writes.nil.put PortfolioHeader.magicOff MAGIC_CLOSED.toUInt64))).words at hf
  cases isPfl with
  | false =>
    exact hSat0.fitsWords (zeroWrites_fits (sz := Market.size.toNat) (hn := by decide)
      (by decide) (by decide) fun g hg => by
        simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hg
        rcases hg with rfl
        decide) f hf
  | true =>
    have hP := closeAccount_read_pfl_size hReadOk
    exact Nat.le_trans (zeroWrites_fits (sz := PflOff.size.toNat) (hn := by decide)
      (by decide) (by decide) (fun g hg => by
        simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hg
        rcases hg with rfl
        decide) f hf) hP

private theorem closeAccountAccs_unpack_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length) :
    Core.SimpleOps.CloseAccountAccs.unpack ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
  have hp := TxForward.fwd_parse3 S.slots hLen
  have hNd : ∀ (j : Fin ms.length), rawLoadU8 (S.slots.slotPtr j.val) S.slots.sPre =
      .ok ABI.nonDupMarker S.slots.sPre := fun j => by
    have hi := S.slots.slot_info (S.nonDup j)
    exact (fwd_rawLoadU8 (S.slots.slotPtr j.val) S.slots.sPre).run.trans
      (congrArg (fun v => SvmStep.ok v S.slots.sPre) hi.2.2.1)
  unfold Core.SimpleOps.CloseAccountAccs.unpack
  rw [CheckedDispatch.bind_ok hp.run]
  dsimp only [requireNonDup, AccountView.requireNonDup, AccountView.resolveDup]
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
    hNd ⟨0, by omega⟩, hNd ⟨1, by omega⟩, hNd ⟨2, by omega⟩, BEq.rfl, ↓reduceIte]

theorem closeAccount_refines_dispatch : RefinesModel IxOp.closeAccount closeAccountHandler.model := by
  intro c pid ms sg ix hLen _ S hIx hOp
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (closeAccountHandler.verify_close_silent closeAccount_safe closeAccount_bounded S.slots
      (prefixIndex 3 hLen) (fun j => S.nonDup _) STACK_MEM_HI 0 (fwd_pure _ 0) ?_)
  have hUnp := closeAccountAccs_unpack_fwd S hLen
  refine (dispatch_route S hIx).trans ((congrArg (route · ACC_MEM_LO S.slots.sPre) hOp).trans ?_)
  change Core.SimpleOps.handleCloseAccount ACC_MEM_LO S.slots.sPre = _
  unfold Core.SimpleOps.handleCloseAccount
  rw [CheckedDispatch.bind_ok hUnp]
  dsimp only
  refine (congrFun (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _) S.slots.sPre).trans ?_
  have hCur : (⟨slot3 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2),
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 3)) =
      Query.slotCursor S.slots (prefixIndex 3 hLen) := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  rw [hCur]
  rfl

private theorem checkLegsFlatQuery_eval_ok {ι : Type} {l : Nat} {i : ι} {x : Query.Inputs ι} :
    ∀ (n : Nat), (checkLegsFlatQuery (l := l) i n).eval x = .ok () →
      ∀ j < n,
        byteArrayRead (x.acct i).data (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 0 ∧
        byteArrayRead (x.acct i).data (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat =
          SIDE_FLAT := by
  intro n hOk
  induction n with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    unfold checkLegsFlatQuery at hOk
    dsimp only [Bind.bind, Query.bind, Query.byte, Query.check, Except.bind] at hOk
    by_cases hC : (byteArrayRead (x.acct i).data
        (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.activeOff).toNat == 0 &&
        byteArrayRead (x.acct i).data
          (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.sideOff).toNat == SIDE_FLAT) = true
    · rw [ite_eq_left hC] at hOk
      dsimp only [Except.bind] at hOk
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        exact hC
      · exact ih hOk j (by omega)
    · rw [ite_eq_right hC] at hOk
      cases hOk

theorem closeAccount_read_guards (x : Query.Inputs (Fin 3)) (rv : Bool)
    (hRd : closeAccountHandler.toCloseModel.read.eval x = .ok rv) :
    let d := (x.acct 0).data
    ((byteArrayReadU32 d PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO ∧
        byteArrayReadPubkey d PortfolioHeader.ownerOff.toNat = x.key 1 ∧
        byteArrayReadU64 d PortfolioHeader.capitalOff.toNat = 0 ∧
        byteArrayReadU64 d PortfolioHeader.totalLockedMmOff.toNat = 0 ∧
        byteArrayReadU64 d PortfolioHeader.totalMmOff.toNat = 0 ∧
        byteArrayReadU64 d PortfolioHeader.totalImOff.toNat = 0 ∧
        ∀ j < 8,
          byteArrayRead d (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat = 0 ∧
          byteArrayRead d (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat = SIDE_FLAT) ∨
      (byteArrayReadU32 d Market.magicOff.toNat = MAGIC_MARKET ∧
        byteArrayRead d Market.statusOff.toNat = STATUS_RESOLVED ∧
        byteArrayReadU64 d Market.oiLongOff.toNat = 0 ∧
        byteArrayReadU64 d Market.oiShortOff.toNat = 0 ∧
        byteArrayReadU64 d Market.rawBasisLongOff.toNat = 0 ∧
        byteArrayReadU64 d Market.rawBasisShortOff.toNat = 0 ∧
        byteArrayReadU64 d Market.insuranceOff.toNat = 0 ∧
        byteArrayReadU64 d Market.insFrontedOff.toNat = 0 ∧
        byteArrayReadU64 d Market.bufferOff.toNat = 0 ∧
        byteArrayReadU64 d Market.realizedPoolOff.toNat = 0 ∧
        byteArrayReadU64 d Market.rewardAccruedOff.toNat = 0 ∧
        byteArrayReadU64 d Market.activeLegsOff.toNat = 0 ∧
        byteArrayReadU64 d Market.totalPosPnlOff.toNat = 0)) := by
  obtain ⟨_, _, hReadOk⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp hRd
  have hEx : ∀ {β : Type} {c : Bool} {e : UInt64} {k : Unit → Except UInt64 β} {r : β},
      Except.bind (if c = true then Except.ok () else Except.error e) k = .ok r → c = true ∧ k () = .ok r := by
    intro β c e k r h
    cases c
    · cases h
    · exact ⟨rfl, h⟩
  dsimp only [closeAccountHandler, Bind.bind, Query.bind, Query.size, Query.check, Query.tag, Impl.condQuery,
    Query.same, Query.Key.get, Query.byte, Query.word, Pure.pure, Query.pure] at hReadOk
  obtain ⟨_, hReadOk⟩ := hEx hReadOk
  dsimp only [Except.bind] at hReadOk
  by_cases hP : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_PORTFOLIO) = true
  · rw [ite_eq_left hP] at hReadOk
    obtain ⟨_, hReadOk⟩ := hEx hReadOk
    obtain ⟨hOwnEq, hReadOk⟩ := hEx hReadOk
    obtain ⟨hCap, hReadOk⟩ := hEx hReadOk
    cases hLg : (checkLegsFlatQuery 0 maxLegsNat).eval x with
    | error _ =>
      rw [hLg] at hReadOk
      cases hReadOk
    | ok _ =>
      have hFlat := checkLegsFlatQuery_eval_ok 8 hLg
      simp only [Bool.and_eq_true, beq_iff_eq] at hCap
      exact Or.inl ⟨beq_iff_eq.mp hP, decide_eq_true_eq.mp hOwnEq,
        hCap.1.1.1, hCap.1.1.2, hCap.1.2, hCap.2, hFlat⟩
  · rw [ite_eq_right hP] at hReadOk
    by_cases hM : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_MARKET) = true
    · rw [ite_eq_left hM] at hReadOk
      obtain ⟨_, hReadOk⟩ := hEx hReadOk
      obtain ⟨hSt, hReadOk⟩ := hEx hReadOk
      obtain ⟨hZ, _⟩ := hEx hReadOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hZ
      exact Or.inr ⟨beq_iff_eq.mp hM, beq_iff_eq.mp hSt, hZ.1.1.1.1.1.1.1.1.1.1, hZ.1.1.1.1.1.1.1.1.1.2,
        hZ.1.1.1.1.1.1.1.1.2, hZ.1.1.1.1.1.1.1.2, hZ.1.1.1.1.1.1.2, hZ.1.1.1.1.1.2,
        hZ.1.1.1.1.2, hZ.1.1.1.2, hZ.1.1.2, hZ.1.2, hZ.2⟩
    · rw [ite_eq_right hM] at hReadOk
      cases hReadOk

private theorem legAt_active_eq (d : ByteArray) (j : Nat) (hj : j < 8) :
    (legAt d j).active =
      byteArrayRead d (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.activeOff).toNat := by
  have hProj : ∀ sl : ByteArray, (Leg.readBytes sl).active = byteArrayRead sl Leg.activeOff.toNat := fun _ => rfl
  show (Leg.readBytes (sliceBytes d (portfolioLayout.slotOffNat j) Leg.size.toNat)).active = _
  rw [hProj, byteArrayRead_sliceBytes d _ Leg.size.toNat Leg.activeOff.toNat (by decide)]
  congr 1
  have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem legAt_side_eq (d : ByteArray) (j : Nat) (hj : j < 8) :
    (legAt d j).side =
      byteArrayRead d (PortfolioHeader.size + UInt64.ofNat j * Leg.size + Leg.sideOff).toNat := by
  have hProj : ∀ sl : ByteArray, (Leg.readBytes sl).side = byteArrayRead sl Leg.sideOff.toNat := fun _ => rfl
  show (Leg.readBytes (sliceBytes d (portfolioLayout.slotOffNat j) Leg.size.toNat)).side = _
  rw [hProj, byteArrayRead_sliceBytes d _ Leg.size.toNat Leg.sideOff.toNat (by decide)]
  congr 1
  have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem closeAccount_dispatch_guards {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (S : LocalTxSetup c metas signers ix p)
    (hLen : 3 ≤ metas.length) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.closeAccount)
    (hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    let accKey := (metas.get ⟨0, by omega⟩).key
    let authKey := (metas.get ⟨1, by omega⟩).key
    let oldData := (c.acctOrEmpty accKey).data
    let p0 := PortfolioHeader.readBytes oldData
    let m0 := Market.readBytes oldData
    ((p0.magic = MAGIC_PORTFOLIO ∧ p0.owner = authKey ∧
        p0.capital = 0 ∧ p0.totalLockedMm = 0 ∧ p0.totalMm = 0 ∧ p0.totalIm = 0 ∧
        ∀ j : Nat, j < MAX_LEGS.toNat →
          (legAt oldData j).active = 0 ∧ (legAt oldData j).side = SIDE_FLAT) ∨
      (m0.magic = MAGIC_MARKET ∧ m0.status = STATUS_RESOLVED ∧
        m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0 ∧
        m0.insurance = 0 ∧ m0.insFronted = 0 ∧ m0.buffer = 0 ∧ m0.realizedPool = 0 ∧
        m0.rewardAccrued = 0 ∧ m0.activeLegs = 0 ∧ m0.totalPosPnl = 0)) := by
  have hRef := closeAccount_refines_dispatch c p metas signers ix hLen hLen S hPos hOp
  let idx : Fin 3 → Fin metas.length := VerifiedHandler.prefixIndex 3 hLen
  let x := Query.inputs c metas signers ix p idx
  have hEn : (closeAccountHandler.model x 0).Enabled
      (fun _ _ => False) ⟨p, metas, signers⟩ c.acctOrEmpty :=
    hRef.1.mp (by
      show coreOk c p metas signers ix = true
      unfold coreOk
      rw [hDisp]
      rfl)
  cases hEv : closeAccountHandler.toCloseModel.eval x 0 with
  | error e =>
    simp [LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.model,
      Query.Close.model, hEv, Query.Close.contract, Contract.Enabled] at hEn
  | ok fs =>
    have hRd : ∃ rv, closeAccountHandler.toCloseModel.read.eval x = .ok rv := by
      obtain ⟨_, _, rv, hRd, _, _, _⟩ := (closeAccountHandler.toCloseModel.eval_ok ..).mp hEv
      exact ⟨rv, hRd⟩
    obtain ⟨rv, hRd⟩ := hRd
    have hG := closeAccount_read_guards x rv hRd
    have hAcc : (x.acct 0).data = (c.acctOrEmpty (metas.get ⟨0, by omega⟩).key).data := rfl
    have hAuth : x.key 1 = (metas.get ⟨1, by omega⟩).key := rfl
    rw [hAcc, hAuth] at hG
    dsimp only
    generalize (c.acctOrEmpty (metas.get ⟨0, by omega⟩).key).data = d at hG ⊢
    rcases hG with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    · refine Or.inl ⟨h1, h2, h3, h4, h5, h6, fun j hj => ?_⟩
      have hj' : j < 8 := by
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      have hFj := h7 j hj'
      exact ⟨(legAt_active_eq d j hj').trans hFj.1, (legAt_side_eq d j hj').trans hFj.2⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Percolator.Core.Proofs
