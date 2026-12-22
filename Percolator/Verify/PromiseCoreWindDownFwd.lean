import LeanSVM.Verify.ExitViewAuto
/-
  Percolator.Verify.PromiseCoreWindDownFwd
  Forward existence (G3) of compiled Core cranks, over ANY chain and `LocalTxSetup`. Every premise is a
  fact about the account database, the instruction bytes, the meta list or the signer list.
  * `op14_startWindDown_constructive` in `RefineWindDown` covers a stale active market (`lastOracleSlot + maxStaleness <
    slot`) accepts `StartWindDown` with an EMPTY signer list. Compiled `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, and the committed market differs only in `status = STATUS_WINDDOWN`.
  * `op19_closeAccount_constructive`: a flat portfolio with zero capital and zero margin totals, signed by its
    stored owner, accepts `CloseAccount` to a distinct writable recipient. `Core.dispatch` returns `.ok`, the
    transaction is a `ProgramAgaveStep`, the portfolio is deleted and the recipient gets its balance.
    The handler also zeroes the data and writes the `MAGIC_CLOSED` tombstone. That readback is not restated here.
    The owner-as-recipient form (duplicate marker) is out of scope: `LocalTxSetup` requires distinct keys.
  * `op16_resolveMarket_constructive` (namespace `PromiseCoreWindDownOpsFwd`): a wind-down market whose open
    interest, raw basis and active-leg count are all zero accepts `ResolveMarket` with an EMPTY signer list.
    Compiled `Core.dispatch` returns `.ok` (`ExitStep.run`), the transaction is a `ProgramAgaveStep` writing only
    the market (`ExitStep`), and the committed market is `resolved before`: `status = STATUS_RESOLVED`, the payout
    ratio frozen at `min realizedPool totalPosPnl / totalPosPnl`, `insFronted = 0`, every other field unchanged.
    It REQUIRES `totalPosPnl ≠ 0` (some winner PnL is still unclaimed). With `totalPosPnl = 0` the handler also
    runs the dust and orphan sweep of `sweepResolvedDust`. That branch is NOT proved here.
  * `startWindDown_witness`, `closeAccount_witness`, `resolveMarket_witness`: the three theorems instantiated on
    a concrete `witChain` each, real successful runs.
  `Op 10`, `Op 13`, `Op 17` (`PromiseCoreCranksFwd`) and the crank chain are NOT proved in this file.
-/
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructiveExitAuto
import Percolator.Verify.RefineWindDown
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open LeanSVM.Verify.HandlerContract
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Op 19 accounts: the portfolio (writable), its owner (signer), a distinct rent recipient (writable). -/
def closeMetas (pfl owner dest : Pubkey) : List TxAccMeta := [⟨pfl, true⟩, ⟨owner, false⟩, ⟨dest, true⟩]

section Op19

open Percolator.Core.Kernels

variable {pfl owner dest : Pubkey} {a : ChainAcct}

local notation "M₃" => closeMetas pfl owner dest
local macro "slot!" : term => `(by simp [closeMetas])

/-- **Op 19, forward.** On any chain holding a flat, emptied portfolio whose owner signs, compiled
`Core.dispatch` succeeds on a `CloseAccount` transaction, the transaction is a `ProgramAgaveStep`, and the
commit deletes the portfolio and credits the exact sum to the recipient. -/
theorem op19_closeAccount_constructive {P : AgavePolicy} (S : LocalTxSetup c M₃ [owner] ix pid)
    (signed : P.Signed [owner]) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.closeAccount)
    (ha : c.accts pfl = some a) (ho : a.owner = pid) (hs : a.data.size = PflOff.size.toNat)
    (hm : (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO)
    (hown : (PortfolioHeader.readBytes a.data).owner = owner)
    (cap : (PortfolioHeader.readBytes a.data).capital = 0)
    (locked : (PortfolioHeader.readBytes a.data).totalLockedMm = 0)
    (mm : (PortfolioHeader.readBytes a.data).totalMm = 0) (im : (PortfolioHeader.readBytes a.data).totalIm = 0)
    (flat : ∀ j < 8, (portfolioLayout.readSlotBytes a.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes a.data j).side = SIDE_FLAT)
    (lam : a.lamports.toNat + (c.acctOrEmpty dest).lamports.toNat < 2 ^ 64) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c M₃ [owner] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₃ [owner] t) [owner] ∧
      AbstractSimpleSpecs.CloseCommit c (commitTx c M₃ [owner] t) pfl dest := by
  have ⟨f₀, f₁, f₂⟩ := (⟨S.facts 0 slot!, S.facts 1 slot!, S.facts 2 slot!⟩ : _ ∧ _ ∧ _)
  have acct : S.slots.acct ⟨0, slot!⟩ = a := acct_of_lookup ha
  have sz : (S.slots.acct ⟨0, slot!⟩).data.size = PflOff.size.toNat := acct ▸ hs
  have mk₀ : (S.slots.sPre.readU8 (S.slots.slotPtr 0) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₀.marker
  have mk₁ : (S.slots.sPre.readU8 (S.slots.slotPtr 1) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₁.marker
  have mk₂ : (S.slots.sPre.readU8 (S.slots.slotPtr 2) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f₂.marker
  have sg := f₁.signer_ne (List.mem_singleton_self _)
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₂ := f₂.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have own := f₀.owned (acct ▸ ho)
  have len : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PflOff.size) = true :=
    beq_iff_eq.mpr (f₀.dataLen.trans (by rw [sz, UInt64.ofNat_toNat]))
  have lenOr : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == PflOff.size ||
      S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == Market.size) = true :=
    (Bool.true_or _).symm ▸ congrArg (· || _) len
  have kne : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)) := fun h =>
    S.key_ne (i := ⟨0, slot!⟩) (j := ⟨2, slot!⟩) (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1))
      ((f₀.key.symm.trans h).trans f₂.key)
  have rd := (f₀.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) (Nat.le_of_eq sz.symm))).trans
    (congrArg PortfolioHeader.readBytes (congrArg ChainAcct.data acct))
  have mg : (S.slots.sPre.readU32 ((dp₀ S) + PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) = true :=
    beq_iff_eq.mpr ((congrArg PortfolioHeader.magic rd).trans hm)
  have ow : readPubkey S.slots.sPre ((dp₀ S) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) :=
    (congrArg PortfolioHeader.owner rd).trans (hown.trans f₁.key.symm)
  have zz : (S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.capitalOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalLockedMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalMmOff) == 0 &&
      S.slots.sPre.readU64 ((dp₀ S) + PortfolioHeader.totalImOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.capital rd).trans cap,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalLockedMm rd).trans locked,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalMm rd).trans mm,
      show S.slots.sPre.readU64 _ = _ from (congrArg PortfolioHeader.totalIm rd).trans im]
    rfl
  have slots := (portfolioLayout.readBytes_pre S.slots (i := ⟨0, slot!⟩) rfl (Nat.le_of_eq sz.symm)).2.1
  have loop : TxExecState (fun _ => False) (checkAllLegsFlatLoop (dp₀ S) 0) S.slots.sPre () S.slots.sPre :=
    fwd_of_eq (Specs.checkAllLegsFlatLoop_succeeds _ 0 _ fun j _ h8 => by
      have e := slots j.toNat h8
      rw [UInt64.ofNat_toNat, acct] at e
      exact (show _ = Leg.read _ (legPtrAt _ j) from e) ▸ flat j.toNat h8)
  have hp := TxForward.fwd_parse3 S.slots (Nat.le_refl 3)
  have exec : ∃ t, Core.SimpleOps.handleCloseAccount ACC_MEM_LO S.slots.sPre = .ok () t := by
    have hUnp : Core.SimpleOps.CloseAccountAccs.unpack ACC_MEM_LO S.slots.sPre =
        .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
          S.slots.sPre := by
      have hNdM : ∀ (j : Fin (closeMetas pfl owner dest).length), rawLoadU8 (S.slots.slotPtr j.val) S.slots.sPre =
          .ok ABI.nonDupMarker S.slots.sPre := fun j => by
        have hi := S.slots.slot_info (S.nonDup j)
        exact (fwd_rawLoadU8 (S.slots.slotPtr j.val) S.slots.sPre).run.trans
          (congrArg (fun v => SvmStep.ok v S.slots.sPre) hi.2.2.1)
      unfold Core.SimpleOps.CloseAccountAccs.unpack
      rw [CheckedDispatch.bind_ok hp.run]
      dsimp only [requireNonDup, AccountView.requireNonDup, AccountView.resolveDup]
      simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
        hNdM ⟨0, slot!⟩, hNdM ⟨1, slot!⟩, hNdM ⟨2, slot!⟩, BEq.rfl, ↓reduceIte]
    let idx : Fin 3 → Fin (closeMetas pfl owner dest).length := fun i => ⟨i.val, i.isLt⟩
    have hNd : ∀ j : Fin 3, S.slots.nonDup (idx j) = true := fun j => S.nonDup (idx j)
    let x := Query.inputs c M₃ [owner] ix pid idx
    have hSlotFn : DslEvent.slot3 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2) =
        fun j : Fin 3 => S.slots.slotPtr (idx j).val := by
      funext i
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · rfl
      · rfl
      · rfl
      · omega
    have hCur : (⟨DslEvent.slot3 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2),
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 3)) = Query.slotCursor S.slots idx :=
      congrArg (fun f => Query.Cursor.mk f (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) hSlotFn
    have hLam0 : AccountView.lamports (S.slots.slotPtr 0) S.slots.sPre = .ok (x.acct 0).lamports S.slots.sPre := by
      exact (TxForward.fwd_lamports (S.slots.slotPtr 0) S.slots.sPre).run.trans
        (congrArg (fun v => SvmStep.ok v S.slots.sPre) f₀.lamports)
    have hLam2 : AccountView.lamports (S.slots.slotPtr 2) S.slots.sPre = .ok (x.acct 2).lamports S.slots.sPre := by
      exact (TxForward.fwd_lamports (S.slots.slotPtr 2) S.slots.sPre).run.trans
        (congrArg (fun v => SvmStep.ok v S.slots.sPre) f₂.lamports)
    have hPerf := Core.Impl.closeAccountHandler.performs_silent
      AbstractSimpleSpecs.closeAccount_bounded_aux (x := x) (p := Query.slotCursor S.slots idx)
      (s := S.slots.sPre) (w := S.slots.sPre) (clock := Pure.pure 0) (slot := 0)
      S.slots.ixSlice_len_toNat (fun hIx => Query.decodeSlots S.slots idx hNd (MemStackOr.refl _ _) hIx)
      rfl hLam0 hLam2
    have hAcct0 : x.acct 0 = a := by simp [x, Query.inputs, idx, closeMetas, Chain.acctOrEmpty, ha]
    have hData : (x.acct 0).data = a.data := congrArg ChainAcct.data hAcct0
    have hEvalOk : ∃ fs, Core.Impl.closeAccountHandler.eval x 0 = .ok fs ∧
        Contract.Fits (x.acct 0).data.size fs := by
      have hDec0 := Query.decodeSlots S.slots idx hNd (MemStackOr.refl _ _) tag.1
      have hLegs : (Core.Impl.checkLegsFlatQuery (l := 1) 0 Core.Impl.maxLegsNat).eval x = .ok () := by
        have hGo : ∀ n ≤ 8, (Core.Impl.checkLegsFlatQuery (l := 1) 0 n).eval x = .ok () := by
          intro n hn
          induction n with
          | zero => rfl
          | succ k ih =>
            have hF := flat k (by omega)
            have hSlotK := slots k (by
              have : portfolioLayout.count.toNat = 8 := rfl
              omega)
            rw [acct] at hSlotK
            have hBaseFit : (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.activeOff).toNat + 1 ≤
                (UInt64.ofNat (x.acct 0).data.size).toNat ∧
                (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.sideOff).toNat + 1 ≤
                (UInt64.ofNat (x.acct 0).data.size).toNat := by
              have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
              rw [hData, hs]
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals decide
            have hA : byteArrayRead (x.acct 0).data
                (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.activeOff).toNat = 0 := by
              have hB := hDec0.byte 0 (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.activeOff) hBaseFit.1
              have hL := (TxForward.fwd_loadU8 (dp₀ S) (PortfolioHeader.size + UInt64.ofNat k * Leg.size +
                Leg.activeOff) S.slots.sPre).run
              have hEq := (SvmStep.ok.inj (hB.symm.trans hL)).1
              have hLegA : (Leg.read S.slots.sPre ((dp₀ S) + PortfolioHeader.size + UInt64.ofNat k * Leg.size)).active =
                  0 := (congrArg Leg.active hSlotK).symm.trans hF.1
              dsimp only [Leg.read] at hLegA
              rw [UInt64.add_assoc (dp₀ S) PortfolioHeader.size, UInt64.add_assoc (dp₀ S)] at hLegA
              exact hEq.trans hLegA
            have hS : byteArrayRead (x.acct 0).data
                (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.sideOff).toNat = SIDE_FLAT := by
              have hB := hDec0.byte 0 (PortfolioHeader.size + UInt64.ofNat k * Leg.size + Leg.sideOff) hBaseFit.2
              have hL := (TxForward.fwd_loadU8 (dp₀ S) (PortfolioHeader.size + UInt64.ofNat k * Leg.size +
                Leg.sideOff) S.slots.sPre).run
              have hEq := (SvmStep.ok.inj (hB.symm.trans hL)).1
              have hLegS : (Leg.read S.slots.sPre ((dp₀ S) + PortfolioHeader.size + UInt64.ofNat k * Leg.size)).side =
                  SIDE_FLAT := (congrArg Leg.side hSlotK).symm.trans hF.2
              dsimp only [Leg.read] at hLegS
              rw [UInt64.add_assoc (dp₀ S) PortfolioHeader.size, UInt64.add_assoc (dp₀ S)] at hLegS
              exact hEq.trans hLegS
            unfold Core.Impl.checkLegsFlatQuery
            simp only [Bind.bind, Query.bind, Query.byte, Query.check, Except.bind, hA, hS,
              BEq.rfl, Bool.and_self, ↓reduceIte]
            exact ih (by omega)
        exact hGo 8 (Nat.le_refl _)
      have hReadOk : Core.Impl.closeAccountHandler.toCloseModel.read.eval x = .ok true := by
        refine (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x true).mpr ⟨?_, ?_, ?_⟩
        · intro sp hSp
          simp only [Core.Impl.closeAccountHandler, List.mem_cons, List.not_mem_nil, or_false] at hSp
          rcases hSp with rfl | rfl | rfl
          · refine ⟨(fun _ => S.metaWritable ⟨0, slot!⟩ rfl), (fun h => by cases h), ?_, ?_,
              (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            · exact (congrArg ChainAcct.owner hAcct0).trans ho
            · intro _
              rw [hData, hs]
              decide
          · exact ⟨(fun h => by cases h), (fun _ => by simp [x, Query.inputs, idx, closeMetas]),
              trivial, (fun h => absurd h (by decide)), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          · exact ⟨(fun _ => S.metaWritable ⟨2, slot!⟩ rfl), (fun h => by cases h),
              trivial, (fun h => absurd h (by decide)), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · intro pair hPair
          simp only [Core.Impl.closeAccountHandler, List.mem_cons, List.not_mem_nil, or_false] at hPair
          rcases hPair with rfl
          exact S.key_ne (i := ⟨0, slot!⟩) (j := ⟨2, slot!⟩) (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1))
        · have hSzU : UInt64.ofNat (x.acct 0).data.size = PflOff.size := by
            rw [hData, hs]
            rfl
          have hMag' : byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat = MAGIC_PORTFOLIO := by
            rw [hData]
            exact hm
          have hOwn' : byteArrayReadPubkey (x.acct 0).data PortfolioHeader.ownerOff.toNat = x.key 1 := by
            rw [hData]
            exact hown
          have hCap' : byteArrayReadU64 (x.acct 0).data PortfolioHeader.capitalOff.toNat = 0 := by
            rw [hData]
            exact cap
          have hLck' : byteArrayReadU64 (x.acct 0).data PortfolioHeader.totalLockedMmOff.toNat = 0 := by
            rw [hData]
            exact locked
          have hMm' : byteArrayReadU64 (x.acct 0).data PortfolioHeader.totalMmOff.toNat = 0 := by
            rw [hData]
            exact mm
          have hIm' : byteArrayReadU64 (x.acct 0).data PortfolioHeader.totalImOff.toNat = 0 := by
            rw [hData]
            exact im
          unfold Core.Impl.closeAccountHandler
          dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.tag, Core.Impl.condQuery,
            Query.same, Query.Key.get, Query.word, Pure.pure, Query.pure]
          simp only [hSzU, BEq.rfl, Bool.true_or, ↓reduceIte, Except.bind,
            hMag', hOwn', hCap', hLck', hMm', hIm', hLegs, decide_true, Bool.and_self]
      have hLam' : (x.acct 2).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64 := by
        have h2 : x.acct 2 = c.acctOrEmpty dest := rfl
        rw [hAcct0, h2]
        omega
      have hFits : Contract.Fits (x.acct 0).data.size
          (Core.Impl.closeAccountHandler.toCloseModel.fields true 0 ()).words := by
        rw [hData, hs]
        intro f hf
        change f ∈ Core.Impl.zeroWordList (PflOff.size.toNat / 8) 0 ++
          [(PortfolioHeader.magicOff, MAGIC_CLOSED.toUInt64)] at hf
        rcases List.mem_append.mp hf with hf | hf
        · have hGo : ∀ (n : Nat) (off : UInt64), off.toNat + 8 * n ≤ PflOff.size.toNat →
              ∀ g ∈ Core.Impl.zeroWordList n off, g.1.toNat + 8 ≤ PflOff.size.toNat := by
            intro n
            induction n with
            | zero =>
              intro _ _ _ h
              cases h
            | succ k ih =>
              intro off hOff g hg
              simp only [Core.Impl.zeroWordList, List.mem_cons] at hg
              rcases hg with rfl | hg
              · dsimp only
                omega
              · have hNext : (off + 8).toNat + 8 * k ≤ PflOff.size.toNat := by
                  have h8 : (8 : UInt64).toNat = 8 := rfl
                  have hS : PflOff.size.toNat = 976 := rfl
                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  omega
                exact ih (off + 8) hNext g hg
          exact hGo (PflOff.size.toNat / 8) 0 (by decide) f hf
        · rcases List.mem_singleton.mp hf with rfl
          decide
      exact ⟨_, (Core.Impl.closeAccountHandler.toCloseModel.eval_ok x 0 _).mpr
        ⟨tag.1, hLam', true, hReadOk, (), rfl, rfl⟩, hFits⟩
    obtain ⟨fs, hEv, _⟩ := hEvalOk
    rw [hEv] at hPerf
    dsimp only [DslCloseSilent.VerifiedCloseHandlerSilent.PerformsSilent] at hPerf
    rw [DslCloseSilent.VerifiedCloseHandlerSilent.wordStores_tailSilent_eq] at hPerf
    have hDef : Core.SimpleOps.handleCloseAccount ACC_MEM_LO S.slots.sPre =
        (do
          let (acc, authority, dest, ixSlice, pid) ← Core.SimpleOps.CloseAccountAccs.unpack ACC_MEM_LO
          Core.Impl.closeAccountHandler.run (Pure.pure 0) ⟨DslEvent.slot3 acc authority dest, ixSlice, pid⟩)
          S.slots.sPre := rfl
    rw [hDef, CheckedDispatch.bind_ok hUnp]
    dsimp only
    rw [hCur]
    exact ⟨_, hPerf⟩
  obtain ⟨t, handler⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans handler
  obtain ⟨_, -, -, -, effect, -⟩ := AbstractSimpleSpecs.handleCloseAccount_spec S.bounds handler
  exact ⟨t, run, AgaveConstructiveStep.target_of_ok S.slots signed run, effect⟩

end Op19

/-! ## Non-vacuity: one concrete chain on which both cranks run -/

/-- A program-owned active market: magic `MKTP`, every other byte zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x4D, 0x4B, 0x54, 0x50] ++ Array.replicate 460 0⟩, false⟩

/-- A program-owned flat, empty portfolio: magic `PFLO`, every other byte zero (owner is the zero key). -/
def witPfl : ChainAcct := ⟨⟨9, 9, 9, 9⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x46, 0x4C, 0x4F] ++ Array.replicate 972 0⟩, false⟩

/-- The two accounts at slot `1`. The market's oracle slot and staleness bound are both `0`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witMkt, witPfl]

/-- Witness kit shared by the Core forward files: the permissive policy (every key may sign, none is a PDA),
    the key `n`, and `n` zero bytes with the listed single-byte fields set. -/
def witPolicy : AgavePolicy := ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def wb (n : Nat) (sets : List (Nat × UInt8)) : ByteArray :=
  ⟨sets.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate n 0)⟩

/-- `op14_startWindDown_constructive` applies to `witChain`: the crank is a real successful run. -/
theorem startWindDown_witness : ∃ t, Core.dispatch ACC_MEM_LO
    (serializeTx witChain (windDownMetas witMkt.key) [] ⟨#[14]⟩ witMkt.owner) = .ok () t := by
  obtain ⟨t, _, run, -⟩ := op14_startWindDown_constructive (P := witPolicy) (c := witChain) (mktKey := witMkt.key)
    (ix := ⟨#[14]⟩) (pid := witMkt.owner) (a := witMkt) ⟨by decide +kernel, by decide, by decide, by decide⟩
    (by
      unfold Funded
      decide +kernel) ⟨by decide, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨t, run⟩

/-- `witPfl` is a flat, empty portfolio owned by the zero key. -/
theorem witPfl_flat : witPfl.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes witPfl.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes witPfl.data).owner = ⟨0, 0, 0, 0⟩ ∧
    (PortfolioHeader.readBytes witPfl.data).capital = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes witPfl.data).totalMm = 0 ∧ (PortfolioHeader.readBytes witPfl.data).totalIm = 0 ∧
    ∀ j < 8, (portfolioLayout.readSlotBytes witPfl.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes witPfl.data j).side = SIDE_FLAT := by decide +kernel

/-- `op19_closeAccount_constructive` applies to `witChain` with the zero key signing. -/
theorem closeAccount_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx witChain
    (closeMetas witPfl.key ⟨0, 0, 0, 0⟩ ⟨7, 7, 7, 7⟩) [⟨0, 0, 0, 0⟩] ⟨#[19]⟩ witPfl.owner) = .ok () t := by
  obtain ⟨size, magic, owner, cap, locked, mm, im, flat⟩ := witPfl_flat
  obtain ⟨t, run, -⟩ := op19_closeAccount_constructive (P := witPolicy) (c := witChain) (pfl := witPfl.key)
    (owner := ⟨0, 0, 0, 0⟩) (dest := ⟨7, 7, 7, 7⟩) (ix := ⟨#[19]⟩) (pid := witPfl.owner) (a := witPfl)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) ⟨by decide, rfl⟩
    rfl rfl size magic owner cap locked mm im flat (by decide +kernel)
  exact ⟨t, run⟩

end Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ## Op 16 `ResolveMarket` -/
namespace Percolator.Verify.PromiseCoreWindDownOpsFwd

open LeanSVM.Verify.ExitViewAuto

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open PromiseCoreWindDownCranksFwd (dispatch_route witPolicy)

variable {c : Chain} {ix : ByteArray} {pid : Pubkey}

/-- No-wrap address facts of a field inside a valid span, and inclusion of its bytes in the span. -/
theorem fieldIn {m sz : UInt64} (v : SpanValid m sz) (off w : UInt64) (fit : off.toNat + w.toNat ≤ sz.toNat) :
    ((m + off).toNat = m.toNat + off.toNat ∧ (m + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (m + off).toNat) ∧ ∀ x, inSpan (m + off) w x → inSpan m sz x :=
  ⟨v.field_noWrap fit, fun _ => v.inSpan_sub fit⟩

/-- The market record after Op 16: resolved, with the payout ratio frozen and fronted debt cancelled. -/
def resolved (b : Market) : Market :=
  { b with status := STATUS_RESOLVED, insFronted := 0, resolvedDen := b.totalPosPnl
           resolvedNum := if b.realizedPool < b.totalPosPnl then b.realizedPool else b.totalPosPnl }

private theorem writeU8_self_mem {s : SvmState} {a : Ptr} {v : UInt8} (h : s.mem a = v) :
    (s.writeU8 a v).mem = s.mem := by
  funext x
  simp only [SvmState.writeU8]
  split
  · rename_i heq
    rw [beq_iff_eq.mp heq, h]
  · rfl

private theorem writeU32_readU32_self (base : Ptr) (s : SvmState) :
    (s.writeU32 base (s.readU32 base)).mem = s.mem := by
  have hBytes : ∀ b0 b1 b2 b3 : UInt8,
      let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      u.toUInt16.toUInt8 = b0 ∧ (u.toUInt16 >>> 8).toUInt8 = b1 ∧
      (u >>> 16).toUInt16.toUInt8 = b2 ∧ ((u >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
    intro b0 b1 b2 b3 u
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [u]
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  have hB := hBytes (s.mem base) (s.mem (base + 1)) (s.mem (base + 2)) (s.mem (base + 3))
  have hRd : s.readU32 base = (s.mem base).toUInt32 ||| ((s.mem (base + 1)).toUInt32 <<< 8) |||
      ((s.mem (base + 2)).toUInt32 <<< 16) ||| ((s.mem (base + 3)).toUInt32 <<< 24) := by
    simp [SvmState.readU32]
  rw [hRd]
  simp only [SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  have e0 : (s.writeU8 base (s.mem base)).mem = s.mem := writeU8_self_mem rfl
  have e1 : ((s.writeU8 base (s.mem base)).writeU8 (base + 1) (s.mem (base + 1))).mem = s.mem :=
    (writeU8_self_mem (congrFun e0 _)).trans e0
  have e2 : (((s.writeU8 base (s.mem base)).writeU8 (base + 1) (s.mem (base + 1))).writeU8
      (base + 2) (s.mem (base + 2))).mem = s.mem := (writeU8_self_mem (congrFun e1 _)).trans e1
  exact (writeU8_self_mem (congrFun e2 _)).trans e2

private theorem writeU64_readU64_self (base : Ptr) (s : SvmState) :
    (s.writeU64 base (s.readU64 base)).mem = s.mem := by
  have hLo : (s.readU64 base).toUInt32 = s.readU32 base := (SvmState.readU32_eq_readU64_toUInt32 s base).symm
  have hHi : ((s.readU64 base) >>> 32).toUInt32 = s.readU32 (base + 4) := by
    dsimp only [SvmState.readU64]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj64 : 32 + j < 64 := by omega
    simp [hj, hj64]
  change ((s.writeU32 base (s.readU64 base).toUInt32).writeU32 (base + 4)
    ((s.readU64 base) >>> 32).toUInt32).mem = s.mem
  rw [hLo, hHi]
  have h1 := writeU32_readU32_self base s
  have hCongr : ∀ (u₁ u₂ : SvmState) (a : Ptr) (v : UInt32), u₁.mem = u₂.mem →
      (u₁.writeU32 a v).mem = (u₂.writeU32 a v).mem := by
    intro u₁ u₂ a v hu
    funext x
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, congrFun hu x]
  exact (hCongr _ s (base + 4) _ h1).trans (writeU32_readU32_self (base + 4) s)

/-- Op 16 accounts: the DEX and the market, both writable. No signer is listed. -/
def resolveMetas (dex mkt : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩]

section Op16
variable {dex mkt : Pubkey} {d m : ChainAcct}
local notation "M₂" => resolveMetas dex mkt
local macro "slot!" : term => `(by simp [resolveMetas])
local notation "dd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "md" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)

/-- **Op 16, forward.** On any chain holding a program-owned DEX and a wind-down market linked to it, with
    zero open interest, raw basis and active legs on both sides and `totalPosPnl ≠ 0`, compiled `Core.dispatch`
    succeeds on a `ResolveMarket` transaction with an empty signer list. The step commits only the market,
    whose record becomes `resolved before`. There is no oracle, clock or authority premise. -/
theorem op16_resolveMarket_constructive {P : AgavePolicy} (S : LocalTxSetup c M₂ [] ix pid)
    (funded : Funded c M₂)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = MAGIC_MARKET)
    (link : (Market.readBytes m.data).dex = dex)
    (wd : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (z1 : (Market.readBytes m.data).oiLong = 0) (z2 : (Market.readBytes m.data).oiShort = 0)
    (z3 : (Market.readBytes m.data).rawBasisLong = 0) (z4 : (Market.readBytes m.data).rawBasisShort = 0)
    (z5 : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0) :
    ∃ t m', ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t ∧ (commitTx c M₂ [] t).accts mkt = some m' ∧
      Market.readBytes m'.data = resolved (Market.readBytes m.data) := by
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have a₀ : S.slots.acct ⟨0, slot!⟩ = d := acct_of_lookup hd
  have a₁ : S.slots.acct ⟨1, slot!⟩ = m := acct_of_lookup hm
  have s₀ : (S.slots.acct ⟨0, slot!⟩).data.size = Dex.size.toNat := a₀ ▸ hds
  have s₁ : (S.slots.acct ⟨1, slot!⟩).data.size = Market.size.toNat := a₁ ▸ hms
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hdo)
  have o₁ := f₁.owned (a₁ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [s₀, UInt64.ofNat_toNat])
  have l₁ := f₁.dataLen.trans (by rw [s₁, UInt64.ofNat_toNat])
  have rd := (f₁.readStruct (svm_codec Market) (Nat.le_of_eq s₁.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data a₁))
  have g₀ : S.slots.sPre.readU32 (dd S) = MAGIC_DEX := by
    have h := f₀.readU32 0 (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
    rw [u64_add_0, a₀] at h
    exact h.trans hdm
  have g₁ : S.slots.sPre.readU32 (md S) = MAGIC_MARKET := by
    rw [← u64_add_0 (md S)]
    exact (congrArg Market.magic rd).trans hmm
  have lk : readPubkey S.slots.sPre ((md S) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) :=
    (congrArg Market.dex rd).trans (link.trans f₀.key.symm)
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans wd)
  have zz : (S.slots.sPre.readU64 ((md S) + Market.oiLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.oiShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.activeLegsOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiLong rd).trans z1,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiShort rd).trans z2,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisLong rd).trans z3,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisShort rd).trans z4,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.activeLegs rd).trans z5]
    rfl
  have tp : ¬ (S.slots.sPre.readU64 ((md S) + Market.totalPosPnlOff) == 0) = true :=
    fun h => pnl ((congrArg Market.totalPosPnl rd).symm.trans (beq_iff_eq.mp h))
  have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (Nat.le_refl 2) (fun _ _ => rfl)
  let idx : Fin 2 → Fin (resolveMetas dex mkt).length := fun i => ⟨i.val, i.isLt⟩
  have hNd : ∀ j : Fin 2, S.slots.nonDup (idx j) = true := fun j => S.nonDup (idx j)
  let x := Query.inputs c M₂ [] ix pid idx
  have hSlotFn : DslEvent.slot2 (S.slots.slotPtr 0) (S.slots.slotPtr 1) =
      fun j : Fin 2 => S.slots.slotPtr (idx j).val := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  have hCur : (⟨DslEvent.slot2 (S.slots.slotPtr 0) (S.slots.slotPtr 1),
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 2)) = Query.slotCursor S.slots idx :=
    congrArg (fun f => Query.Cursor.mk f (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) hSlotFn
  have hPerf := Core.Impl.resolveMarketHandler.toUpdateNEv.performs
    AbstractSimpleSpecs.resolveMarket_bounded (x := x) (p := Query.slotCursor S.slots idx)
    (s := S.slots.sPre) (w := S.slots.sPre) (clock := Pure.pure 0) (slot := 0)
    S.slots.ixSlice_len_toNat (fun hIx => Query.decodeSlots S.slots idx hNd (MemStackOr.refl _ _) hIx) rfl
  have hAcct0 : x.acct 0 = d := by simp [x, Query.inputs, idx, resolveMetas, Chain.acctOrEmpty, hd]
  have hAcct1 : x.acct 1 = m := by simp [x, Query.inputs, idx, resolveMetas, Chain.acctOrEmpty, hm]
  have hDexData : (x.acct 0).data = d.data := congrArg ChainAcct.data hAcct0
  have hMktData : (x.acct 1).data = m.data := congrArg ChainAcct.data hAcct1
  let r0 : Core.Impl.ResolveRead :=
    (byteArrayReadU64 m.data Market.magicOff.toNat,
     (Market.readBytes m.data).realizedPool, (Market.readBytes m.data).totalPosPnl,
     ((Market.readBytes m.data).realizedPool, (Market.readBytes m.data).insurance,
      (Market.readBytes m.data).buffer, (Market.readBytes m.data).rewardAccrued),
     ((Dex.readBytes d.data).totalResidual, (Dex.readBytes d.data).totalInsurance,
      (Dex.readBytes d.data).totalBuffer, (Dex.readBytes d.data).totalRewards),
     !DslArith.pubkeyEq4 (Market.readBytes m.data).insuranceAuth Pubkey.zero,
     !DslArith.pubkeyEq4 (Market.readBytes m.data).rewardRecipient Pubkey.zero,
     !DslArith.pubkeyEq4 (Market.readBytes m.data).bufferAuth Pubkey.zero)
  have hRd : Core.Impl.resolveMarketHandler.toUpdateNEv.read.eval x = .ok r0 := by
    refine (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x r0).mpr ⟨?_, ?_, ?_⟩
    · intro sp hSp
      simp only [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at hSp
      rcases hSp with rfl | rfl
      · refine ⟨fun _ => S.metaWritable ⟨0, slot!⟩ rfl, (fun h => by cases h), ?_, ?_,
          (fun _ _ h => by cases h), ?_⟩
        · exact (congrArg ChainAcct.owner hAcct0).trans hdo
        · intro _
          rw [hDexData, hds]
          decide
        · intro _ _ hEq
          cases hEq
          rw [hDexData]
          exact hdm
      · refine ⟨fun _ => S.metaWritable ⟨1, slot!⟩ rfl, (fun h => by cases h), ?_, ?_,
          (fun _ _ h => by cases h), ?_⟩
        · exact (congrArg ChainAcct.owner hAcct1).trans hmo
        · intro _
          rw [hMktData, hms]
          decide
        · intro _ _ hEq
          cases hEq
          rw [hMktData]
          exact hmm
    · intro pair hPair
      simp only [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at hPair
      rcases hPair with rfl
      exact S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne (Nat.zero_ne_one))
    · have hSz0 : UInt64.ofNat d.data.size = Dex.size := by
        rw [hds]
        rfl
      have hSz1 : UInt64.ofNat m.data.size = Market.size := by
        rw [hms]
        rfl
      have hLk' : byteArrayReadPubkey m.data Market.dexOff.toNat = x.key 0 := link
      have hWd' : byteArrayRead m.data Market.statusOff.toNat = STATUS_WINDDOWN := wd
      have hZ1' : byteArrayReadU64 m.data Market.oiLongOff.toNat = 0 := z1
      have hZ2' : byteArrayReadU64 m.data Market.oiShortOff.toNat = 0 := z2
      have hZ3' : byteArrayReadU64 m.data Market.rawBasisLongOff.toNat = 0 := z3
      have hZ4' : byteArrayReadU64 m.data Market.rawBasisShortOff.toNat = 0 := z4
      have hZ5' : byteArrayReadU64 m.data Market.activeLegsOff.toNat = 0 := z5
      unfold Core.Impl.resolveMarketHandler DslMultiWrite.VerifiedHandlerNEv.mk2
      dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.same, Query.Key.get, Query.byte,
        Query.word, Core.Impl.readFieldKey, Pure.pure, Query.pure]
      simp only [hDexData, hMktData, hSz0, hSz1, BEq.rfl, ↓reduceIte, Except.bind,
        hLk', hWd', hZ1', hZ2', hZ3', hZ4', hZ5', decide_true, Bool.and_self]
      rfl
  have hSub0 : ∀ a : UInt64, (Query.Scalar.sub a 0).eval = .ok a := fun a => by
    simp [Query.Scalar.sub, UInt64.zero_le, UInt64.sub_zero]
  have hAdd0 : ∀ a : UInt64, (Query.Scalar.add a 0).eval = .ok a := fun a => by
    simp [Query.Scalar.add, a.toNat_lt, UInt64.add_zero]
  let out0 : Core.Impl.ResolveOut :=
    ((r0.1 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_RESOLVED.toUInt64 <<< (Market.statusOff * 8)),
     if (Market.readBytes m.data).realizedPool < (Market.readBytes m.data).totalPosPnl
     then (Market.readBytes m.data).realizedPool else (Market.readBytes m.data).totalPosPnl,
     ((Market.readBytes m.data).realizedPool, (Market.readBytes m.data).insurance,
      (Market.readBytes m.data).buffer, (Market.readBytes m.data).rewardAccrued),
     ((Dex.readBytes d.data).totalResidual, (Dex.readBytes d.data).totalInsurance,
      (Dex.readBytes d.data).totalBuffer, (Dex.readBytes d.data).totalRewards))
  have hComp : (Core.Impl.resolveMarketHandler.toUpdateNEv.compute r0 0).eval = .ok out0 := by
    have hNe0 : ((Market.readBytes m.data).totalPosPnl == 0) = false := beq_false_of_ne pnl
    have h0Gt : ¬ ((0 : UInt64) > 0) := by decide
    unfold Core.Impl.resolveMarketHandler DslMultiWrite.VerifiedHandlerNEv.mk2
    dsimp only [DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv, r0, out0,
      Bind.bind, Query.Scalar.bind, Pure.pure, Query.Scalar.pure]
    simp only [hNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0Gt, ite_self, hSub0, hAdd0, Except.bind]
  have hEv : Core.Impl.resolveMarketHandler.toUpdateNEv.eval x 0 =
      .ok (fun i => (Core.Impl.resolveMarketHandler.toUpdateNEv.fields i r0 0 out0).words,
        DslEvent.DeclEvent.silent) :=
    (Core.Impl.resolveMarketHandler.toUpdateNEv.eval_ok_iff x 0 _ _).mpr ⟨tag.1, r0, hRd, out0, hComp, rfl, rfl⟩
  rw [hEv] at hPerf
  have hFits0 : Contract.Fits (x.acct 0).data.size
      (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 0 r0 0 out0).words := by
    rw [hDexData, hds]
    intro f hf
    change f ∈ [(Dex.totalResidualOff, out0.2.2.2.1), (Dex.totalInsuranceOff, out0.2.2.2.2.1),
      (Dex.totalBufferOff, out0.2.2.2.2.2.1), (Dex.totalRewardsOff, out0.2.2.2.2.2.2)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  have hFits1 : Contract.Fits (x.acct 1).data.size
      (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 1 r0 0 out0).words := by
    rw [hMktData, hms]
    intro f hf
    change f ∈ [(Market.magicOff, out0.1), (Market.resolvedNumOff, out0.2.1),
      (Market.resolvedDenOff, r0.2.2.1), (Market.insFrontedOff, 0),
      (Market.realizedPoolOff, out0.2.2.1.1), (Market.insuranceOff, out0.2.2.1.2.1),
      (Market.bufferOff, out0.2.2.1.2.2.1), (Market.rewardAccruedOff, out0.2.2.1.2.2.2)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  let sDexPost := Contract.writeWords (dd S) S.slots.sPre
    (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 0 r0 0 out0).words
  let t := Contract.writeWords (md S) sDexPost
    (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 1 r0 0 out0).words
  have runMkt := Contract.run_stores (b := S.slots) (i := ⟨1, slot!⟩) (st := sDexPost) (hNd 1) hFits1
    (fwd_pure t ())
  have runBoth := Contract.run_stores_then (b := S.slots) (i := ⟨0, slot!⟩) (st := S.slots.sPre) (hNd 0) hFits0 runMkt
  have hRunH : Core.Impl.resolveMarketHandler.toUpdateNEv.run (Pure.pure 0) (Query.slotCursor S.slots idx)
      S.slots.sPre = .ok () t := by
    rw [hPerf]
    exact runBoth.run
  have hMemT : t.mem = (DslMultiWrite.writeWordsN 2 (fun i => AccountView.dataPtr ((Query.slotCursor S.slots idx).slot
      (Core.Impl.resolveMarketHandler.toUpdateNEv.targets i)))
      (fun i => (Core.Impl.resolveMarketHandler.toUpdateNEv.fields i r0 0 out0).words) S.slots.sPre).mem := rfl
  have hHandler : Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre = .ok () t := by
    have hDef : Core.SimpleOps.handleResolveMarket ACC_MEM_LO S.slots.sPre =
        (do
          let (dex, mkt, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
          Core.Impl.resolveMarketHandler.run (Pure.pure 0) ⟨DslEvent.slot2 dex mkt, ixSlice, pid⟩)
          S.slots.sPre := rfl
    rw [hDef, CheckedDispatch.bind_ok hp.run]
    dsimp only
    rw [hCur]
    exact hRunH
  have hDexNoop : (Contract.writeWords (dd S) S.slots.sPre
      (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 0 r0 0 out0).words).mem = S.slots.sPre.mem := by
    have hDec0 := Query.decodeSlots S.slots idx hNd (MemStackOr.refl _ _) tag.1
    have hDw (off : UInt64) (hFit : off.toNat + 8 ≤ Dex.size.toNat) :
        byteArrayReadU64 d.data off.toNat = S.slots.sPre.readU64 ((dd S) + off) := by
      have hW := hDec0.word 0 off (by
        change off.toNat + 8 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat
        rw [hDexData, hds]
        exact hFit)
      have hL := (TxForward.fwd_loadU64 (dd S) off S.slots.sPre).run
      have hE := (SvmStep.ok.inj (hW.symm.trans hL)).1
      rw [hDexData] at hE
      exact hE
    have hCongr : ∀ (off : UInt64) (v : UInt64) (u₁ u₂ : SvmState), u₁.mem = u₂.mem →
        (u₁.writeU64 ((dd S) + off) v).mem = (u₂.writeU64 ((dd S) + off) v).mem := by
      intro off v u₁ u₂ hu
      funext a
      exact DslMultiWrite.writeWords_mem_congr (fs := [(off, v)]) (congrFun hu a)
    change ((((S.slots.sPre.writeU64 ((dd S) + Dex.totalResidualOff) (Dex.readBytes d.data).totalResidual).writeU64
      ((dd S) + Dex.totalInsuranceOff) (Dex.readBytes d.data).totalInsurance).writeU64
      ((dd S) + Dex.totalBufferOff) (Dex.readBytes d.data).totalBuffer).writeU64
      ((dd S) + Dex.totalRewardsOff) (Dex.readBytes d.data).totalRewards).mem = S.slots.sPre.mem
    have e1 : (S.slots.sPre.writeU64 ((dd S) + Dex.totalResidualOff) (Dex.readBytes d.data).totalResidual).mem =
        S.slots.sPre.mem := by
      have hTr : (Dex.readBytes d.data).totalResidual = S.slots.sPre.readU64 ((dd S) + Dex.totalResidualOff) :=
        hDw Dex.totalResidualOff (by decide)
      rw [hTr]
      exact writeU64_readU64_self _ _
    have e2 : ((S.slots.sPre.writeU64 ((dd S) + Dex.totalResidualOff) (Dex.readBytes d.data).totalResidual).writeU64
        ((dd S) + Dex.totalInsuranceOff) (Dex.readBytes d.data).totalInsurance).mem = S.slots.sPre.mem := by
      refine (hCongr Dex.totalInsuranceOff (Dex.readBytes d.data).totalInsurance _ S.slots.sPre e1).trans ?_
      have hTi : (Dex.readBytes d.data).totalInsurance = S.slots.sPre.readU64 ((dd S) + Dex.totalInsuranceOff) :=
        hDw Dex.totalInsuranceOff (by decide)
      rw [hTi]
      exact writeU64_readU64_self _ _
    have e3 : (((S.slots.sPre.writeU64 ((dd S) + Dex.totalResidualOff) (Dex.readBytes d.data).totalResidual).writeU64
        ((dd S) + Dex.totalInsuranceOff) (Dex.readBytes d.data).totalInsurance).writeU64
        ((dd S) + Dex.totalBufferOff) (Dex.readBytes d.data).totalBuffer).mem = S.slots.sPre.mem := by
      refine (hCongr Dex.totalBufferOff (Dex.readBytes d.data).totalBuffer _ S.slots.sPre e2).trans ?_
      have hTb : (Dex.readBytes d.data).totalBuffer = S.slots.sPre.readU64 ((dd S) + Dex.totalBufferOff) :=
        hDw Dex.totalBufferOff (by decide)
      rw [hTb]
      exact writeU64_readU64_self _ _
    refine (hCongr Dex.totalRewardsOff (Dex.readBytes d.data).totalRewards _ S.slots.sPre e3).trans ?_
    have hTw : (Dex.readBytes d.data).totalRewards = S.slots.sPre.readU64 ((dd S) + Dex.totalRewardsOff) :=
      hDw Dex.totalRewardsOff (by decide)
    rw [hTw]
    exact writeU64_readU64_self _ _
  have hMemFrame : MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, slot!⟩]) := by
    have hEqM : t.mem = (Contract.writeWords (md S) S.slots.sPre
        (Core.Impl.resolveMarketHandler.toUpdateNEv.fields 1 r0 0 out0).words).mem := by
      dsimp only [DslMultiWrite.writeWordsN] at hMemT
      rw [hMemT]
      funext a
      exact DslMultiWrite.writeWords_mem_congr (congrFun hDexNoop a)
    have vm := f₁.spanValid (Nat.le_of_eq s₁.symm)
    have hWriteSpan : ∀ (st : SvmState) (ws : Contract.Words),
        Contract.Fits Market.size.toNat ws →
        MemStackOr st (Contract.writeWords (md S) st ws) (inSpan (md S) Market.size) := by
      intro st ws hFits
      induction ws generalizing st with
      | nil => exact MemStackOr.refl _ _
      | cons f rest ih =>
        have hf := hFits f (List.mem_cons_self ..)
        have hNw := vm.field_noWrap (off := f.1) (w := 8) hf
        have hStep : MemStackOr st (st.writeU64 ((md S) + f.1) f.2) (inSpan (md S) Market.size) :=
          (WireAuto.CpiBufAuto.memStackOr_writeU64 f.2 hNw.2.1).weaken fun y hy => by
            unfold inSpan at hy ⊢
            have hAdd : ((md S) + f.1).toNat = (md S).toNat + f.1.toNat := hNw.1
            have h8 : (8 : UInt64).toNat = 8 := rfl
            omega
        exact hStep.trans_same (ih _ fun g hg => hFits g (List.mem_cons_of_mem _ hg))
    have hFrM := hWriteSpan S.slots.sPre _ (fun f hf => by
      have hf' := hFits1 f hf
      rwa [hMktData, hms] at hf')
    intro y hy
    rw [congrFun hEqM y]
    exact hFrM y fun hBad => hy (hBad.imp id fun hIn =>
      S.dataFootprint (i := ⟨1, slot!⟩) List.mem_cons_self (Nat.le_of_eq s₁.symm) y hIn)
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans hHandler
  have p : ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t :=
    ⟨constructive_local_step S (fun _ h => nomatch h) run hMemFrame (by svm_slots_writable) funded, run⟩
  obtain ⟨_, _, m2, _, hm2, _, _, _, _, _, _, _, hNz⟩ :=
    (AbstractSimpleSpecs.resolveMarket_effect S.bounds funded.existing hHandler).1
  have hmEq : m2 = m := Option.some.inj (hm2.symm.trans hm)
  subst m2
  obtain ⟨_, m', _, found, _, read⟩ := hNz pnl
  have hMinEq : min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl =
      if (Market.readBytes m.data).realizedPool < (Market.readBytes m.data).totalPosPnl
      then (Market.readBytes m.data).realizedPool else (Market.readBytes m.data).totalPosPnl :=
    UInt64.toNat_inj.mp ((UInt64ArithAuto.toNat_min _ _).trans (Core.Kernels.Specs.minU_toNat _ _).symm)
  exact ⟨t, m', p, found, read.trans (by simp [resolved, hMinEq])⟩

end Op16

/-! ## Non-vacuity: one concrete chain on which the crank runs -/

/-- A program-owned DEX under the zero key: magic `PDEX`, every other byte zero. -/
def witDex : ChainAcct := ⟨⟨0, 0, 0, 0⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩

/-- A drained wind-down market of `witDex`: magic `MKTP`, `status = 1`, `totalPosPnl = 1`, all else zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1,
  ⟨#[0x4D, 0x4B, 0x54, 0x50, 1] ++ Array.replicate 187 0 ++ #[1] ++ Array.replicate 271 0⟩, false⟩

/-- The two accounts at slot `1`. -/
def witChain : Chain := WitnessAuto.mkChain 1 [witDex, witMkt]

/-- `witMkt` meets every market premise of `op16_resolveMarket_constructive`. -/
theorem witMkt_drained : witMkt.data.size = Market.size.toNat ∧ byteArrayReadU32 witMkt.data 0 = MAGIC_MARKET ∧
    (Market.readBytes witMkt.data).dex = witDex.key ∧ (Market.readBytes witMkt.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes witMkt.data).oiLong = 0 ∧ (Market.readBytes witMkt.data).oiShort = 0 ∧
    (Market.readBytes witMkt.data).rawBasisLong = 0 ∧ (Market.readBytes witMkt.data).rawBasisShort = 0 ∧
    (Market.readBytes witMkt.data).activeLegs = 0 ∧ (Market.readBytes witMkt.data).totalPosPnl ≠ 0 := by
  decide +kernel

/-- `op16_resolveMarket_constructive` applies to `witChain`: the crank is a real successful run that commits
    `status = STATUS_RESOLVED` with the payout ratio `0 / 1` (the pool is empty). -/
theorem resolveMarket_witness : ∃ t m', Core.dispatch ACC_MEM_LO
    (serializeTx witChain (resolveMetas witDex.key witMkt.key) [] ⟨#[16]⟩ witMkt.owner) = .ok () t ∧
    (commitTx witChain (resolveMetas witDex.key witMkt.key) [] t).accts witMkt.key = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedDen = 1 := by
  obtain ⟨size, magic, link, wd, z1, z2, z3, z4, z5, pnl⟩ := witMkt_drained
  obtain ⟨t, m', p, found, read⟩ := op16_resolveMarket_constructive (P := witPolicy) (c := witChain)
    (dex := witDex.key) (mkt := witMkt.key) (ix := ⟨#[16]⟩) (pid := witMkt.owner) (d := witDex) (m := witMkt)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ (by
      unfold Funded
      decide +kernel) ⟨by decide, rfl⟩ rfl rfl
    (by decide +kernel) (by decide +kernel) rfl rfl size magic link wd z1 z2 z3
    z4 z5 pnl
  exact ⟨t, m', p.run, found, read ▸ rfl, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreWindDownOpsFwd
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespaces ["Percolator.Verify.PromiseCoreWindDownCranksFwd.",
    "Percolator.Verify.PromiseCoreWindDownOpsFwd."]
