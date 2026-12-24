import Percolator.Verify.TypedVaultQueueNiDepApply
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) Prefix-to-Transfer-Tail Execution Witness -/

namespace Percolator.Verify.TypedVaultQueueNiDepTail

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem req_ok (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, hc, ↓reduceIte, SolanaM.pure]

theorem depPrefix_to_tail :
    ∃ sPost,
      PercolatorVault.dispatch ACC_MEM_LO vDepS0 =
        depositTransferTail (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
          (depPtr 6) (depPtr 7) (depPtr 8) 1000 sPost ∧
      MemStackOr vDepS0 sPost depFoot ∧ Plain vDepS0 sPost ∧
      StackRoom sPost 1480 ∧ (1480 : UInt64) < sPost.stackSp ∧
      sPost.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.totalShares) = 3004 := by
  obtain ⟨T, hV, hR, hD, hTok, hDx, hPf, hMn, hDv, hTp, hPc, hIx, hNm, hSl, hNav, hSpAl, hFrAl, hPAl⟩ :=
    depPricingTrace
  have hAlRoom : StackRoom T.aligned 8 := by
    rw [StackRoom, hSpAl]
    decide
  obtain ⟨q, sPre, hMul, hQNat, _, hStepMul, hMulMem, _⟩ :=
    mulDiv64_succeeds_full 1000 1502 1000 T.aligned (by decide) (by decide) hAlRoom
  have hQ : q = 1502 := UInt64.toNat_inj.mp (hQNat.trans (by decide))
  subst hQ
  have hFrMul : MemStackOr T.aligned sPre (fun _ => False) :=
    fun x hx => hMulMem x (fun hLo => hx (Or.inl hLo))
  have hFrPre : MemStackOr vDepS0 sPre (fun _ => False) := hFrAl.trans_same hFrMul
  have hPMul : Plain T.aligned sPre := (PlainM.mulDiv 1000 1502 1000 T.aligned 1502 sPre hAlRoom.1 hMul).1
  obtain ⟨sPost, hAppRun, hFrApp, hPApp, hSpApp, hTotPost⟩ := apply_dep_run hFrPre
  have hHi : 2000 ≤ STACK_MEM_HI.toNat := by decide
  have hSpPre : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 72 ≤ sPre.stackSp.toNat := by
    have h1 := hStepMul.1
    have h2 := hStepMul.2
    rw [hSpAl] at h1 h2
    have h64 : (STACK_MEM_HI - 64).toNat = STACK_MEM_HI.toNat - 64 := by decide
    omega
  have hRoomPost : StackRoom sPost 1480 := by
    rw [StackRoom, hSpApp]
    omega
  have hNzPost : (1480 : UInt64) < sPost.stackSp := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hSpApp]
    change 1480 < sPre.stackSp.toNat
    omega
  have hPkEq (p q : Ptr) (h : readPubkey vDepS0 p = readPubkey vDepS0 q) :
      pubkeyEq p q vDepS0 = .ok true vDepS0 :=
    (pubkeyEq_ok_iff p q true vDepS0 vDepS0).mpr ⟨by simp [h], rfl⟩
  have hNd (k : Fin 10) : PercolatorVault.requireNonDup (depPtr k.1) vDepS0 = .ok () vDepS0 :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(depSlotInfo k).1, rfl⟩
  have hCheckV : checkPvVault (depPtr 0) depPid vDepS0 = .ok () vDepS0 := by
    unfold checkPvVault
    rw [bind_ok (hPkEq _ _ (by rw [(depSlotInfo ⟨0, by decide⟩).2.2.2.2.1, depPidVal]
                               decide +kernel)), bind_ok (req_ok true _ _ rfl),
        bind_ok (show AccountView.dataLen (depPtr 0) vDepS0 = .ok PvOff.size vDepS0 from by
          change SvmStep.ok (vDepS0.readU64 (depPtr 0 + ABI.accDataLenOffset)) vDepS0 = _
          rw [(depSlotInfo ⟨0, by decide⟩).2.2.2.2.2.2]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel)),
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show loadU32 (AccountView.dataPtr (depPtr 0)) PvOff.magic vDepS0 = .ok MAGIC_PVAULT vDepS0 from by
          change SvmStep.ok (vDepS0.readU32 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 0)) vDepS0 = _
          rw [depU32 ⟨0, by decide⟩ 0 (by decide +kernel)]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel))]
    exact req_ok _ _ _ (by decide)
  have hTokOk : checkSplTokenProg (depPtr 8) vDepS0 = .ok () vDepS0 :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff (depPtr 8) PErr.invalidTokenProg vDepS0 vDepS0).mpr
      ⟨rfl, Or.inl (by change readPubkey vDepS0 (AccountView.keyPtr (depPtr 8)) = splTokenProgId
                       rw [(depSlotInfo ⟨8, by decide⟩).2.2.2.1]
                       decide +kernel)⟩
  have hParse0 : Input.parseIxOnly ACC_MEM_LO vDepS0 = .ok (10, depPtr 0, depIxSlice, depPid) vDepS0 := by
    have hp := depValid.parseIxOnly_valid
    rw [show UInt64.ofNat depSpecs.length = 10 from by decide +kernel] at hp
    exact hp
  have hN : T.n = 10 := congrArg Prod.fst (SvmStep.ok.inj (T.parse.symm.trans hParse0)).1
  have hRecR := T.receiptRun
  have hClkR := T.clockRun
  have hCntR := T.countRun
  have hCtxR := T.contextRun
  have hNavR := T.navRun
  have hSptR := T.spotRun
  simp only [hV, hR, hD, hPf, hSl, hN, hNm] at hRecR hClkR hCntR
  simp only [hV, hPf, hPc, hNm, hSl, hNav] at hCtxR hNavR hSptR
  have hRecMag : vDepS0.readU32 (AccountView.dataPtr (depPtr 1) + PvRecOff.magic) = MAGIC_PVREC :=
    (depU32 ⟨1, by decide⟩ 0 (by decide +kernel)).trans (by decide +kernel)
  have hCapAl : T.aligned.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.depositCap) = 0 := by
    have h1 := readU64_outside_writes hFrAl (p := AccountView.dataPtr (depPtr 0) + PvOff.depositCap)
      ⟨by decide +kernel, by decide +kernel⟩ (fun _ _ h => h)
    rw [h1]
    change vDepS0.readU64 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 144) = 0
    exact (depU64 ⟨0, by decide⟩ 144 (by decide +kernel)).trans (by decide +kernel)
  have hTotAl : T.aligned.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.totalShares) = 1502 := by
    have h1 := readU64_outside_writes hFrAl (p := AccountView.dataPtr (depPtr 0) + PvOff.totalShares)
      ⟨by decide +kernel, by decide +kernel⟩ (fun _ _ h => h)
    rw [h1]
    change vDepS0.readU64 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 152) = 1502
    exact (depU64 ⟨0, by decide⟩ 152 (by decide +kernel)).trans (by decide +kernel)
  have hDisp : PercolatorVault.dispatch ACC_MEM_LO vDepS0 =
      depositTransferTail (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
        (depPtr 6) (depPtr 7) (depPtr 8) 1000 sPost := by
    unfold PercolatorVault.dispatch
    rw [bind_ok hParse0]
    dsimp only
    rw [bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show loadU8 depIxSlice.ptr 0 vDepS0 = .ok 2 vDepS0 from congrArg (SvmStep.ok · vDepS0) depIxOp)]
    simp only [show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl,
      show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    unfold handleDepositVault
    rw [bind_ok hParse0]
    dsimp only
    rw [bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (depCursor 0 (by decide)), bind_ok (depCursor 1 (by decide)),
        bind_ok (depCursor 2 (by decide)), bind_ok (depCursor 3 (by decide)),
        bind_ok (depCursor 4 (by decide)), bind_ok (depCursor 5 (by decide)),
        bind_ok (depCursor 6 (by decide)), bind_ok (depCursor 7 (by decide)),
        bind_ok (depCursor 8 (by decide)),
        bind_ok (hNd ⟨0, by decide⟩), bind_ok (hNd ⟨1, by decide⟩), bind_ok (hNd ⟨2, by decide⟩),
        bind_ok (hNd ⟨3, by decide⟩), bind_ok (hNd ⟨4, by decide⟩), bind_ok (hNd ⟨5, by decide⟩),
        bind_ok (hNd ⟨6, by decide⟩), bind_ok (hNd ⟨7, by decide⟩), bind_ok (hNd ⟨8, by decide⟩),
        bind_ok (hNd ⟨9, by decide⟩),
        bind_ok (show AccountView.isSigner (depPtr 2) vDepS0 = .ok true vDepS0 from by
          change SvmStep.ok (vDepS0.readU8 (depPtr 2 + ABI.accIsSignerOffset) != 0) vDepS0 = _
          rw [(depSlotInfo ⟨2, by decide⟩).2.1]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel)),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (show AccountView.isWritable (depPtr 0) vDepS0 = .ok true vDepS0 from by
          change SvmStep.ok (vDepS0.readU8 (depPtr 0 + ABI.accIsWritableOffset) != 0) vDepS0 = _
          rw [(depSlotInfo ⟨0, by decide⟩).2.2.1]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel)),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (show AccountView.isWritable (depPtr 1) vDepS0 = .ok true vDepS0 from by
          change SvmStep.ok (vDepS0.readU8 (depPtr 1 + ABI.accIsWritableOffset) != 0) vDepS0 = _
          rw [(depSlotInfo ⟨1, by decide⟩).2.2.1]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel)),
        bind_ok (req_ok true _ _ rfl), bind_ok hCheckV,
        bind_ok (hPkEq _ _ (by rw [(depSlotInfo ⟨9, by decide⟩).2.2.2.1]
                               change _ = readPubkey vDepS0 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 8)
                               rw [depPub ⟨0, by decide⟩ 8 (by decide +kernel)]
                               decide +kernel)),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (hPkEq _ _ (by rw [(depSlotInfo ⟨4, by decide⟩).2.2.2.1]
                               change _ = readPubkey vDepS0 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 40)
                               rw [depPub ⟨0, by decide⟩ 40 (by decide +kernel)]
                               decide +kernel)),
        bind_ok (req_ok true _ _ rfl), bind_ok hTokOk,
        bind_ok (show loadU64 depIxSlice.ptr 1 vDepS0 = .ok 1000 vDepS0 from
          congrArg (SvmStep.ok · vDepS0) depIxAmt),
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (hPkEq _ _ (by rw [(depSlotInfo ⟨1, by decide⟩).2.2.2.2.1, depPidVal]
                               decide +kernel)),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (show AccountView.dataLen (depPtr 1) vDepS0 = .ok PvRecOff.size vDepS0 from by
          change SvmStep.ok (vDepS0.readU64 (depPtr 1 + ABI.accDataLenOffset)) vDepS0 = _
          rw [(depSlotInfo ⟨1, by decide⟩).2.2.2.2.2.2]
          exact congrArg (SvmStep.ok · vDepS0) (by decide +kernel)),
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show AccountView.lamports (depPtr 1) vDepS0 = .ok (depSpec ⟨1, by decide⟩).lamports vDepS0 from
          congrArg (SvmStep.ok · vDepS0) (depSlotInfo ⟨1, by decide⟩).2.2.2.2.2.1),
        bind_ok (req_ok _ _ _ (by decide +kernel)),
        bind_ok (show loadU32 (AccountView.dataPtr (depPtr 1)) PvRecOff.magic vDepS0 = .ok MAGIC_PVREC vDepS0 from
          congrArg (SvmStep.ok · vDepS0) hRecMag)]
    have hPkRecV : pubkeyEq (AccountView.dataPtr (depPtr 1) + PvRecOff.vault)
        (AccountView.keyPtr (depPtr 0)) vDepS0 = .ok true vDepS0 :=
      hPkEq _ _ (by change readPubkey vDepS0 (AccountView.dataPtr (depPtr 1) + UInt64.ofNat 8) = _
                    rw [depPub ⟨1, by decide⟩ 8 (by decide +kernel), (depSlotInfo ⟨0, by decide⟩).2.2.2.1]
                    decide +kernel)
    have hPkRecO : pubkeyEq (AccountView.dataPtr (depPtr 1) + PvRecOff.owner)
        (AccountView.keyPtr (depPtr 2)) vDepS0 = .ok true vDepS0 :=
      hPkEq _ _ (by change readPubkey vDepS0 (AccountView.dataPtr (depPtr 1) + UInt64.ofNat 40) = _
                    rw [depPub ⟨1, by decide⟩ 40 (by decide +kernel), (depSlotInfo ⟨2, by decide⟩).2.2.2.1]
                    decide +kernel)
    have hReadyEq : T.ready = vDepS0 := by
      unfold depositReceiptBranch at hRecR
      rw [hRecMag, ite_eq_right (by decide : ¬ ((MAGIC_PVREC == 0) = true)),
          bind_ok (req_ok _ _ _ (by decide)), bind_ok hPkRecV, bind_ok (req_ok true _ _ rfl),
          bind_ok hPkRecO, req_ok true _ _ rfl] at hRecR
      exact (SvmStep.ok.inj hRecR).2.symm
    rw [hReadyEq] at hClkR
    rw [ite_eq_right (by decide : ¬ ((MAGIC_PVREC == 0) = true)),
        bind_ok (req_ok _ _ _ (by decide)), bind_ok hPkRecV, bind_ok (req_ok true _ _ rfl),
        bind_ok hPkRecO, bind_ok (req_ok true _ _ rfl),
        bind_ok (show OracleAmmMatcher.ammOptIxU64 depIxSlice 17 9 vDepS0 = .ok 0 vDepS0 from rfl),
        bind_ok hClkR, bind_ok hCntR,
        ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
    have hCtxBody : (do
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 0
        storeU64 mCtx 8 (AccountView.keyPtr (depPtr 9))
        storeU64 mCtx 16 0
        pure mCtx) T.counted = .ok T.mCtx T.pre := by
      unfold Percolator.Verify.TypedVaultAmmRewards.pvNavCtx Percolator.Verify.TypedVaultAmmRewards.withNavCtx at hCtxR
      rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0)),
          bind_ok (show (Pure.pure (0 : UInt64) : SolanaM UInt64) T.counted = .ok 0 T.counted from rfl)] at hCtxR
      exact hCtxR
    have hLift : ∀ {α : Type} (k : Ptr → SolanaM α),
        (do let mCtx ← stackAlloc 24
            storeU64 mCtx 0 0
            storeU64 mCtx 8 (AccountView.keyPtr (depPtr 9))
            storeU64 mCtx 16 0
            k mCtx) T.counted = k T.mCtx T.pre := by
      intro α k
      have hEq : (do let mCtx ← stackAlloc 24
                     storeU64 mCtx 0 0
                     storeU64 mCtx 8 (AccountView.keyPtr (depPtr 9))
                     storeU64 mCtx 16 0
                     k mCtx) = (do let mCtx ← (do let mCtx ← stackAlloc 24
                                                  storeU64 mCtx 0 0
                                                  storeU64 mCtx 8 (AccountView.keyPtr (depPtr 9))
                                                  storeU64 mCtx 16 0
                                                  pure mCtx)
                                   k mCtx) := by
        simp only [bind_assoc, pure_bind]
      rw [hEq, bind_ok hCtxBody]
    rw [bind_ok (show (Pure.pure (0 : UInt64) : SolanaM UInt64) T.counted = .ok 0 T.counted from rfl),
        hLift, bind_ok hNavR]
    dsimp only
    rw [bind_ok hSptR, bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show loadU64 (AccountView.dataPtr (depPtr 0)) PvOff.depositCap T.aligned = .ok 0 T.aligned from
          congrArg (SvmStep.ok · T.aligned) hCapAl),
        bind_ok (show checkedAdd64 1000 1000 T.aligned = .ok 2000 T.aligned from rfl),
        ite_eq_right (by decide : ¬ ((0 : UInt64) > 0)),
        bind_ok (show loadU64 (AccountView.dataPtr (depPtr 0)) PvOff.totalShares T.aligned = .ok 1502 T.aligned from
          congrArg (SvmStep.ok · T.aligned) hTotAl)]
    rw [ite_eq_right (by decide : ¬ ((1502 : UInt64) == 0) = true),
        bind_ok (req_ok _ _ _ (by decide)), bind_ok hMul,
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show checkedAdd64 1502 1502 sPre = .ok 3004 sPre from rfl),
        bind_ok (show (Pure.pure ((1502 : UInt64), (3004 : UInt64)) : SolanaM (UInt64 × UInt64)) sPre =
          .ok (1502, 3004) sPre from rfl)]
    dsimp only
    rw [bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show pvApplyDepositReceipt (AccountView.dataPtr (depPtr 1)) (AccountView.dataPtr (depPtr 0))
          (MAGIC_PVREC != 0) 10 1000 1502 3004 sPre = .ok () sPost from hAppRun)]
    rfl
  exact ⟨sPost, hDisp, (fr_mono hFrPre (fun _ h => h.elim)).trans_same hFrApp,
    hPAl.trans (hPMul.trans hPApp), hRoomPost, hNzPost, hTotPost⟩

end Percolator.Verify.TypedVaultQueueNiDepTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepTail."
