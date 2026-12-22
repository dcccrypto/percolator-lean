import Percolator.Insurance.Proofs.InsuranceExitFwd

/-!
# Percolator.Insurance.Proofs.InsuranceDelayedExitFwd

Kernel-pure end-to-end queued exit liveness (`Exit` / `DelayedExitLive`) directly over REAL
compiled `Percolator.InsuranceModule.dispatch`:
`Op 4 RequestWithdraw` → slot progression `slot2 ≥ c.slot + delay` → `Op 2 Withdraw` under
`CoreAccepts` (with ZERO `Percolator.Core` import).
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseInsBufDelayedExitFwd

private theorem wd_poolNav_eq (c : Chain) (pool mkt : Pubkey) :
    requestCash c pool mkt = insPoolNav c pool mkt := rfl

private theorem wd_patch4_recView {bs : ByteArray} {nPend nReq nUnl nCap : UInt64}
    (hSz : bs.size = InsRecOff.size.toNat) :
    let b1 := patch bs 88 (u64ToLeBytes nPend)
    let b2 := patch b1 112 (u64ToLeBytes nReq)
    let b3 := patch b2 96 (u64ToLeBytes nUnl)
    let b4 := patch b3 120 (u64ToLeBytes nCap)
    InsReceiptView.readBytes b4 =
      { InsReceiptView.readBytes bs with
        pending := nPend, requestSlot := nReq, unlock := nUnl, exitCap := nCap } := by
  intro b1 b2 b3 b4
  have s0 : bs.size = 136 := by simpa [InsRecOff.size] using hSz
  have s1 : b1.size = 136 := by simp [b1, patch_size, s0]
  have s2 : b2.size = 136 := by simp [b2, patch_size, s1]
  have s3 : b3.size = 136 := by simp [b3, patch_size, s2]
  have h4_0 : byteArrayReadU32 b4 0 = byteArrayReadU32 bs 0 := by
    rw [patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide),
      patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide)]
  have h4_4 : byteArrayReadU32 b4 4 = byteArrayReadU32 bs 4 := by
    rw [patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide),
      patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide)]
  have h4_8 : byteArrayReadU64 b4 8 = byteArrayReadU64 bs 8 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_16 : byteArrayReadPubkey b4 16 = byteArrayReadPubkey bs 16 := by
    rw [patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
      patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide)]
  have h4_48 : byteArrayReadPubkey b4 48 = byteArrayReadPubkey bs 48 := by
    rw [patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
      patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide)]
  have h4_80 : byteArrayReadU64 b4 80 = byteArrayReadU64 bs 80 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_88 : byteArrayReadU64 b4 88 = nPend := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := bs) (off := 88) (v := nPend) (by omega)
  have h4_96 : byteArrayReadU64 b4 96 = nUnl := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b2) (off := 96) (v := nUnl) (by omega)
  have h4_104 : byteArrayReadU64 b4 104 = byteArrayReadU64 bs 104 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_112 : byteArrayReadU64 b4 112 = nReq := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (ba := b1) (off := 112) (v := nReq) (by omega)
  have h4_120 : byteArrayReadU64 b4 120 = nCap :=
    Contract.byteArrayReadU64_patch_u64 (ba := b3) (off := 120) (v := nCap) (by omega)
  have h4_128 : byteArrayReadU64 b4 128 = byteArrayReadU64 bs 128 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  unfold InsReceiptView.readBytes
  simp only [InsReceiptView.magicOff, InsReceiptView.bucketOff, InsReceiptView.sharesOff,
    InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff,
    InsReceiptView.pendingOff, InsReceiptView.unlockOff, InsReceiptView.startSlotOff,
    InsReceiptView.requestSlotOff, InsReceiptView.exitCapOff, InsReceiptView.minSharesOff,
    UInt64.reduceToNat]
  rw [h4_0, h4_4, h4_8, h4_16, h4_48, h4_80, h4_88, h4_96, h4_104, h4_112, h4_120, h4_128]

/-- Abstract step-2 helper: parameterized over an arbitrary post-request chain `c1` so the
    kernel never unfolds `runIns` while checking `withdraw_live` on `{ c1 with slot := slot2 }`. -/
private theorem delayed_exit_step2
    {c c1 : Chain} {pid pool receipt owner dex mkt dest mint vault tok core : Pubkey}
    {reqShares slot2 : UInt64} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (SWd : LocalTxSetup c (Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core)
      [owner] (Audit.withdrawIx reqShares) pid)
    (hLiveWd : InsLive c (Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core))
    (hPool : PoolBound c pid pool core dex mkt mint)
    (hRec : RecBound c pid receipt pool owner)
    (hReqPos : 0 < reqShares)
    (hReqLe : reqShares ≤ (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares)
    (hShLe : (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares ≤
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares)
    (hSlot2Ge : c.slot + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay ≤ slot2)
    (hCd2 : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).depositSlot.toNat +
        (InsPoolView.readBytes (c.acctOrEmpty pool).data).cooldown.toNat ≤ slot2.toNat)
    (hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hC1Other : ∀ k, k ≠ receipt → c1.accts k = c.accts k)
    (hRec1Meta : (c1.acctOrEmpty receipt).owner = (c.acctOrEmpty receipt).owner ∧
      (c1.acctOrEmpty receipt).data.size = (c.acctOrEmpty receipt).data.size ∧
      (c1.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports)
    (hRec1View : InsReceiptView.readBytes (c1.acctOrEmpty receipt).data =
      requestedReceipt c pool mkt reqShares (InsReceiptView.readBytes (c.acctOrEmpty receipt).data))
    (hPosHyp : 0 < insWithdrawPayout { c1 with slot := slot2 } pool receipt mkt reqShares →
      WithdrawPayPre { c1 with slot := slot2 } pid pool dex mkt dest mint vault tok core
        (insWithdrawPayout { c1 with slot := slot2 } pool receipt mkt reqShares) cpi linked) :
    let wdMs := Audit.withdrawMetas pool receipt owner dex mkt dest mint vault tok core
    let wdIx := Audit.withdrawIx reqShares
    let c2 := { c1 with slot := slot2 }
    insCpiOkL c2 pid wdMs [owner] wdIx cpi linked = true ∧
    WithdrawSettled c2 (runInsCpiL c2 pid wdMs [owner] wdIx cpi linked) pool receipt dex mkt dest vault
      (insWithdrawPayout c2 pool receipt mkt reqShares)
      (withdrawnPool reqShares (InsPoolView.readBytes (c.acctOrEmpty pool).data))
      (withdrawnReceipt (InsPoolView.readBytes (c.acctOrEmpty pool).data) reqShares
        (requestedReceipt c pool mkt reqShares (InsReceiptView.readBytes (c.acctOrEmpty receipt).data))) := by
  intro wdMs wdIx c2
  have hC2Other (k : Pubkey) (hk : k ≠ receipt) : c2.acctOrEmpty k = c.acctOrEmpty k := by
    simp [c2, Chain.acctOrEmpty, hC1Other k hk]
  have hC2Rec : c2.acctOrEmpty receipt = c1.acctOrEmpty receipt := rfl
  have hRec2View : InsReceiptView.readBytes (c2.acctOrEmpty receipt).data =
      requestedReceipt c pool mkt reqShares (InsReceiptView.readBytes (c.acctOrEmpty receipt).data) :=
    hRec1View
  have hSWd2 : LocalTxSetup c2 wdMs [owner] wdIx pid := by
    refine ⟨?_, SWd.count, SWd.packet, SWd.keys⟩
    intro m hm
    by_cases hmr : m.key = receipt
    · rw [hmr, hC2Rec, hRec1Meta.2.1]
      exact hmr ▸ SWd.sizes m hm
    · rw [hC2Other m.key hmr]
      exact SWd.sizes m hm
  have hLive2 : InsLive c2 wdMs := by
    intro k hk a ha
    by_cases hkr : k = receipt
    · subst hkr
      have haEq : a = c2.acctOrEmpty k := by simp [Chain.acctOrEmpty, ha]
      rw [haEq, hC2Rec, hRec1Meta.2.2]
      exact hRecLive
    · have ha' : c.accts k = some a := by
        simpa [c2, hC1Other k hkr] using ha
      exact hLiveWd k hk a ha'
  have hNeRec (k : Pubkey) (hk : k ∈ [pool, owner, dex, mkt, dest, mint, vault, tok, core]) :
      k ≠ receipt := by
    have hNd := SWd.keys
    simp only [Audit.withdrawMetas, Audit.depositMetas, List.map_cons, List.nodup_cons, List.mem_cons] at hNd
    intro hEq
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h | h | h | h
    · exact hNd.1 (.inl h.symm)
    all_goals exact hNd.2.1 (by simp [h])
  have hPool2 : PoolBound c2 pid pool core dex mkt mint := by
    unfold PoolBound
    rw [hC2Other pool (hNeRec pool (by simp))]
    exact hPool
  have hRec2 : RecBound c2 pid receipt pool owner := by
    refine ⟨hRec1Meta.1.trans hRec.1, hRec1Meta.2.1.trans hRec.2.1, ?_, ?_, ?_⟩
    · rw [hRec2View]
      exact hRec.2.2.1
    · rw [hRec2View]
      exact hRec.2.2.2.1
    · rw [hRec2View]
      exact hRec.2.2.2.2
  have hPoolEq2 : InsPoolView.readBytes (c2.acctOrEmpty pool).data =
      InsPoolView.readBytes (c.acctOrEmpty pool).data := by
    rw [hC2Other pool (hNeRec pool (by simp))]
  have hWd2 := withdraw_live c2 pid pool receipt owner dex mkt dest mint vault tok core reqShares cpi linked
    hSWd2 hLive2 hPool2 hRec2 hReqPos
    (by
      rw [hRec2View]
      exact hReqLe)
    (by
      rw [hRec2View, hPoolEq2]
      exact hShLe)
    (by
      rw [hPoolEq2, hRec2View]
      exact hCd2)
    (by
      intro _
      rw [hRec2View]
      refine ⟨hReqPos, UInt64.le_refl _, hSlot2Ge⟩)
    hPosHyp
  obtain ⟨hWdOk, ⟨p', r', hP', hR', hPV, hRV⟩, hSettle4⟩ := hWd2
  rw [hPoolEq2] at hPV hRV
  rw [hRec2View] at hRV
  exact ⟨hWdOk, ⟨p', r', hP', hR', hPV, hRV⟩, hSettle4⟩

theorem delayed_exit_live : DelayedExitLive := by
  intro c pid pool receipt owner dex mkt dest mint vault tok core reqShares slot2 cpi linked
  dsimp only
  intro SReq hLiveReq SWd hLiveWd hPool hRec hDelayPos hPend0 hReqPos hReqLe hShLe
    hCapFit hSlotFit hSlot2Ge hCd2 hPosHyp
  let q : QueueShape := ⟨true, false, [], false, false⟩
  let reqMs := requestWithdrawMetas pool receipt owner mkt
  let reqIx := requestWithdrawIx reqShares
  obtain ⟨hTag4, hReqIxSz, hReqIxVal⟩ := wd_ix_read 4 reqShares
  change byteArrayRead reqIx 0 = 4 at hTag4
  change reqIx.size = 9 at hReqIxSz
  change byteArrayReadU64 reqIx 1 = reqShares at hReqIxVal
  have hTotPos : 0 < (poolOf c pool).totalShares := by
    have h1 := UInt64.lt_iff_toNat_lt.mp hReqPos
    have h2 := UInt64.le_iff_toNat_le.mp hReqLe
    have h3 := UInt64.le_iff_toNat_le.mp hShLe
    change reqShares.toNat ≤ (recOf c receipt).shares.toNat at h2
    change (recOf c receipt).shares.toNat ≤ (poolOf c pool).totalShares.toNat at h3
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hReqMsEq : reqMs = requestMetas pool receipt owner mkt q := rfl
  let S4 : StrictInput.Prefix 4 c (requestMetas pool receipt owner mkt q) [owner] reqIx pid :=
    StrictInput.Prefix.ofLocal 4 SReq
  have hR : RequestReady c pid pool receipt owner mkt reqIx := by
    refine ⟨hTag4, by omega, hPool.1, hPool.2.1, hPool.2.2.1, hPool.2.2.2.2.2.1,
      hDelayPos, hTotPos, hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2,
      ?_, ?_, ?_, hSlotFit⟩
    · change 0 < byteArrayReadU64 reqIx 1
      rw [hReqIxVal]
      exact hReqPos
    · change byteArrayReadU64 reqIx 1 ≤ (recOf c receipt).shares
      rw [hReqIxVal]
      exact hReqLe
    · change floorMulDiv (byteArrayReadU64 reqIx 1).toNat (requestCash c pool mkt).toNat
        (poolOf c pool).totalShares.toNat < 2 ^ 64
      rw [wd_poolNav_eq, wd_floorMulDiv_eq', hReqIxVal]
      exact hCapFit
  have hRef := request_refines (q := q) S4 hTag4
  have hWrRec : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true :=
    SReq.metaWritable ⟨1, by simp [requestWithdrawMetas]⟩ rfl
  have hEnReq : (requestContract c pid pool receipt owner mkt [owner] reqIx q).Enabled
      (fun _ _ => False) ⟨pid, requestMetas pool receipt owner mkt q, [owner]⟩ c.acctOrEmpty :=
    (request_enabled S4 hR).mpr ⟨hWrRec, List.mem_cons_self, hPend0⟩
  have hS4Ok : Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO S4.slots.sPre) = true :=
    hRef.1.mpr hEnReq
  have hPreEq : serializeTx c (requestMetas pool receipt owner mkt q) [owner] reqIx pid =
      S4.slots.sPre := rfl
  have hReqOk : insOk c pid reqMs [owner] reqIx = true := by
    unfold insOk
    rw [hReqMsEq, hPreEq]
    exact hS4Ok
  have hC1Accts : (runIns c pid reqMs [owner] reqIx).accts =
      (requestContract c pid pool receipt owner mkt [owner] reqIx q).commit
        ⟨pid, requestMetas pool receipt owner mkt q, [owner]⟩ c := by
    unfold runIns
    rw [hReqMsEq, hRef.2, hS4Ok]
    simp only [↓reduceIte]
  have hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0 := by
    cases hLk : c.accts receipt with
    | none =>
      have hSz := hRec.2.1
      simp [Chain.acctOrEmpty, hLk, InsRecOff.size] at hSz
    | some a =>
      simpa [Chain.acctOrEmpty, hLk] using hLiveReq receipt hWrRec a hLk
  have hEvReq := price S4 hR List.mem_cons_self hPend0 hWrRec
  have hAppEq :
      (requestContract c pid pool receipt owner mkt [owner] reqIx q).apply c.acctOrEmpty receipt =
        { c.acctOrEmpty receipt with
          data :=
            let r1 := requested c pool mkt reqIx (recOf c receipt)
            let b1 := patch (c.acctOrEmpty receipt).data 88 (u64ToLeBytes r1.pending)
            let b2 := patch b1 112 (u64ToLeBytes r1.requestSlot)
            let b3 := patch b2 96 (u64ToLeBytes r1.unlock)
            patch b3 120 (u64ToLeBytes r1.exitCap) } ∧
      (∀ k, k ≠ receipt →
        (requestContract c pid pool receipt owner mkt [owner] reqIx q).apply c.acctOrEmpty k =
          c.acctOrEmpty k) := by
    unfold requestContract Query.Update.model
    rw [hEvReq]
    unfold Query.Update.contract
    have hKey : (requestInput c pid pool receipt owner mkt [owner] reqIx q).key
        (requestAction (poolOf c pool).kind).target = receipt := rfl
    rw [hKey]
    refine ⟨?_, ?_⟩
    · simp only [requestFields, queueFields, Contract.words, Contract.apply, ↓reduceIte]
      rfl
    · intro k hk
      simp only [requestFields, queueFields, Contract.words, Contract.apply, hk, ↓reduceIte]
  have hC1Other (k : Pubkey) (hk : k ≠ receipt) :
      (runIns c pid reqMs [owner] reqIx).accts k = c.accts k := by
    rw [hC1Accts]
    unfold Contract.commit
    by_cases hw : metaIsWritable (requestMetas pool receipt owner mkt q) k = true
    · simp only [hw, ↓reduceIte, hAppEq.2 k hk]
      cases hLk : c.accts k with
      | none => simp [Chain.acctOrEmpty, hLk]
      | some a =>
        have hL := hLiveReq k hw a hLk
        simp [Chain.acctOrEmpty, hLk, beq_false_of_ne hL]
    · simp [hw]
  have hC1Rec : (runIns c pid reqMs [owner] reqIx).accts receipt =
      some ((requestContract c pid pool receipt owner mkt [owner] reqIx q).apply
        c.acctOrEmpty receipt) := by
    rw [hC1Accts]
    simp only [Contract.commit, hWrRec, ↓reduceIte, hAppEq.1, beq_false_of_ne hRecLive,
      Bool.false_eq_true]
  have hC1RecAcct : (runIns c pid reqMs [owner] reqIx).acctOrEmpty receipt =
      (requestContract c pid pool receipt owner mkt [owner] reqIx q).apply c.acctOrEmpty receipt := by
    simp [Chain.acctOrEmpty, hC1Rec]
  have hRec1Meta :
      ((runIns c pid reqMs [owner] reqIx).acctOrEmpty receipt).owner = (c.acctOrEmpty receipt).owner ∧
      ((runIns c pid reqMs [owner] reqIx).acctOrEmpty receipt).data.size = (c.acctOrEmpty receipt).data.size ∧
      ((runIns c pid reqMs [owner] reqIx).acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports := by
    rw [hC1RecAcct, hAppEq.1]
    simp [patch_size]
  have hRec1View : InsReceiptView.readBytes ((runIns c pid reqMs [owner] reqIx).acctOrEmpty receipt).data =
      requestedReceipt c pool mkt reqShares (InsReceiptView.readBytes (c.acctOrEmpty receipt).data) := by
    rw [hC1RecAcct, hAppEq.1, wd_patch4_recView hRec.2.1]
    unfold requestedReceipt requested
    have hIx : ixReq reqIx = reqShares := hReqIxVal
    rw [hIx, wd_poolNav_eq, wd_floorMulDiv_eq']
    rfl
  exact ⟨hReqOk, delayed_exit_step2 (c1 := runIns c pid reqMs [owner] reqIx)
    SWd hLiveWd hPool hRec hReqPos hReqLe hShLe hSlot2Ge hCd2 hRecLive
    hC1Other hRec1Meta hRec1View hPosHyp⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
