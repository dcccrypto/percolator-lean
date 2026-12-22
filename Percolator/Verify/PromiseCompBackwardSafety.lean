import Percolator.Verify.AbstractInsuranceSpecs
import Percolator.Verify.PromiseVaultLp
import Percolator.Verify.PromiseVaultWithdrawStack

/-!
# Companion backward safety (`#200` items 1, 2, 14)

Each theorem reads a safety fact out of ONE successful run of a compiled companion handler. Accounts are the
handler's own (its parse and `nextCursor` chain at the entry state `s`), and every later state is named by the
handler step that produced it, from `s` to the final state `t`. No layout or CPI-contract premise is assumed.
The vault payout bound takes one entry premise on `s.stackSp` (`PromiseVaultWithdrawStack.withdraw_room`).
-/

namespace Percolator.Verify.PromiseCompBackwardSafety

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator.InsuranceModule Percolator.Verify.AbstractInsuranceSpecs
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultLp Percolator.Verify.AbstractCompanionSuite

local macro "pstep " h:ident : tactic => `(tactic| obtain ⟨_, -, $h⟩ := bind_pureM_ok $h)

/-- **Insurance / Buffer `Withdraw` enforces `minPayout`.** A successful `handleWithdrawK` (either pool kind) is this
    chain of its own steps: the single clock read `s → s1`, the cooldown and queue cap checks, the pro-rata `live`
    payout on the market `cash` read at `s`, the pool and receipt word writes (`s1 → mid`), and then the Core withdraw
    CPI and event log `mid → t`. The CPI (run only when `payout > 0`) and the event carry
    `payout = min live capLimit`, which is `≥ minPayout`. -/
theorem handleWithdrawK_minPayout_enforced {kind : UInt8} {input : Ptr} {s t : SvmState}
    (run : handleWithdrawK kind input s = .ok () t) :
    insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      ∃ (curSlot capLimit live : UInt64) (s1 : SvmState) (plan : InsuranceModule.WithdrawPlan),
        let burn := s.readU64 (ix.ptr + 1)
        let curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares)
        let oldMin := s.readU64 (receipt.dataPtr + InsRecOff.minShares)
        let shares := s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
        let cd := s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots)
        let depSlot := s.readU64 (receipt.dataPtr + InsRecOff.lastDepositSlot)
        let delay := s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)
        let pending := s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)
        let reqSlot := s.readU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot)
        let exitCap := s.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout)
        let unlockSlot := s.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        let newRec := curSh - burn
        let newPend := if delay > 0 then pending - burn else pending
        let cash :=
          if (decide (accOwner s mkt = accKey s percProg) &&
              decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
            (if (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET &&
                s.readU64 (mkt.dataPtr + MktOff.marketId) == s.readU64 (pool.dataPtr + InsPoolOff.marketId))
              then s.readU64 (mkt.dataPtr + poolCashOff kind) else 0)
          else 0
        let payout := if live ≤ capLimit then live else capLimit
        let mid := AbstractInsuranceSpecs.Kit.withdrawMidState s1 pool receipt plan
        InsuranceModule.getClockSlot s = .ok curSlot s1 ∧
        (0 < cd.toNat → depSlot.toNat + cd.toNat < 2 ^ 64 ∧ depSlot.toNat + cd.toNat ≤ curSlot.toNat) ∧
        (delay = 0 → capLimit = 0xFFFFFFFFFFFFFFFF) ∧
        (0 < delay.toNat → 0 < pending.toNat ∧ burn.toNat ≤ pending.toNat ∧ unlockSlot.toNat ≤ curSlot.toNat ∧
          capLimit.toNat = MathSpecs.floorMulDiv burn.toNat exitCap.toNat pending.toNat) ∧
        0 < shares.toNat ∧ live.toNat = MathSpecs.floorMulDiv burn.toNat cash.toNat shares.toNat ∧
        plan.payout = payout ∧ plan.newTotSh = shares - burn ∧
        plan.newRecSh = newRec ∧
        plan.newMin = (if newRec == 0 then 0 else if oldMin ≤ newRec then oldMin else newRec) ∧
        plan.newPending = newPend ∧
        plan.newReqSlot = (if delay > 0 && newPend == 0 then 0 else reqSlot) ∧
        plan.newUnlock = (if delay > 0 && newPend == 0 then 0 else unlockSlot) ∧
        plan.newCap = (if delay > 0 then (if newPend == 0 then 0 else exitCap - capLimit) else exitCap) ∧
        (if ix.len >= 17 then s.readU64 (ix.ptr + 9) else 0) ≤ payout ∧
        (0 < payout →
          (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (vaultPda + ABI.accIsWritableOffset) != 0) = true ∧
          (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId)) ∧
        (do
          if payout > 0 then
            let accs7 ← stackAlloc 56
            storeU64 accs7 0 dex
            storeU64 accs7 8 mkt
            storeU64 accs7 16 pool
            storeU64 accs7 24 destTok
            storeU64 accs7 32 mint
            storeU64 accs7 40 vaultPda
            storeU64 accs7 48 tokProg
            cpiWithdrawInsurance percProg accs7 payout mkt.keyPtr (pool.dataPtr + InsPoolOff.cooldownSlots)
              (pool.dataPtr + InsPoolOff.withdrawDelaySlots) (s.readU8 (pool.dataPtr + InsPoolOff.bump))
              (poolWithdrawOp kind) (poolTag kind)
          log64 EVT_INS_WITHDRAW burn payout (shares - burn) cash) mid = .ok () t := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, _, _, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, rd, curSlot, capLimit, livePayout, s1, plan,
    hR, hClk, hP, hAfter⟩ := AbstractInsuranceSpecs.Kit.withdrawKPeel run
  have hPay : plan.payout = if livePayout ≤ capLimit then livePayout else capLimit := by
    rw [hP.planEq]
    rfl
  have hTot : plan.newTotSh = s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) := by
    rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.totEq, hR.burnEq]
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, curSlot, capLimit, livePayout, s1, plan,
    hClk, fun hcd => hR.depEq ▸ hR.cdEq ▸ hP.cdOk (hR.cdEq.symm ▸ hcd),
    fun h0 => hP.capZero (hR.delayEq.trans h0),
    fun hd => by
      have := hP.capPos (hR.delayEq.symm ▸ hd)
      rwa [hR.pendEq, hR.burnEq, hR.unlockEq, hR.capEq] at this,
    hR.totEq ▸ hP.totPos,
    by rw [hP.liveEq, hR.burnEq, hR.insEq, hR.totEq],
    hPay, hTot,
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.curEq, hR.burnEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.curEq, hR.burnEq, hR.oldMinEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.reqSlotEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.unlockEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.capEq],
    hPay ▸ hR.minEq ▸ hP.minOk,
    fun hPos => by
      obtain ⟨hD, hM, hDst, hV, hT⟩ := hP.gatesOk (hPay.symm ▸ hPos)
      exact ⟨hR.wDexEq ▸ hD, hR.wMktEq ▸ hM, hR.wDestEq ▸ hDst, hR.wVaultEq ▸ hV,
        of_decide_eq_true (hR.tokOkEq ▸ hT)⟩, ?_⟩
  dsimp only [InsuranceModule.withdrawAfter] at hAfter
  rwa [hPay, hTot, hR.burnEq, hR.insEq, hR.bumpEq] at hAfter

set_option hygiene false in
/-- Shared head of the vault handlers: `parseIxOnly`, the count guard, the `receipt` and `owner` cursors. -/
local macro "pvHead " run:ident : tactic => `(tactic| (
  obtain ⟨⟨n, vault, ix, prog⟩, hp, $run⟩ := bind_pureM_ok $run
  dsimp -zeta only at $run:ident
  obtain ⟨hn, $run⟩ := SvmPeel.bind_require_ok $run
  obtain ⟨receipt, h1, $run⟩ := bind_pureM_ok $run
  obtain ⟨owner, h2, $run⟩ := bind_pureM_ok $run))

/-- Delayed burns get exactly the receipt's prorated cap when the live claim covers it. -/
def QueuePrice (s : SvmState) (r : Ptr) (delay burn live slot out : UInt64) : Prop :=
  let pending := s.readU64 (r + PvRecOff.pendingWithdrawShares)
  let cap := burn.toNat * (s.readU64 (r + PvRecOff.exitCapPayout)).toNat / pending.toNat
  out ≤ live ∧ (delay = 0 → out = live) ∧ (0 < delay →
    0 < pending ∧ burn ≤ pending ∧ s.readU64 (r + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
    out.toNat = min live.toNat cap ∧ (cap ≤ out.toNat ↔ cap ≤ live.toNat))

private theorem queue_room {cap burn shares live : UInt64} {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 burn cap shares s = .ok live t) : 8 ≤ t.stackSp.toNat := by
  rcases (Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h).2.2.1 with sp | sp
  · rw [sp]
    omega
  · have fits : (8 : UInt64).toNat ≤ s.stackSp.toNat := Nat.le_trans (by decide) room
    rw [sp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)]
    change 8 ≤ s.stackSp.toNat - 8
    omega

/-- **Vault `Withdraw` pays at most the pro-rata share of spot equity.** The conclusion is the handler's own chain
    of steps from `s` to `t`. `withdrawQuery` reads all 18 fixed-account fields `a` at `s`, `withdrawClock` runs the
    clock read `s → c`, the market-context frame `c → navIn`, `loadFreshPvNav` (`navIn → spotIn` with
    `capNav = equityOf spotIn`), and live-spot alignment (`spotIn → priceIn`). `withdrawComputeRun` runs
    `priceIn → queueOut` (via `live` at `queueIn`), computes the exact `WithdrawPlan` `b` (pending-share, supply,
    accrual, and receipt updates), enforces `QueuePrice` at `s`, writes vault and receipt via
    `withdrawVaultWrites`/`withdrawReceiptWrites` (`queueOut → afterWrites → mid`), and from `mid` runs the Core
    `WithdrawCollateral` CPI for exactly `b.payout` (only when `b.payout > 0`) and the exit gate. `hSp` is the only
    premise besides the run: the entry stack pointer leaves `304 + 8 * n` bytes, `n` the account count at `input`
    (the model's `stackAlloc` never fails, and the live-spot check may run one `8`-byte division per trailing
    market). -/
theorem handleWithdrawVault_payout_le_spot_equity {input : Ptr} {s t : SvmState}
    (hSp : 304 + 8 * (s.readU64 input).toNat ≤ s.stackSp.toNat) (run : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner destTok dex pfl auth mint dexVault tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (prog mktStart mCtx : Ptr) (slot nMk cap capNav nav live : UInt64)
      (a : PercolatorVault.WithdrawRead) (b : PercolatorVault.WithdrawPlan)
      (c navIn spotIn priceIn queueIn queueOut afterWrites mid : SvmState),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok owner s ∧ owner.nextCursor s = .ok destTok s ∧ destTok.nextCursor s = .ok dex s ∧
      dex.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧ auth.nextCursor s = .ok mint s ∧
      mint.nextCursor s = .ok dexVault s ∧ dexVault.nextCursor s = .ok tokProg s ∧
      tokProg.nextCursor s = .ok percProg s ∧
      let v := vault.dataPtr
      let r := receipt.dataPtr
      let pend := s.readU64 (r + PvRecOff.pendingWithdrawShares)
      let burn := s.readU64 (ix.ptr + 1)
      let shares := s.readU64 (v + PvOff.totalShares)
      let equity := equityOf pfl.dataPtr s
      withdrawQuery.run (withdrawCursor vault receipt owner destTok dex pfl auth mint dexVault tokProg percProg
        ix prog) s = .ok a s ∧
      PercolatorVault.getClockSlot s = .ok slot c ∧
      pvDepositMktCount v pfl (n - 1) c = .ok nMk c ∧
      (if n > 11 then percProg.nextCursor else pure 0) c = .ok mktStart c ∧
      (do let m ← stackAlloc 24
          storeU64 m 0 mktStart
          storeU64 m 8 percProg.keyPtr
          storeU64 m 16 nMk
          pure m) c = .ok mCtx navIn ∧
      loadFreshPvNav v pfl percProg mCtx slot 0 navIn = .ok (capNav, nav) spotIn ∧
      capNav.toNat = equityOf pfl.dataPtr spotIn ∧
      (s.stackSp.toNat ≤ pfl.dataPtr.toNat → pfl.dataPtr.toNat + PflOff.size.toNat < 2 ^ 64 → capNav = cap) ∧
      pvCheckDepositSpotAligned v pfl percProg mCtx true spotIn = .ok () priceIn ∧
      withdrawComputeRun a slot priceIn = .ok b queueOut ∧
      0 < burn ∧ burn ≤ shares ∧ cap.toNat = equity ∧
      Math.mulDiv64 burn cap shares priceIn = .ok live queueIn ∧
      live.toNat = burn.toNat * equity / shares.toNat ∧ b.payout.toNat ≤ equity ∧
      QueuePrice s r (s.readU64 (v + PvOff.withdrawDelaySlots)) burn live slot b.payout ∧
      b.newVaultPend = s.readU64 (v + PvOff.totalPendingShares) - (if burn ≥ pend then pend else burn) ∧
      b.newTotSh = shares - burn ∧
      b.newRecSh = s.readU64 (r + PvRecOff.shares) - burn ∧
      b.newCum = pvAccrueCum (s.readU64 (r + PvRecOff.cumShareSlots)) (s.readU64 (r + PvRecOff.shares))
        pend slot (s.readU64 (r + PvRecOff.lastAccrualSlot)) ∧
      b.newRecPend = (if burn ≥ pend then 0 else pend - burn) ∧
      ((withdrawVaultWrites a slot b).emit v
        ((withdrawReceiptWrites a slot b).emit r (pure ()))) queueOut = .ok () afterWrites ∧
      (if b.newRecSh == 0 then pvCloseReceipt receipt owner else pure ()) afterWrites = .ok () mid ∧
      (do if b.payout > 0 then
            let nBox ← stackAlloc 8
            storeU64 nBox 0 (if a.preIm == 0 then n - 11 else (n - 12) >>> 1)
            let nMkts ← loadU64 nBox 0
            SolanaM.require (nMkts ≤ MAX_LEGS) PErr.invalidParams
            SolanaM.require (n ≥ 11 + nMkts) Err.notEnoughAccountKeys
            let accs7 ← stackAlloc 56
            storeU64 accs7 0 dex
            storeU64 accs7 8 pfl
            storeU64 accs7 16 auth
            storeU64 accs7 24 destTok
            storeU64 accs7 32 mint
            storeU64 accs7 40 dexVault
            storeU64 accs7 48 tokProg
            if n > 11 && nMkts > 0 then
              let mktStart' ← percProg.nextCursor
              cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral b.payout vault.keyPtr a.bump 1 mktStart' nMkts
            else
              cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral b.payout vault.keyPtr a.bump 1 0 0
          pvRequireExitGate pfl.dataPtr b.payout) mid = .ok () t := by
  unfold handleWithdrawVault at run
  pvHead run
  (iterate 8 svm_peel_step_ext run)
  rename_i destTok h3 dex h4 pfl h5 auth h6 mint h7 dexVault h8 tokProg h9 percProg h10
  (iterate 11 pstep run)
  dsimp only [Query.CpiUpdate2.run, PercolatorVault.withdrawAction, PercolatorVault.withdrawCompute] at run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨a, sQ, hQ, run1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hsQ, _, _, _, _, _, haEq⟩ := withdrawQuery_run_ok hQ
  subst sQ
  have hBurn := congrArg PercolatorVault.WithdrawRead.burnSh haEq
  have hCurPend := congrArg PercolatorVault.WithdrawRead.curPend haEq
  have hTot := congrArg PercolatorVault.WithdrawRead.totSh haEq
  have hDel := congrArg PercolatorVault.WithdrawRead.delay haEq
  have hPend := congrArg PercolatorVault.WithdrawRead.pendingSh haEq
  have hCur := congrArg PercolatorVault.WithdrawRead.curSh haEq
  have hUnl := congrArg PercolatorVault.WithdrawRead.unlockSlot haEq
  have hCap := congrArg PercolatorVault.WithdrawRead.exitCap haEq
  have hAcc := congrArg PercolatorVault.WithdrawRead.lastAccrual haEq
  have hCum := congrArg PercolatorVault.WithdrawRead.cum haEq
  have hFree := congrArg PercolatorVault.WithdrawRead.freeCap haEq
  have hLock := congrArg PercolatorVault.WithdrawRead.lockedMm haEq
  dsimp only at hBurn hCurPend hTot hDel hPend hCur hUnl hCap hAcc hCum hFree hLock
  dsimp only [withdrawClock] at run1
  obtain ⟨slot, priceIn, hClk, run2⟩ := (bind_ok_iff ..).mp run1
  obtain ⟨slot', c, hClock, hClk⟩ := (bind_ok_iff ..).mp hClk
  replace hClk := SvmPeel.bind_loadU64_ok hClk
  unfold pvDepositMktCount at hClk
  obtain ⟨nMk, hMk, hClk⟩ := bind_pureM_ok hClk
  obtain ⟨mktStart, hMs, hClk⟩ := bind_pureM_ok (iteJoin hClk)
  obtain ⟨mCtx, navIn, hCtx, hClk⟩ := (bind_ok_iff ..).mp (show ((stackAlloc 24 >>= fun m =>
      storeU64 m 0 _ >>= fun _ => storeU64 m 8 _ >>= fun _ => storeU64 m 16 _ >>= fun _ => pure m) >>= _) c = _ by
    simp only [bind_assoc, pure_bind]
    exact hClk)
  replace hClk := SvmPeel.bind_loadU64_ok hClk
  (iterate 2 pstep hClk)
  obtain ⟨⟨capNav, nav⟩, spotIn, hNav, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨⟨⟩, priceIn', hSpot, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hClk
  obtain ⟨b, queueOut, hCompOrig, run3⟩ := (bind_ok_iff ..).mp run2
  have hComp := hCompOrig
  dsimp only [PercolatorVault.withdrawComputeRun] at hComp
  (iterate 3 pstep hComp)
  obtain ⟨_, hComp⟩ := SvmPeel.bind_checkedSub64_ok hComp
  obtain ⟨hb, hComp⟩ := SvmPeel.bind_require_ok hComp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hCapFit, hComp⟩ := SvmPeel.bind_checkedAdd64_ok hComp
  obtain ⟨live, queueIn, hLive, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hD1, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨hD2, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨hD3, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨usedCap, _, hUsed, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hbEq, rfl⟩ := (pure_ok_iff ..).mp hComp
  rw [withdrawWrites_bind] at run3
  obtain ⟨⟨⟩, afterWrites, hW, run4⟩ := (bind_ok_iff ..).mp run3
  dsimp only [PercolatorVault.withdrawAfter] at run4
  obtain ⟨⟨⟩, mid, hMid, run5⟩ := (bind_ok_iff ..).mp (iteJoinPure run4)
  have hCapNav : capNav.toNat = equityOf (AccountView.dataPtr pfl) spotIn := (freshNav hNav).1
  rw [hFree, hLock] at hCapFit hLive
  rw [hBurn, hTot] at hb hLive
  have hCapEq : (s.readU64 (AccountView.dataPtr pfl + PflOff.capital) +
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat =
      equityOf (AccountView.dataPtr pfl) s := MathAuto.toNat_add_eq hCapFit
  have hSh := UInt64.le_trans hb.1.1.2 hb.1.2
  have room := PromiseVaultWithdrawStack.withdraw_room hSp hp (decide_eq_true_eq.mp hn) hClock hMk hCtx hNav hSpot
  have hEq : live.toNat = (s.readU64 (ix.ptr + 1)).toNat * equityOf (AccountView.dataPtr pfl) s /
      (s.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
    rw [← hCapEq]
    exact (Math.mulDiv64_ok_spec _ _ _ _ _ _ (Nat.le_trans (by decide) room) hLive).2.1
  have price : QueuePrice s (AccountView.dataPtr receipt) (s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots))
      (s.readU64 (ix.ptr + 1)) live slot b.payout := by
    rw [hbEq]
    unfold QueuePrice
    dsimp only [PercolatorVault.mkWithdrawPlan]
    simp only [hDel, hCur, hBurn, hPend, hCap, hUnl] at hD1 hD2 hD3 hUsed ⊢
    by_cases hd : s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) > 0
    · have hne : s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ≠ 0 := (UInt64.ne_of_lt hd).symm
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hne, false_or] at hD1 hD2 hD3
      have hNeed : pvNeedCap (s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots))
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)) (s.readU64 (ix.ptr + 1))
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)) = 1 := by
        unfold pvNeedCap
        simp [hd]
      rw [hNeed] at hUsed
      simp only [show ((1 : UInt64) != 0) = true from rfl, ↓reduceIte] at hUsed
      have hU := (Math.mulDiv64_ok_spec _ _ _ _ _ _ (queue_room room hLive) hUsed).2.1
      simp only [hd, ↓reduceIte]
      split
      all_goals grind
    · simp only [hd, ↓reduceIte]
      exact ⟨UInt64.le_refl _, fun _ => trivial, fun hpos => hpos.elim⟩
  have hPlan :
      b.newVaultPend = s.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)
          then s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) else s.readU64 (ix.ptr + 1)) ∧
      b.newTotSh = s.readU64 (vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      b.newRecSh = s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
      b.newCum = pvAccrueCum (s.readU64 (AccountView.dataPtr receipt + PvRecOff.cumShareSlots))
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)) slot
        (s.readU64 (AccountView.dataPtr receipt + PvRecOff.lastAccrualSlot)) ∧
      b.newRecPend = (if s.readU64 (ix.ptr + 1) ≥
          s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)
        then 0 else s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) -
          s.readU64 (ix.ptr + 1)) := by
    rw [hbEq]
    dsimp only [PercolatorVault.mkWithdrawPlan]
    rw [hCurPend, hBurn, hPend, hTot, hCur, hCum, hAcc]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hCapNavEq : s.stackSp.toNat ≤ (AccountView.dataPtr pfl).toNat →
      (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
      capNav = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) := by
    intro hDisj hFitPfl
    have hMem := PromiseVaultWithdrawStack.withdraw_nav_mem_above (by omega) hClock hCtx hNav
    have hWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
        spotIn.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
      have hAdd : (AccountView.dataPtr pfl + off).toNat = (AccountView.dataPtr pfl).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_mem_agree (by omega) fun x ⟨hx1, _⟩ => hMem x (by omega)
    apply UInt64.toNat_inj.mp
    rw [hCapNav, hCapEq]
    unfold equityOf
    rw [hWord PflOff.capital (by decide), hWord PflOff.totalLockedMm (by decide)]
  refine ⟨n, vault, receipt, owner, destTok, dex, pfl, auth, mint, dexVault, tokProg, percProg,
    ix, prog, mktStart, mCtx, slot, nMk,
    s.readU64 (AccountView.dataPtr pfl + PflOff.capital) + s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm),
    capNav, nav, live, a, b, c, navIn, spotIn, priceIn, queueIn, queueOut, afterWrites, mid,
    hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ, hClock, hMk, hMs, hCtx, hNav, hCapNav, hCapNavEq, hSpot, hCompOrig,
    hb.1.1.1, hSh, hCapEq, hLive, hEq,
    Nat.le_trans (hEq ▸ UInt64.le_iff_toNat_le.mp price.1)
      (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp hSh))),
    price, hPlan.1, hPlan.2.1, hPlan.2.2.1, hPlan.2.2.2.1, hPlan.2.2.2.2, hW, hMid, run5⟩

/-- **Vault `Withdraw`**: `owner` signed, and `receipt` is this program's `MAGIC_PVREC` of `vault` recording `owner`. -/
theorem pvWithdraw_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s prog ∧ s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
      readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s owner := by
  unfold handleWithdrawVault at run
  pvHead run
  (iterate 19 pstep run)
  dsimp only [Query.CpiUpdate2.run, PercolatorVault.withdrawAction] at run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨_, _, hQ, _⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hSig, hOwn, hMag, hVault, hRecOwn, _⟩ := withdrawQuery_run_ok hQ
  exact ⟨n, vault, receipt, owner, ix, prog, hp, h1, h2, hSig, hOwn, hMag, hVault, hRecOwn⟩

/-- **Vault `Deposit`**: `depositor` signed. An initialized receipt records its key. A fresh one must itself sign. -/
theorem pvDeposit_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleDepositVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt depositor : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok depositor s ∧ s.readU8 (depositor + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s prog ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) ≠ 0 →
        s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
        readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s depositor) := by
  unfold handleDepositVault at run
  pvHead run
  (iterate 17 pstep run)
  (iterate 14 svm_peel_step_ext run)
  refine ⟨n, vault, receipt, owner, ix, prog, hp, h1, h2, ‹_›, ‹_›, ?_⟩
  rcases (do_ite_ok_iff ..).mp run with ⟨hc, run⟩ | ⟨hc, run⟩
  · svm_peel_step_ext run
    exact ⟨fun _ => ‹_›, fun hn => absurd (beq_iff_eq.mp hc) hn⟩
  · (iterate 5 svm_peel_step_ext run)
    exact ⟨fun hz => absurd (beq_iff_eq.mpr hz) hc, fun _ => ⟨‹_›, ‹_›, ‹_›⟩⟩

/-- **Vault `CancelWithdraw`**: `owner` signed, and `receipt` is this program's `MAGIC_PVREC` recording `owner`. -/
theorem pvCancel_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s prog ∧
      s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
      readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s owner := by
  unfold handleCancelWithdrawVault at run
  obtain ⟨⟨vault, receipt, owner, ix, prog⟩, hp, run⟩ := bind_pureM_ok run
  dsimp only [Query.Update2.run, PercolatorVault.cancelAction] at run
  obtain ⟨_, _, run⟩ := bind_pureM_ok run
  obtain ⟨_, _, run, _⟩ := (bind_ok_iff ..).mp run
  have qBind : ∀ {α β} (q : Query CancelPos 1 α) (f : α → Query CancelPos 1 β) (p : Query.Cursor CancelPos),
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := fun _ _ _ => rfl
  simp only [cancelQuery, qBind, Query.check, Query.same, Query.writable, Query.signer,
    Query.specialize, Query.size, Query.tag, Query.word, Query.pure, Query.Key.ptr, Pure.pure] at run
  svm_peel_ext_all run
  exact ⟨vault, receipt, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- **LimitMatcher `CancelAll` (Op 4)**: `owner` signed, and `book` is this program's `MAGIC_MRET` recording `owner`. -/
theorem limitMatcher_cancelAll_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : LimitMatcher.handleCancelAll input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s book = readPubkey s prog ∧
      s.readU32 (book.dataPtr + LimitMatcher.BookOff.magic) = MAGIC_MRET ∧
      accKey s owner = readPubkey s (book.dataPtr + LimitMatcher.BookOff.owner) := by
  unfold LimitMatcher.handleCancelAll at run
  obtain ⟨⟨book, owner, ix, prog⟩, hp, run⟩ := bind_pureM_ok run
  dsimp only at run
  svm_peel_ext_all run
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompBackwardSafety."
