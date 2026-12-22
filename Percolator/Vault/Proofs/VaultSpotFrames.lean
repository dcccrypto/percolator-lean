import Percolator.Vault.Proofs.VaultSpotCpi7
import Percolator.Verify.PromiseVaultWithdrawStack

/-!
# Percolator.Vault.Proofs.VaultSpotFrames

Reusable frame/preservation lemmas for `pvRequireExitGate`, `pvCloseReceipt`,
`loadFreshPvNav`, `pvCheckDepositSpotAligned`, `getClockSlot`, and `mulDiv64`
(including `PreservesCpiTrace`!), keeping every Vault S03 proof leaf `< 700 LOC`.
-/
namespace Percolator.Vault.Proofs.SpotFrames

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.SpotCpiBase
open Percolator.Vault.Proofs.SpotCpi7
open Percolator.Verify Percolator.Verify.PromiseVaultWithdrawStack

theorem pvRequireExitGate_ok_eq {fData payout : UInt64} {s t : SvmState}
    (hRun : pvRequireExitGate fData payout s = .ok () t) : t = s := by
  unfold pvRequireExitGate at hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, s1, hAdd, hReq⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    unfold checkedAdd64 at hAdd
    obtain ⟨_, s0, hR, hP⟩ := (bind_ok_iff ..).mp hAdd
    unfold SolanaM.require at hR
    split at hR
    · obtain ⟨_, rfl⟩ := SvmStep.ok.inj hR
      exact ((pure_ok_iff ..).mp hP).2
    · cases hR
  subst hs1
  unfold SolanaM.require at hReq
  split at hReq
  · exact (SvmStep.ok.inj hReq).2.symm
  · cases hReq

theorem checkedAdd64_ok_spec {a b z : UInt64} {s t : SvmState}
    (h : checkedAdd64 a b s = .ok z t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ z = a + b ∧ t = s := by
  unfold checkedAdd64 at h
  obtain ⟨hOk, hP⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
  have hGe : a ≤ a + b := by simpa using hOk
  have hGeN := UInt64.le_iff_toNat_le.mp hGe
  rw [UInt64.toNat_add] at hGeN
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  by_cases hLt : a.toNat + b.toNat < 2 ^ 64
  · exact ⟨hLt, rfl, rfl⟩
  · exfalso
    have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have h1 : a.toNat + b.toNat = 2 ^ 64 + (a.toNat + b.toNat - 2 ^ 64) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    omega

theorem checkedSub64_ok_spec {a b err z : UInt64} {s t : SvmState}
    (h : checkedSub64 a b err s = .ok z t) :
    b ≤ a ∧ z = a - b ∧ t = s := by
  unfold checkedSub64 at h
  obtain ⟨hOk, hP⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
  exact ⟨by simpa using hOk, rfl, rfl⟩

theorem zeroWords_writeBox (base : Ptr) :
    ∀ (off nWords : UInt64) (s t : SvmState),
      base.toNat + off.toNat + 8 * nWords.toNat < 2 ^ 64 →
      zeroWords base off nWords s = .ok () t →
      WriteBox (base.toNat + off.toNat) (base.toNat + off.toNat + 8 * nWords.toNat) s t := by
  intro off nWords
  induction off, nWords using zeroWords.induct with
  | case1 off nWords hZero =>
    intro s t _ hRun
    rw [zeroWords, dite_eq_left hZero] at hRun
    obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp hRun
    subst hEq
    have hZ : nWords.toNat = 0 := by
      have := beq_iff_eq.mp hZero
      subst this
      rfl
    have hRefl := WriteBox.refl (base.toNat + off.toNat) (base.toNat + off.toNat) t
    exact hRefl.widen (by omega) (by omega)
  | case2 off nWords hNz ih =>
    intro s t hFit hRun
    rw [zeroWords, dite_eq_right hNz] at hRun
    have hPos : 0 < nWords.toNat :=
      Classical.byContradiction fun hLe => hNz (by
        have hEq : nWords = 0 := UInt64.toNat_inj.mp (by
          change nWords.toNat = 0
          omega)
        subst hEq
        rfl)
    obtain ⟨_, s1, hSt, hRec⟩ := (bind_ok_iff ..).mp hRun
    have hB1 : WriteBox (base.toNat + off.toNat) (base.toNat + off.toNat + 8 * nWords.toNat) s s1 :=
      (writeBox_storeU64 (by omega) hSt).1.widen (by omega) (by omega)
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hSub : (nWords - 1).toNat = nWords.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1]
    have hB2 : WriteBox (base.toNat + off.toNat) (base.toNat + off.toNat + 8 * nWords.toNat) s1 t :=
      (ih s1 t (by omega) hRec).widen (by omega) (by omega)
    exact hB1.trans hB2

theorem pvCloseReceipt_preserves {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h3 : 3 ≤ ms.length) {s t : SvmState}
    (hRun : pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) s = .ok () t) :
    t.stackSp = s.stackSp ∧
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    (∀ a : UInt64,
      ¬ ((S.slots.slotPtr 1).toNat + 72 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ∧
        ¬ ((S.slots.slotPtr 1).toNat + 80 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr 1).toNat + 88)) →
      ¬ ((S.slots.slotPtr 2).toNat + 72 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr 2).toNat + 80) →
      t.mem a = s.mem a) := by
  have hB1 := slotPtr_bounds S (j := 1) (by omega)
  have hB2 := slotPtr_bounds S (j := 2) (by omega)
  dsimp only at hB1 hB2
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hMagOff : PvRecOff.magic.toNat = 0 := rfl
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  unfold pvCloseReceipt AccountView.lamports AccountView.setLamports rawLoadU64 rawStoreU64 at hRun
  obtain ⟨_, s1, hZ, hRun1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hM, hRun2⟩ := (bind_ok_iff ..).mp hRun1
  obtain ⟨_, _, hL1, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL1
  obtain ⟨_, _, hL2, hRun4⟩ := (bind_ok_iff ..).mp hRun3
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL2
  obtain ⟨sumL, s3, hAdd, hRun5⟩ := (bind_ok_iff ..).mp hRun4
  obtain ⟨_, _, hs3⟩ := checkedAdd64_ok_spec hAdd
  subst hs3
  obtain ⟨_, s4, hS4, hS5⟩ := (bind_ok_iff ..).mp hRun5
  have hSh : (PvRecOff.size >>> 3).toNat = 19 := by decide
  have hMaxData : 152 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have bZ : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s s1 :=
    (zeroWords_writeBox (AccountView.dataPtr (S.slots.slotPtr 1)) 0 (PvRecOff.size >>> 3)
      s s1 (by omega) hZ).widen (by omega) (by omega)
  have bM : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s1 s3 :=
    (writeBox_storeU32 (by omega) hM).widen (by omega) (by omega)
  have bData1 : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s s3 :=
    bZ.trans bM
  have bLam2 : WriteBox ((S.slots.slotPtr 2).toNat + 72) ((S.slots.slotPtr 2).toNat + 80) s3 s4 := by
    have hS4' : storeU64 (S.slots.slotPtr 2) ABI.accLamportsOffset sumL s3 = .ok () s4 := hS4
    exact (writeBox_storeU64 (by omega) hS4').1.widen (by omega) (by omega)
  have bLam1 : WriteBox ((S.slots.slotPtr 1).toNat + 72) ((S.slots.slotPtr 1).toNat + 80) s4 t := by
    have hS5' : storeU64 (S.slots.slotPtr 1) ABI.accLamportsOffset 0 s4 = .ok () t := hS5
    exact (writeBox_storeU64 (by omega) hS5').1.widen (by omega) (by omega)
  refine ⟨bLam1.sp.trans (bLam2.sp.trans bData1.sp),
    bLam1.tr.trans (bLam2.tr.trans bData1.tr),
    bLam1.priv.trans (bLam2.priv.trans bData1.priv),
    fun a hNot1 hNot2 => (bLam1.mem a (by omega)).trans ((bLam2.mem a hNot2).trans (bData1.mem a (by omega)))⟩

/-! ### `PreservesCpiTrace` & `PureM` for Non-CPI Vault Helpers -/

theorem preservesCpiTrace_sysGetClock (outPtr : UInt64) :
    PreservesCpiTrace (sysGetClock outPtr) := by
  intro s rc t h
  unfold sysGetClock at h
  split at h
  · rw [(SvmStep.ok.inj h).2.symm]
  · split at h
    · cases h
    · obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl

theorem pureM_mulDiv64 (a b d : UInt64) : PureM (Math.mulDiv64 a b d) :=
  fun s q t h => ((Math.mulDiv64_ok_iff a b d q s t).mp h).2.2

theorem pureM_mulDiv64Ceil (a b d : UInt64) : PureM (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil
  apply PureM.bind (PureM.require _ _)
  intro _
  apply PureM.ite
  · intro _
    exact PureM.pure _
  · intro _
    apply PureM.bind (pureM_mulDiv64 _ _ _)
    intro _
    apply PureM.ite
    · intro _
      apply PureM.ite
      · intro _
        exact PureM.pure _
      · intro _
        exact PureM.checkedAdd64 _ _
    · intro _
      apply PureM.ite
      · intro _
        exact PureM.pure _
      · intro _
        exact PureM.checkedAdd64 _ _

private theorem pureM_pvComputeMarginWithAdlFloor (eff oi raw mp bps fl : UInt64) :
    PureM (pvComputeMarginWithAdlFloor eff oi raw mp bps fl) := by
  unfold pvComputeMarginWithAdlFloor
  repeat' with_reducible first
    | exact pureM_mulDiv64 _ _ _ | exact pureM_mulDiv64Ceil _ _ _
    | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | apply PureM.dite | intro _ | dsimp only

private theorem pureM_verifyLegMarketEntryKLoop
    (mktCur lp percProgKeyPtr curSlot rem : UInt64) (mode : UInt8) :
    PureM (verifyLegMarketEntryKLoop mktCur lp percProgKeyPtr curSlot rem mode) := by
  induction mktCur, rem using verifyLegMarketEntryKLoop.induct with
  | case1 mktCur rem hPos ih =>
    rw [verifyLegMarketEntryKLoop, dite_eq_left hPos]
    unfold PercolatorVault.requireNonDup
    repeat' with_reducible first
      | exact ih _ | exact pureM_pvComputeMarginWithAdlFloor _ _ _ _ _ _
      | exact pureM_mulDiv64 _ _ _ | exact pureM_mulDiv64Ceil _ _ _
      | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | apply PureM.dite | intro _ | dsimp only
  | case2 mktCur rem hGe =>
    rw [verifyLegMarketEntryKLoop, dite_eq_right hGe]
    exact PureM.fail _

private theorem pureM_scanPvPflPosPnlLoop
    (fData mCtx curSlot idx acc : UInt64) (mode : UInt8) :
    PureM (scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode) := by
  suffices hGen : ∀ (fuel : Nat) (idx acc : UInt64),
      MAX_LEGS.toNat - idx.toNat = fuel →
      PureM (scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode) from
    hGen (MAX_LEGS.toNat - idx.toNat) idx acc rfl
  intro fuel
  induction fuel with
  | zero =>
    intro idx acc hF
    rw [scanPvPflPosPnlLoop]
    have hGe : ¬ (idx < MAX_LEGS) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    rw [dite_eq_right hGe]
    exact PureM.pure _
  | succ fuel ih =>
    intro idx acc hF
    rw [scanPvPflPosPnlLoop]
    have hLt : idx < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have hSucc : (idx + 1).toNat = idx.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by omega), e1]
    rw [dite_eq_left hLt]
    repeat' with_reducible first
      | exact ih (idx + 1) _ (by omega) | exact pureM_verifyLegMarketEntryKLoop _ _ _ _ _ _
      | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | apply PureM.dite | intro _ | dsimp only

theorem pureM_loadFreshPvNav
    (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx curSlot : UInt64) (mode : UInt8) :
    PureM (loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode) := by
  unfold loadFreshPvNav
  repeat' with_reducible first
    | exact pureM_scanPvPflPosPnlLoop _ _ _ _ _ _
    | exact PureOp.pureM | apply PureM.bind | intro _ | dsimp only

theorem loadFreshPvNav_cap_eq {vData mCtx curSlot : UInt64} {vaultPfl percProg : AccountView}
    {mode : UInt8} {totCap navDep : UInt64} {s t : SvmState}
    (hRun : loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode s = .ok (totCap, navDep) t) :
    totCap.toNat =
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat ∧
    totCap.toNat < 2 ^ 64 ∧
    t = s := by
  have hEq : t = s := pureM_loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode s (totCap, navDep) t hRun
  rw [hEq] at hRun
  unfold loadFreshPvNav at hRun
  obtain ⟨_, s1, h1, hRun1⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    rw [pubkeyEq_run] at h1
    exact (SvmStep.ok.inj h1).2.symm
  rw [hs1] at hRun1
  obtain ⟨_, hRun2⟩ := SvmPeel.bind_require_ok hRun1
  obtain ⟨_, s2, h2, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  have hs2 : s2 = s := by
    rw [pubkeyEq_run] at h2
    exact (SvmStep.ok.inj h2).2.symm
  rw [hs2] at hRun3
  obtain ⟨_, hRun4⟩ := SvmPeel.bind_require_ok hRun3
  obtain ⟨_, _, hDL, hRun5⟩ := (bind_ok_iff ..).mp hRun4
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
  obtain ⟨_, hRun6⟩ := SvmPeel.bind_require_ok hRun5
  replace hRun6 := SvmPeel.bind_loadU32_ok hRun6
  obtain ⟨_, hRun7⟩ := SvmPeel.bind_require_ok hRun6
  obtain ⟨posPnl, sScan, hScan, hRun8⟩ := (bind_ok_iff ..).mp hRun7
  have hsScan : sScan = s := pureM_scanPvPflPosPnlLoop _ _ _ _ _ _ _ _ _ hScan
  rw [hsScan] at hRun8
  replace hRun8 := SvmPeel.bind_loadU64_ok hRun8
  replace hRun8 := SvmPeel.bind_loadU64_ok hRun8
  obtain ⟨tc, sTC, hTC, hRun9⟩ := (bind_ok_iff ..).mp hRun8
  obtain ⟨hFitTC, rfl, hsTC⟩ := checkedAdd64_ok_spec hTC
  rw [hsTC] at hRun9
  obtain ⟨nd, sND, hND, hRet⟩ := (bind_ok_iff ..).mp hRun9
  obtain ⟨_, _, hsND⟩ := checkedAdd64_ok_spec hND
  rw [hsND] at hRet
  obtain ⟨hPair, _⟩ := (pure_ok_iff ..).mp hRet
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hCapSum := u64_add_toNat_noWrap hFitTC
  exact ⟨hCapSum, by omega, hEq⟩

private theorem feedPure_local (feed : AccountView) (k o f : Ptr) (ty : UInt8) (pin stale : Bool)
    (age cur ts : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed k o f ty pin stale age cur ts) := by
  unfold OracleAdapter.parseOracleFeed OracleAdapter.scaleU64ToE6Ceil OracleAdapter.scaleU128ToE6
    OracleAdapter.divU128By64Ceil OracleAdapter.scaleU64ToE6 OracleAdapter.divU128By64
  dsimp only
  repeat' with_reducible first
    | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | intro _ | split

private theorem pairPure_local (v amm : Ptr) (perc mkt feed : AccountView)
    (cur ts : UInt64) (w : Bool) :
    PureM (pvDepositPairAligned v amm perc mkt feed cur ts w) := by
  unfold pvDepositPairAligned PercolatorVault.requireNonDup
  repeat' with_reducible first
    | exact TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop _ _ _ _
    | exact feedPure_local _ _ _ _ _ _ _ _ _ _
    | exact pureM_mulDiv64 _ _ _ | exact pureM_mulDiv64Ceil _ _ _
    | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | apply PureM.dite | intro _ | dsimp only | split

private theorem pairsPure_local (v amm : Ptr) (perc : AccountView) (cur ts : UInt64) (w : Bool)
    (mc fc rem : UInt64) :
    PureM (pvDepositPairsLoop v amm perc mc fc rem cur ts w) := by
  induction mc, fc, rem using pvDepositPairsLoop.induct with
  | case1 mc fc rem pos ih =>
    rw [pvDepositPairsLoop, dite_eq_left pos]
    exact PureM.bind (pairPure_local _ _ _ _ _ _ _ _) fun _ =>
      PureM.bind (PureM.nextCursor _) fun _ =>
      PureM.bind (PureM.nextCursor _) fun _ => ih _ _
  | case2 mc fc rem h =>
    rw [pvDepositPairsLoop, dite_eq_right h]
    exact PureM.pure _

private theorem skipPure_local (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  induction cur, rem using pvSkipAccounts.induct with
  | case1 cur rem pos ih =>
    rw [pvSkipAccounts, dite_eq_left pos]
    exact PureM.bind (PureM.nextCursor _) ih
  | case2 cur rem h =>
    rw [pvSkipAccounts, dite_eq_right h]
    exact PureM.pure _

private theorem pvCheckDepositSpotAligned_body_frame (v mktStart nMkts : Ptr)
    (pfl perc : AccountView) (w : Bool) :
    let body : SolanaM Unit := do
      let fData := AccountView.dataPtr pfl
      let ammCtx ← pvSkipAccounts mktStart nMkts
      PercolatorVault.requireNonDup ammCtx
      SolanaM.require (← pubkeyEq (AccountView.keyPtr ammCtx) (fData + PflOff.matcherCtx))
        VErr.matcherNotAllowed
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr ammCtx) (v + PvOff.allowedMatcherProg))
        VErr.matcherNotAllowed
      SolanaM.require ((← AccountView.dataLen ammCtx) == OracleAmmMatcher.AmmOff.size)
        VErr.matcherNotAllowed
      let ammData := AccountView.dataPtr ammCtx
      SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
      let feedStart ← AccountView.nextCursor ammCtx
      let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
      pvDepositPairsLoop v ammData perc mktStart feedStart nMkts curSlot curTs w
    Uses 40 body ∧ PreservesCpiTrace body := by
  dsimp only
  unfold OracleAdapter.getClockSlotAndTs
  have hClock : Uses 40 (stackAlloc 40 >>= fun buf => sysGetClock buf >>= fun rc =>
      SolanaM.require (rc == 0) Err.invalidAccountData >>= fun _ =>
      loadU64 buf 0 >>= fun sl => loadU64 buf 32 >>= fun ts => pure (sl, ts)) :=
    ActFrame.clockWrap fun _ _ => PureM.bind PureOp.pureM fun _ =>
      PureM.bind PureOp.pureM fun _ => PureM.bind PureOp.pureM fun _ => PureOp.pureM
  have hClockCpi : PreservesCpiTrace (stackAlloc 40 >>= fun buf => sysGetClock buf >>= fun rc =>
      SolanaM.require (rc == 0) Err.invalidAccountData >>= fun _ =>
      loadU64 buf 0 >>= fun sl => loadU64 buf 32 >>= fun ts => pure (sl, ts)) :=
    PreservesCpiTrace.bind (PreservesCpiTrace.stackAlloc _) fun _ =>
    PreservesCpiTrace.bind (preservesCpiTrace_sysGetClock _) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.require _ _) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.of_pureM PureOp.pureM) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.of_pureM PureOp.pureM) fun _ =>
    PreservesCpiTrace.pure _
  refine ⟨?_, ?_⟩
  · apply ActFrame.start
    repeat' with_reducible first
      | exact ActFrame.of_pureM (skipPure_local _ _) | exact hClock
      | exact ActFrame.of_pureM (pairsPure_local _ _ _ _ _ _ _ _ _)
      | exact ActFrame.pureOp _ | apply ActFrame.bind | apply ActFrame.ite | apply ActFrame.dite
      | intro _ | dsimp only | split
    omega
  · unfold PercolatorVault.requireNonDup
    repeat' with_reducible first
      | exact PreservesCpiTrace.of_pureM (skipPure_local _ _) | exact hClockCpi
      | exact PreservesCpiTrace.of_pureM (pairsPure_local _ _ _ _ _ _ _ _ _)
      | exact PreservesCpiTrace.of_pureM PureOp.pureM
      | apply PreservesCpiTrace.bind | apply PreservesCpiTrace.ite | intro _ | dsimp only

theorem pvCheckDepositSpotAligned_frame {v mCtx : Ptr} {pfl perc : AccountView} {w : Bool}
    {s t : SvmState}
    (hRoom : 40 ≤ s.stackSp.toNat)
    (hRun : pvCheckDepositSpotAligned v pfl perc mCtx w s = .ok () t) :
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 40 ∧
    t.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold pvCheckDepositSpotAligned at hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  split at hRun
  · dsimp only at hRun
    replace hRun := SvmPeel.bind_loadU64_ok hRun
    replace hRun := SvmPeel.bind_loadU64_ok hRun
    obtain ⟨hUse, hCpi⟩ := pvCheckDepositSpotAligned_body_frame v (s.readU64 (mCtx + 0))
      (s.readU64 (mCtx + 16)) pfl perc w
    have hAct := hUse s () t hRoom hRun
    have hSt := hAct.stack.1
    exact ⟨hCpi s () t hRun, hAct.cfg.privileges, by omega, hAct.spLe,
      fun x hx => hAct.mem_out (fun f => f) hx⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact ⟨rfl, rfl, by omega, Nat.le_refl _, fun _ _ => rfl⟩

theorem getClockSlot_frame {s t : SvmState} {slot : UInt64}
    (hSp : 40 ≤ s.stackSp.toNat)
    (hRun : PercolatorVault.getClockSlot s = .ok slot t) :
    slot = s.slot ∧
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 40 ∧
    t.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  have hClock : Uses 40 PercolatorVault.getClockSlot := by
    unfold PercolatorVault.getClockSlot
    simpa only [bind_assoc] using ActFrame.clockWrap fun _ _ =>
      PureM.bind PureOp.pureM fun _ => PureOp.pureM
  have hCpi : PreservesCpiTrace PercolatorVault.getClockSlot := by
    unfold PercolatorVault.getClockSlot
    exact PreservesCpiTrace.bind (PreservesCpiTrace.stackAlloc _) fun _ =>
      PreservesCpiTrace.bind (preservesCpiTrace_sysGetClock _) fun _ =>
      PreservesCpiTrace.bind (PreservesCpiTrace.require _ _) fun _ =>
      PreservesCpiTrace.of_pureM PureOp.pureM
  have hAct := hClock s slot t hSp hRun
  have hSl := (getClockSlot_ok_facts hSp hRun).1
  have hSt := hAct.stack.1
  exact ⟨hSl, hCpi s slot t hRun, hAct.cfg.privileges, by omega, hAct.spLe,
    fun x hx => hAct.mem_out (fun f => f) hx⟩

end Percolator.Vault.Proofs.SpotFrames

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotFrames.")
