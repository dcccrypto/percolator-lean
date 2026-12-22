import Percolator.Core.Proofs.LiquidateDslPostFacts
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslBase

SPL fee CPI frame (`xfer_frame_default`), `PreModeOut`, `liqModeTail`, and `step_fee_block`
for Op 12 (`IxOp.liquidate`, `Impl.handleLiquidateDsl`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout findLegLoop_spec FirstRes)
open Percolator.Verify.TypedChainComposition (LiveOp routeOK)
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot settleAndRefreshLeg_foot checkAllLegsFreshLoop_foot
   requirePortfolioIm_foot findOrAllocLegSlot_foot creditLegRaw_foot
   debitLegRaw_foot freeLegIfEmpty_foot closeSingleLegSide_foot
   deriveAdlU64_foot computeMarginWithAdlFloor_foot effQty_foot legCloseCap_foot
   wspan_range wspan_off wspan_leg Rec BankruptW AcctB OracleB)
open Percolator.Verify.PromiseCoreWaveHandlersTrade
  (DM settle_dm)
open LeanSVM.Verify.SplTransferAuto (TransferGeometry spl_transfer_checked_signed_postgen_spec)
open LeanSVM.Verify.Token2022Transfer (signed_prep_sA mirrorExecTransferChecked_prep)
open Percolator.Verify.AbstractVaultSpecs (RtMeta transfer_effect_signed eff_frame_slots)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
  (getClockSlot_rt settleAndRefreshLeg_rt checkAllLegsFreshLoop_rt
   effQtyCeil_rt legCloseCap_rt computeMarginWithAdlFloor_rt mulDiv64_rt mulDiv64Ceil_rt
   set_capital_rt set_lockedMm_rt sub_totalLockedMm_rt sub_totalCapital_rt sub_vaultBalance_rt
   others)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. SPL Fee CPI Frame Under `defaultCpiHandler` (Zero `TypedWorld` Required) -/

private theorem defaultCpiHandler_ne_tok22 {mem : Ptr → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) :
    (defaultCpiHandler mem inv).1 ≠ 0 := by
  have hB : isToken2022InvB mem inv = true := (isToken2022InvB_iff mem inv).mpr h22
  unfold isToken2022InvB at hB
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := hB
  unfold defaultCpiHandler
  cases resolveDefaultCpiInfos mem inv with
  | none => simp
  | some resolved =>
    dsimp only
    rw [w0, w1, w2, w3]
    have hSys : (splToken2022ProgId.w0 ||| splToken2022ProgId.w1 |||
        splToken2022ProgId.w2 ||| splToken2022ProgId.w3 == 0) = false := by decide
    have hTok : (splToken2022ProgId.w0 == 10637895772709248262 &&
        splToken2022ProgId.w1 == 12428223917890587609 &&
        splToken2022ProgId.w2 == 10463932726783620124 &&
        splToken2022ProgId.w3 == 12178014311288245306) = false := by decide
    simp [hSys, hTok]

private theorem xfer_frame_default {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sF sC : SvmState} {fee : UInt64} {dec bump : UInt8}
    (b : TxSlotBundle c ms sg ix pid 7)
    (nd : ∀ i : Fin 7, b.nonDup i = true)
    (hTok : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId)
    (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (rt : RtMeta b.sPre sF) (hSp : StackRoom sF 449)
    (hX : runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      dec bump fee sF = .ok () sC) :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x) ∧
    sC.stackSp = sF.stackSp - 448 ∧
    Percolator.Verify.AbstractVaultSpecs.TokenEffectGen b 5 3 4 5 fee sF sC := by
  have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧
      (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    ⟨(b.slot_info (nd 0)).1, (b.slot_info (nd 0)).2.1⟩
  have key := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have pol : CpiPolicyAgave pid defaultCpiHandler := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  have hCpiS : sF.cpiHandler = defaultCpiHandler := rt.1
  have hCalS : sF.callerProgramId = pubkeyToBytes pid := rt.2.1
  have signer : Percolator.Verify.AbstractToken2022VaultCpi.VaultSigner defaultCpiHandler pid
      b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF :=
    ⟨pol, hCpiS, hCalS, rt.2.2.1, rt.2.2.2, hSp⟩
  have xfer7 : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
      (b.slotPtr 5) fee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC := hX
  rcases hTok with t1 | t22
  · have ctx := AgaveAuto.TransferContext.of_bundle (b := b) (dirty := [0, 1, 2])
      ⟨6, 5, 4, 3, 5, nd 6, nd 5, nd 4, nd 3, nd 5, by decide, t1⟩ pre
    obtain ⟨eff, -⟩ := transfer_effect_signed b nd
      (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (dirty := [0, 1, 2]) (by decide) t1 pre (by decide) (by decide) signer xfer7
    exact ⟨eff_frame_slots nd eff,
      (spl_transfer_checked_signed_postgen_spec (by
        rw [hCpiS, hCalS, bytesToPubkey_pubkeyToBytes]
        exact pol) hSp (TransferGeometry.of_context ctx).1
        (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b.keyPtr_spanValid (nd 0)).2
        (fun _ => ctx.disjoint) xfer7).2.2.2.1, eff⟩
  · have hTok22 : accKey sF (b.slotPtr 6) = splToken2022ProgId :=
      (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans t22
    obtain ⟨a, sA, _, hALo, hAHi, hHandA, hCalA, hPrivA, _, hSpA, hAbvA, hA0, hA1, hA2, hA3, _, hExec⟩ :=
      signed_prep_sA (token := (6 : Fin 7)) (src := (5 : Fin 7)) (dst := (3 : Fin 7))
        (mint := (4 : Fin 7)) (auth := (5 : Fin 7)) b hSp.1 hSp.2 xfer7
    have prep := mirrorExecTransferChecked_prep
      (token := (6 : Fin 7)) b nd (src := 5) (dst := 3) (mint := 4) (auth := 5)
      hCpiS hHandA hCalA hPrivA hSpA hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
    have h0 : (defaultCpiHandler prep.sPrep.mem prep.inv).1 = 0 := congrArg Prod.fst prep.hHandCall
    exact absurd h0 (defaultCpiHandler_ne_tok22 prep.h22)

/-! ### 2. Shared Pre-Mode Peel (`peel_to_mode`) -/

private theorem slot_data_spanValid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hNd : b.nonDup i = true)
    {sz : UInt64} (hFit : sz.toNat ≤ (b.acct i).data.size) :
    SpanValid (b.dataPtr i.val) sz := by
  have hInfo := b.slot_info hNd
  have h1 := hInfo.1
  have h2 := hInfo.2.1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hAdd : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  change STACK_MEM_HI.toNat ≤ (b.slotPtr i.val + 88).toNat ∧
    (b.slotPtr i.val + 88).toNat + sz.toNat < 2 ^ 64
  omega

theorem bundle_pframe {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) (h3 : 3 ≤ n)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true)
    (nd1 : b.nonDup ⟨1, by omega⟩ = true)
    (nd2 : b.nonDup ⟨2, by omega⟩ = true)
    (hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSz2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat) :
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := by
  have vd : SpanValid (b.dataPtr 0) Dex.size := slot_data_spanValid b nd0 (by omega)
  have vm : SpanValid (b.dataPtr 1) Market.size := slot_data_spanValid b nd1 (by omega)
  have vp : SpanValid (b.dataPtr 2) PflOff.size := slot_data_spanValid b nd2 (by omega)
  have d01 : spansDisjoint (b.dataPtr 0) Dex.size (b.dataPtr 1) Market.size :=
    b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide)) nd0 nd1
      (Nat.le_of_eq hSz0.symm) (Nat.le_of_eq hSz1.symm)
  have d02 : spansDisjoint (b.dataPtr 0) Dex.size (b.dataPtr 2) PflOff.size :=
    b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 2 by decide)) nd0 nd2
      (Nat.le_of_eq hSz0.symm) (Nat.le_of_eq hSz2.symm)
  have d12 : spansDisjoint (b.dataPtr 1) Market.size (b.dataPtr 2) PflOff.size :=
    b.lift_disj_data (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 2 by decide)) nd1 nd2
      (Nat.le_of_eq hSz1.symm) (Nat.le_of_eq hSz2.symm)
  exact ⟨vd, vm, vp, d01, d02, d12⟩

theorem rec_inSpan {a sz x : Ptr} {n : Nat} (hV : SpanValid a sz) (hN : n ≤ sz.toNat) (hR : Rec a n x) :
    inSpan a sz x := by
  have h2 := hV.2
  have hSub := TxCpiFrameAuto.Rec.iff_sub.mp hR
  have hx := x.toNat_lt
  have ha := a.toNat_lt
  rw [UInt64.toNat_sub] at hSub
  unfold inSpan
  omega

theorem mkt_oi_eq_of_noOi {d m p : Ptr} {i : UInt64} (pf : PFrame d m p)
    {s t : SvmState} (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ NoLegSRP p i x) s t) :
    let m0 := Market.read s m
    let m1 := Market.read t m
    m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
    m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
    m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort := by
  have hMso := hF.mem.to_memStackOr hTop
  have hRd (off : UInt64) (hLo : 208 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 256) :
      t.readU64 (m + off) = s.readU64 (m + off) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMkt : Market.size.toNat = 464 := by decide
    have hSp : SpanValid (m + off) 8 := sub_span_valid pf.vm (by omega)
    refine rd64_of_mso hSp hMso fun x hx hW => ?_
    have hInM : inSpan m Market.size x := by
      unfold inSpan at hx ⊢
      have hM2 := pf.vm.2
      have hAdd : (m + off).toNat = m.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      omega
    rcases hW with hD | hM | hP
    · exact not_inSpan_of_spansDisjoint pf.dm hInM (rec_inSpan pf.vd (by decide) hD)
    · have hWoff := (wspan_off (m := m) (c := off) (k := 8) (x := x) (by omega)).mp
        (inSpan_to_wspan hSp.2 hx)
      simp only [NoOiM] at hM
      exact hM.2 ⟨by omega, by omega⟩
    · simp only [NoLegSRP] at hP
      exact not_inSpan_of_spansDisjoint pf.mp (rec_inSpan pf.vp (by decide) hP.1) hInM
  exact ⟨hRd Market.oiLongOff (by decide) (by decide),
    hRd Market.oiShortOff (by decide) (by decide),
    hRd Market.rawBasisLongOff (by decide) (by decide),
    hRd Market.rawBasisShortOff (by decide) (by decide),
    hRd Market.adlLongOff (by decide) (by decide),
    hRd Market.adlShortOff (by decide) (by decide)⟩

theorem leg_sr_eq_of_noOi {d m p : Ptr} {i : UInt64} (pf : PFrame d m p) (hi : i < MAX_LEGS)
    {s t : SvmState} (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ NoLegSRP p i x) s t) :
    t.readU8 (legPtrAt p i + Leg.sideOff) = s.readU8 (legPtrAt p i + Leg.sideOff) ∧
    t.readU64 (legPtrAt p i + Leg.rawBasisOff) = s.readU64 (legPtrAt p i + Leg.rawBasisOff) := by
  have hMso := hF.mem.to_memStackOr hTop
  have hVl := legSpanValid pf.vp hi
  have hHi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hInP_of_leg (x : Ptr) (hx : inSpan (legPtrAt p i) Leg.size x) : inSpan p PflOff.size x := by
    have hL := legPtrAt_toNat pf.vp hi
    have hPfl : PflOff.size.toNat = 976 := by decide
    have hLeg : Leg.size.toNat = 104 := by decide
    unfold inSpan at hx ⊢
    omega
  have hNotDM (x : Ptr) (hx : inSpan p PflOff.size x) : ¬ (Rec d 136 x ∨ NoOiM m x) := by
    rintro (hD | hM)
    · exact not_inSpan_of_spansDisjoint pf.dp hx (rec_inSpan pf.vd (by decide) hD)
    · have hInM : inSpan m Market.size x := by
        have h1 := pf.vm.2
        have hMkt : Market.size.toNat = 464 := by decide
        simp only [NoOiM, BankruptW] at hM
        have hSub := hM.1.2.1
        have hxN := x.toNat_lt
        have hmN := m.toNat_lt
        rw [UInt64.toNat_sub] at hSub
        unfold inSpan
        omega
      exact not_inSpan_of_spansDisjoint pf.mp hx hInM
  have hSpanS : SpanValid (legPtrAt p i + Leg.sideOff) 1 := sub_span_valid hVl (by decide)
  have hSpanR : SpanValid (legPtrAt p i + Leg.rawBasisOff) 8 := sub_span_valid hVl (by decide)
  constructor
  · refine rd8_of_mso hSpanS.1 hMso fun hW => ?_
    have hInL : inSpan (legPtrAt p i) Leg.size (legPtrAt p i + Leg.sideOff) := by
      have h2 := hVl.2
      have h1 : Leg.sideOff.toNat = 1 := rfl
      have hLeg : Leg.size.toNat = 104 := by decide
      have hAdd : (legPtrAt p i + Leg.sideOff).toNat = (legPtrAt p i).toNat + 1 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpan
      omega
    rcases hW with hD | hM | hP
    · exact hNotDM _ (hInP_of_leg _ hInL) (.inl hD)
    · exact hNotDM _ (hInP_of_leg _ hInL) (.inr hM)
    · have hW1 : WSpan (legPtrAt p i + Leg.sideOff) 1 (legPtrAt p i + Leg.sideOff) :=
        inSpan_to_wspan hSpanS.2 (by
          unfold inSpanNat
          omega)
      have hLeg1 := (wspan_leg (p := p) (i := i) (c := Leg.sideOff) (k := 1) hi (by decide)).mp hW1
      simp only [NoLegSRP] at hP
      exact hP.2.1 ⟨hLeg1.2.1, hLeg1.2.2⟩
  · refine rd64_of_mso hSpanR hMso fun x hx hW => ?_
    have hInL : inSpan (legPtrAt p i) Leg.size x := by
      have h2 := hVl.2
      have h48 : Leg.rawBasisOff.toNat = 48 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLeg : Leg.size.toNat = 104 := by decide
      have hAdd : (legPtrAt p i + Leg.rawBasisOff).toNat = (legPtrAt p i).toNat + 48 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpan at hx ⊢
      omega
    rcases hW with hD | hM | hP
    · exact hNotDM _ (hInP_of_leg _ hInL) (.inl hD)
    · exact hNotDM _ (hInP_of_leg _ hInL) (.inr hM)
    · have hLeg48 := (wspan_leg (p := p) (i := i) (c := Leg.rawBasisOff) (k := 8) hi (by decide)).mp
        (inSpan_to_wspan hSpanR.2 hx)
      simp only [NoLegSRP] at hP
      exact hP.2.2 ⟨hLeg48.2.1, hLeg48.2.2⟩

/-- Mode-branch + victim debit + free tail of `Impl.handleLiquidateDsl`. -/
def liqModeTail (dex mkt pfl tokProg : AccountView) (pidPtr freshCtx : Ptr)
    (mode : UInt8) (side : UInt8) (n mid slotIdx shortfall rawClose curSlot : UInt64) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    AccountView.requireNonDup liqPfl PErr.aliasedAccounts
    AccountView.requireNonDup liqOwner PErr.aliasedAccounts
    AccountView.requireSigner liqOwner
    AccountView.requireWritable liqPfl
    requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    checkOwnedMagic liqPfl pidPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
    let lData := AccountView.dataPtr liqPfl
    PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
    let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
    let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
    creditLegRaw mData lData liqSlot side rawClose curSlot
    requirePortfolioIm lData freshCtx curSlot
  else
    if (← Market.get_status mData) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
    else
      let oiL ← Market.get_oiLong mData
      let oiS ← Market.get_oiShort mData
      let rL ← Market.get_rawBasisLong mData
      let rS ← Market.get_rawBasisShort mData
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
      let eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      let remOi := minOi - eff
      let sameSideRem := if side == SIDE_LONG then rL' else rS'
      let belowFloor :=
        (eff == minOi && sameSideRem > 0) ||
        (eff < minOi &&
         ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
          (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
      if belowFloor then
        Market.set_status mData STATUS_WINDDOWN
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else
        let oiL' := oiL - eff
        let oiS' := oiS - eff
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        Market.set_oiLong mData oiL'
        Market.set_oiShort mData oiS'
        Market.set_rawBasisLong mData rL'
        Market.set_rawBasisShort mData rS'
        Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
        Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

structure PreModeOut (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (sPost : SvmState) where
  P : LiqPrefixOut c ms sg ix pid
  pf : PFrame (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2)
  slotIdx : UInt64
  hi : slotIdx < MAX_LEGS
  side : UInt8
  hSideNe : side ≠ SIDE_FLAT
  rawB : UInt64
  hRawBPos : 0 < rawB
  shortfall : UInt64
  rawClose : UInt64
  curSlot : UInt64
  freshCtx : Ptr
  sM : SvmState
  hRoom : StackRoom sM 700
  hFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ P.b.inDirtyDataSlots [0, 1, 2] x → ¬ P.b.inDirtySlots [5, 3] x → sM.mem x = P.b.sPre.mem x
  hLegPre : (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).active ≠ 0 ∧
    (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).marketId =
      (Market.read P.b.sPre (P.b.dataPtr 1)).marketId ∧
    (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).rawBasis = rawB ∧
    (Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)).side = side
  hDexM :
    let d0 := Dex.read P.b.sPre (P.b.dataPtr 0)
    let dM := Dex.read sM (P.b.dataPtr 0)
    dM.vaultBalance ≤ d0.vaultBalance ∧
    (dexSolvent d0 → dexBucketSum dM ≤ dM.vaultBalance.toNat)
  hMktM :
    let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
    let mM := Market.read sM (P.b.dataPtr 1)
    mktRulesFrozen m0 mM ∧
    (mM.status = STATUS_ACTIVE ∨ mM.status = STATUS_WINDDOWN) ∧
    mM.oiLong = m0.oiLong ∧ mM.oiShort = m0.oiShort ∧
    mM.rawBasisLong = m0.rawBasisLong ∧ mM.rawBasisShort = m0.rawBasisShort ∧
    mM.adlLong = m0.adlLong ∧ mM.adlShort = m0.adlShort
  hMarkM : (Market.read sM (P.b.dataPtr 1)).markPrice = (Market.read P.b.sPre (P.b.dataPtr 1)).markPrice
  hLegM :
    sM.readU64 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.rawBasisOff) = rawB ∧
    sM.readU8 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.sideOff) = side
  hRawCloseBounds : 0 < rawClose ∧ rawClose ≤ rawB
  liqFee : UInt64
  availCap : UInt64
  posPnl : UInt64
  hFeePost :
    let d0 := Dex.read P.b.sPre (P.b.dataPtr 0)
    let dM := Dex.read sM (P.b.dataPtr 0)
    let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
    let fData := P.b.dataPtr 2
    dM.vaultBalance = d0.vaultBalance - liqFee ∧
    liqFee ≤ d0.vaultBalance ∧
    liqFee.toNat = Nat.min (liqMaxFeeNat m0 side rawClose) availCap.toNat ∧
    (PortfolioHeader.read sM fData).capital.toNat +
      (Leg.read sM (legPtrAt fData slotIdx)).lockedMm.toNat = availCap.toNat - liqFee.toNat ∧
    (Leg.read sM (legPtrAt fData slotIdx)).posPnl = posPnl
  hRemGuard :
    let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
    let oiSide := if side = SIDE_LONG then m0.oiLong else m0.oiShort
    let rawSide := if side = SIDE_LONG then m0.rawBasisLong else m0.rawBasisShort
    0 < rawB - rawClose →
      0 < liqLegCloseCapNat m0 side (rawB - rawClose) ∧
      0 < liqEffQtyCeilNat m0 side (rawB - rawClose) ∧
      0 < availCap.toNat - liqFee.toNat ∧
      ∃ remEff remMm : UInt64,
        remEff.toNat = liqEffQtyCeilNat m0 side (rawB - rawClose) ∧
        remMm.toNat ≤ (availCap.toNat - liqFee.toNat) + posPnl.toNat ∧
        m0.minMm ≤ remMm ∧
        remMm.toNat = Percolator.Core.Kernels.Specs.marginAdlFloorNat
          remEff.toNat oiSide.toNat rawSide.toNat m0.markPrice.toNat m0.mmBps.toNat m0.minMm.toNat
  hRawCloseEq : 10 ≤ ix.size → 0 < byteArrayReadU64 ix 2 → rawClose ≠ rawB →
    rawClose = byteArrayReadU64 ix 2
  hCurSlot : curSlot = c.slot
  hOracleFresh : c.slot.toNat - (Market.read P.b.sPre (P.b.dataPtr 1)).lastOracleSlot.toNat ≤
    (Market.read P.b.sPre (P.b.dataPtr 1)).maxStaleness.toNat
  hSplMem : LiqSplMem P.b liqFee sM
  hOtherLegsM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
    Leg.read sM (legPtrAt (P.b.dataPtr 2) k) = Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) k)
  hFreshM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
    (Leg.read sM (legPtrAt (P.b.dataPtr 2) k)).active ≠ 0 →
    (Leg.read sM (legPtrAt (P.b.dataPtr 2) k)).side ≠ SIDE_FLAT →
    (Leg.read sM (legPtrAt (P.b.dataPtr 2) k)).lastRefreshSlot = curSlot
  hHealth :
    let m0 := Market.read P.b.sPre (P.b.dataPtr 1)
    let p0 := PortfolioHeader.read P.b.sPre (P.b.dataPtr 2)
    let l0 := Leg.read P.b.sPre (legPtrAt (P.b.dataPtr 2) slotIdx)
    let kSide := if l0.side = SIDE_LONG then m0.kLong else m0.kShort
    let rawLoss := ceilDiv (l0.rawBasis.toNat * (l0.entryK - kSide).toNat)
      (POS_SCALE.toNat * K_SCALE.toNat)
    let sfNat := Nat.min rawLoss (2 ^ 64 - 1) -
      (p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat)
    (byteArrayRead ix 1 = 0 → 0 < shortfall) ∧
    (0 < shortfall →
      kSide < l0.entryK ∧
      0 < sfNat ∧
      (Market.read sM (P.b.dataPtr 1)).buffer.toNat =
        m0.buffer.toNat - Nat.min sfNat m0.buffer.toNat ∧
      m0.insurance ≤ (Market.read sM (P.b.dataPtr 1)).insurance ∧
      (m0.insFronted = 0 → (Market.read sM (P.b.dataPtr 1)).insurance = m0.insurance) ∧
      liqFee = 0 ∧
      (PortfolioHeader.read sM (P.b.dataPtr 2)).capital = 0 ∧
      (Leg.read sM (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm = 0 ∧
      (Leg.read sM (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl = 0 ∧
      rawClose = rawB) ∧
    (shortfall = 0 →
      let p0Data := (c.acctOrEmpty P.pfl.key).data
      let totMm := liqLegMmNat m0 side rawB + liqOtherMmSumNat p0Data slotIdx.toNat
      availCap.toNat + posPnl.toNat +
        liqOtherLockSumNat p0Data slotIdx.toNat + liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm ∧
      liqSettledEquityMinNat m0 p0 l0 +
        liqOtherLockSumNat p0Data slotIdx.toNat + liqOtherCredPnlSumNat c p0Data slotIdx.toNat < totMm)
  hTail :
    liqModeTail (P.b.slotPtr 0) (P.b.slotPtr 1) (P.b.slotPtr 2) (P.b.slotPtr 6)
      P.b.progIdPtr freshCtx (byteArrayRead ix 1) side (UInt64.ofNat ms.length)
      (P.b.sPre.readU64 (P.b.dataPtr 1 + Market.marketIdOff)) slotIdx shortfall rawClose curSlot
      sM = .ok () sPost

private theorem slot_in_dirty_data_disj {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hNd : b.nonDup i = true)
    {l : List Nat} (hNot : i.val ∉ l) {x : Ptr}
    (hIn : inSpanNat (b.dataPtr i.val) (b.acct i).data.size x) :
    ¬ b.inDirtySlots l x := by
  rintro ⟨j, hj, hNdJ, hInJ⟩
  have hNe : i.val ≠ j.val := fun hEq => hNot (hEq ▸ hj)
  have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hjLt : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt b.hLen
  have hInfoI := b.slot_info hNd
  have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have := hInfoI.2.1
    exact u64_add_toNat_noWrap (by omega)
  have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
      (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size x := by
    have hD : b.dataPtr i.val = b.slotPtr i.val + 88 := rfl
    have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b.slotPtr i.val := rfl
    have hEqSz : (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size = (b.acct i).data.size := rfl
    unfold inSlotFull
    rw [hEqSlot, hEqSz]
    unfold inSpanNat at hIn
    rw [hD, hP88] at hIn
    exact ⟨by omega, by omega⟩
  have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val)
      (c.acctOrEmpty (ms[j.val]'hjLt).key).data.size x := hInJ
  exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB hiLt hjLt hNe (b.hNonDup i hNd) (b.hNonDup j hNdJ)
    hInFullJ hInFullI

theorem step_fee_block {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (P : LiqPrefixOut c ms sg ix pid) (pf : PFrame (P.b.dataPtr 0) (P.b.dataPtr 1) (P.b.dataPtr 2))
    {slotIdx liqFee freeCap legLock : UInt64} {s0 sPost : SvmState} {k : Unit → SolanaM Unit}
    (hi : slotIdx < MAX_LEGS)
    (hPre : MemStackOr P.b.sPre s0 (P.b.inDirtyDataSlots [0, 1, 2]))
    (hRt : RtMeta P.b.sPre s0) (hRoom : StackRoom s0 1200)
    (hCap0 : (PortfolioHeader.read s0 (P.b.dataPtr 2)).capital = freeCap)
    (hLock0 : (Leg.read s0 (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm = legLock)
    (hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hFee :
      (do
        if liqFee > 0 then
          let feeFree := if liqFee < freeCap then liqFee else freeCap
          let feeLock := liqFee - feeFree
          if feeFree > 0 then PortfolioHeader.set_capital (P.b.dataPtr 2) (freeCap - feeFree)
          if feeLock > 0 then
            Leg.set_lockedMm (legPtrAt (P.b.dataPtr 2) slotIdx) (legLock - feeLock)
            let _ ← PortfolioHeader.sub_totalLockedMm (P.b.dataPtr 2) feeLock
          let _ ← Dex.sub_totalCapital (P.b.dataPtr 0) liqFee
          let _ ← Dex.sub_vaultBalance (P.b.dataPtr 0) liqFee
          let dec ← Dex.get_decimals (P.b.dataPtr 0)
          let bump ← Dex.get_vaultBump (P.b.dataPtr 0)
          runLiqFeeCpi (P.b.slotPtr 0) (P.b.slotPtr 3) (P.b.slotPtr 4) (P.b.slotPtr 5) (P.b.slotPtr 6)
            dec bump liqFee
        k ()) s0 = .ok () sPost) :
    ∃ sM,
      k () sM = .ok () sPost ∧
      StackRoom sM 700 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ P.b.inDirtyDataSlots [0, 1, 2] x → ¬ P.b.inDirtySlots [5, 3] x → sM.mem x = P.b.sPre.mem x) ∧
      (Dex.read sM (P.b.dataPtr 0)).vaultBalance = (Dex.read s0 (P.b.dataPtr 0)).vaultBalance - liqFee ∧
      liqFee ≤ (Dex.read s0 (P.b.dataPtr 0)).vaultBalance ∧
      (dexSolvent (Dex.read s0 (P.b.dataPtr 0)) →
        dexBucketSum (Dex.read sM (P.b.dataPtr 0)) ≤ (Dex.read sM (P.b.dataPtr 0)).vaultBalance.toNat) ∧
      Market.read sM (P.b.dataPtr 1) = Market.read s0 (P.b.dataPtr 1) ∧
      sM.readU64 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.rawBasisOff) =
        s0.readU64 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.rawBasisOff) ∧
      sM.readU8 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.sideOff) =
        s0.readU8 (legPtrAt (P.b.dataPtr 2) slotIdx + Leg.sideOff) ∧
      (PortfolioHeader.read sM (P.b.dataPtr 2)).capital.toNat +
        (Leg.read sM (legPtrAt (P.b.dataPtr 2) slotIdx)).lockedMm.toNat =
        freeCap.toNat + legLock.toNat - liqFee.toNat ∧
      (Leg.read sM (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl =
        (Leg.read s0 (legPtrAt (P.b.dataPtr 2) slotIdx)).posPnl ∧
      LiqSplMem P.b liqFee sM ∧
      (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        Leg.read sM (legPtrAt (P.b.dataPtr 2) k) = Leg.read s0 (legPtrAt (P.b.dataPtr 2) k)) := by
  let b := P.b
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hVl := legSpanValid pf.vp hi
  have hSpanRaw : SpanValid (legPtrAt fData slotIdx + Leg.rawBasisOff) 8 := sub_span_valid hVl (by decide)
  have hSpanSide : SpanValid (legPtrAt fData slotIdx + Leg.sideOff) 1 := sub_span_valid hVl (by decide)
  split at hFee
  · rename_i hPos
    -- Fee > 0 path: update pfl (optional) + dex (sub capital & vaultBalance) + SPL fee CPI
    have hSpCapP : SpanValid (fData + PortfolioHeader.capitalOff) 8 := sub_span_valid pf.vp (by decide)
    have hSpTotL : SpanValid (fData + PortfolioHeader.totalLockedMmOff) 8 := sub_span_valid pf.vp (by decide)
    have hSpLegLk : SpanValid (legPtrAt fData slotIdx + Leg.lockedMmOff) 8 := sub_span_valid hVl (by decide)
    have hSpLegPnl : SpanValid (legPtrAt fData slotIdx + Leg.posPnlOff) 8 := sub_span_valid hVl (by decide)
    have hLpNat : (legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 :=
      legPtrAt_toNat pf.vp hi
    have hHi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have hPf2 : fData.toNat + 976 < 2 ^ 64 := by
      have h1 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := pf.vp.2
      have hPfl : PflOff.size.toNat = 976 := by decide
      omega
    have hLeg2 : (legPtrAt fData slotIdx).toNat + 104 < 2 ^ 64 := by
      have h1 : (legPtrAt fData slotIdx).toNat + Leg.size.toNat < 2 ^ 64 := hVl.2
      have hLeg : Leg.size.toNat = 104 := by decide
      omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hCapDisjLk : spansDisjoint (fData + PortfolioHeader.capitalOff) 8
        (legPtrAt fData slotIdx + Leg.lockedMmOff) 8 := by
      have h96 : Leg.lockedMmOff.toNat = 96 := rfl
      have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
      have hA1 : (fData + PortfolioHeader.capitalOff).toNat = fData.toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 : (legPtrAt fData slotIdx + Leg.lockedMmOff).toNat = (legPtrAt fData slotIdx).toNat + 96 :=
        u64_add_toNat_noWrap (by omega)
      left
      omega
    have hCapDisjTot : spansDisjoint (fData + PortfolioHeader.capitalOff) 8
        (fData + PortfolioHeader.totalLockedMmOff) 8 :=
      off_disj PortfolioHeader.capitalOff 8 PortfolioHeader.totalLockedMmOff 8 pf.vp
        (by decide) (by decide) (by decide)
    have hLkDisjTot : spansDisjoint (legPtrAt fData slotIdx + Leg.lockedMmOff) 8
        (fData + PortfolioHeader.totalLockedMmOff) 8 := by
      have h96 : Leg.lockedMmOff.toNat = 96 := rfl
      have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
      have hA1 : (fData + PortfolioHeader.totalLockedMmOff).toNat = fData.toNat + 16 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 : (legPtrAt fData slotIdx + Leg.lockedMmOff).toNat = (legPtrAt fData slotIdx).toNat + 96 :=
        u64_add_toNat_noWrap (by omega)
      right
      omega
    have hPnlDisjCap : spansDisjoint (legPtrAt fData slotIdx + Leg.posPnlOff) 8
        (fData + PortfolioHeader.capitalOff) 8 := by
      have h64 : Leg.posPnlOff.toNat = 64 := rfl
      have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
      have hA1 : (fData + PortfolioHeader.capitalOff).toNat = fData.toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 : (legPtrAt fData slotIdx + Leg.posPnlOff).toNat = (legPtrAt fData slotIdx).toNat + 64 :=
        u64_add_toNat_noWrap (by omega)
      right
      omega
    have hPnlDisjLk : spansDisjoint (legPtrAt fData slotIdx + Leg.posPnlOff) 8
        (legPtrAt fData slotIdx + Leg.lockedMmOff) 8 :=
      off_disj Leg.posPnlOff 8 Leg.lockedMmOff 8 hVl (by decide) (by decide) (by decide)
    have hPnlDisjTot : spansDisjoint (legPtrAt fData slotIdx + Leg.posPnlOff) 8
        (fData + PortfolioHeader.totalLockedMmOff) 8 := by
      have h64 : Leg.posPnlOff.toNat = 64 := rfl
      have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
      have hA1 : (fData + PortfolioHeader.totalLockedMmOff).toNat = fData.toNat + 16 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 : (legPtrAt fData slotIdx + Leg.posPnlOff).toNat = (legPtrAt fData slotIdx).toNat + 64 :=
        u64_add_toNat_noWrap (by omega)
      right
      omega
    have hStepPfl : ∃ sP,
        (do
          let _ ← Dex.sub_totalCapital dData liqFee
          let _ ← Dex.sub_vaultBalance dData liqFee
          let dec ← Dex.get_decimals dData
          let bump ← Dex.get_vaultBump dData
          runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
            dec bump liqFee
          k ()) sP = .ok () sPost ∧
        MemStackOr s0 sP (NoLegSRP fData slotIdx) ∧
        sP.stackSp = s0.stackSp ∧
        RtMeta b.sPre sP ∧
        (PortfolioHeader.read sP fData).capital = freeCap - (if liqFee < freeCap then liqFee else freeCap) ∧
        (Leg.read sP (legPtrAt fData slotIdx)).lockedMm =
          legLock - (liqFee - (if liqFee < freeCap then liqFee else freeCap)) ∧
        (Leg.read sP (legPtrAt fData slotIdx)).posPnl = (Leg.read s0 (legPtrAt fData slotIdx)).posPnl ∧
        (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
          Leg.read sP (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k)) := by
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      have hSub (sB : SvmState)
          (h1 : (if feeLock > 0 then (do
            Leg.set_lockedMm (legPtrAt fData slotIdx) (legLock - feeLock)
            let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
            let _ ← Dex.sub_totalCapital dData liqFee
            let _ ← Dex.sub_vaultBalance dData liqFee
            let dec ← Dex.get_decimals dData
            let bump ← Dex.get_vaultBump dData
            runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
              dec bump liqFee
            k ())
          else (do
            let _ ← Dex.sub_totalCapital dData liqFee
            let _ ← Dex.sub_vaultBalance dData liqFee
            let dec ← Dex.get_decimals dData
            let bump ← Dex.get_vaultBump dData
            runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
              dec bump liqFee
            k ())) sB = .ok () sPost)
          (hM : MemStackOr s0 sB (NoLegSRP fData slotIdx))
          (hSp : sB.stackSp = s0.stackSp) (hRtB : RtMeta b.sPre sB)
          (hCapB : (PortfolioHeader.read sB fData).capital = freeCap - feeFree)
          (hLockB : (Leg.read sB (legPtrAt fData slotIdx)).lockedMm = legLock)
          (hPnlB : (Leg.read sB (legPtrAt fData slotIdx)).posPnl =
            (Leg.read s0 (legPtrAt fData slotIdx)).posPnl)
          (hOthB : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
            Leg.read sB (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k)) :
          ∃ sP,
            (do
              let _ ← Dex.sub_totalCapital dData liqFee
              let _ ← Dex.sub_vaultBalance dData liqFee
              let dec ← Dex.get_decimals dData
              let bump ← Dex.get_vaultBump dData
              runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
                dec bump liqFee
              k ()) sP = .ok () sPost ∧
            MemStackOr s0 sP (NoLegSRP fData slotIdx) ∧
            sP.stackSp = s0.stackSp ∧
            RtMeta b.sPre sP ∧
            (PortfolioHeader.read sP fData).capital = freeCap - feeFree ∧
            (Leg.read sP (legPtrAt fData slotIdx)).lockedMm = legLock - feeLock ∧
            (Leg.read sP (legPtrAt fData slotIdx)).posPnl =
              (Leg.read s0 (legPtrAt fData slotIdx)).posPnl ∧
            (∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
              Leg.read sP (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k)) := by
        by_cases hFL : feeLock > 0
        · simp only [hFL, ↓reduceIte] at h1
          obtain ⟨_, s1, hL1, h1'⟩ := (bind_ok_iff ..).mp h1
          have hS1 := (storeU64_ok_iff ..).mp hL1
          have hRt1 := hRtB.trans (set_lockedMm_rt hL1)
          obtain ⟨_, s2, hL2, h2'⟩ := (bind_ok_iff ..).mp h1'
          obtain ⟨_, _, _, hS2⟩ := (subU64At_ok_iff ..).mp hL2
          have hRt2 := hRt1.trans (sub_totalLockedMm_rt hL2)
          have hF12 : SymFrame (NoLegSRP fData slotIdx) sB s2 := by
            have hW1 : SymFrame (WSpan (legPtrAt fData slotIdx + Leg.lockedMmOff) 8) sB s1 := by
              rw [hS1]
              exact SymFrame.of_writeU64 ..
            have hW2 : SymFrame (WSpan (fData + PortfolioHeader.totalLockedMmOff) 8) s1 s2 := by
              rw [hS2]
              exact SymFrame.of_writeU64 ..
            exact SymFrame.weaken (SymFrame.trans hW1 hW2) (by
              open Percolator.Verify.PromiseCoreKernelFootprints in
              foot_sub [NoLegSRP])
          have hSpB : sB.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
            rw [hSp]
            exact hRoom.2
          have hCap2 : (PortfolioHeader.read s2 fData).capital = freeCap - feeFree := by
            change s2.readU64 (fData + PortfolioHeader.capitalOff) = _
            rw [hS2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpTotL.2)
              (Nat.le_of_lt hSpCapP.2) hCapDisjTot.symm]
            rw [hS1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLegLk.2)
              (Nat.le_of_lt hSpCapP.2) hCapDisjLk.symm]
            exact hCapB
          have hLk2 : (Leg.read s2 (legPtrAt fData slotIdx)).lockedMm = legLock - feeLock := by
            change s2.readU64 (legPtrAt fData slotIdx + Leg.lockedMmOff) = _
            rw [hS2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpTotL.2)
              (Nat.le_of_lt hSpLegLk.2) hLkDisjTot.symm]
            rw [hS1, readU64_writeU64_same']
          have hPnl2 : (Leg.read s2 (legPtrAt fData slotIdx)).posPnl =
              (Leg.read s0 (legPtrAt fData slotIdx)).posPnl := by
            change s2.readU64 (legPtrAt fData slotIdx + Leg.posPnlOff) = _
            rw [hS2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpTotL.2)
              (Nat.le_of_lt hSpLegPnl.2) hPnlDisjTot.symm]
            rw [hS1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpLegLk.2)
              (Nat.le_of_lt hSpLegPnl.2) hPnlDisjLk.symm]
            exact hPnlB
          have hOth2 : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
              Leg.read s2 (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k) := fun k hk hNe => by
            rw [← hOthB k hk hNe]
            have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
            have hLkP : (legPtrAt fData k).toNat = fData.toNat + 144 + k.toNat * 104 :=
              legPtrAt_toNat pf.vp hkLt
            have hNeN : k.toNat ≠ slotIdx.toNat := fun e => hNe (UInt64.toNat_inj.mp e)
            refine Leg.read_eq_of_mem_agree (legSpanValid pf.vp hkLt) fun x hx => ?_
            unfold inSpan at hx
            have h16 : PortfolioHeader.totalLockedMmOff.toNat = 16 := rfl
            have h96 : Leg.lockedMmOff.toNat = 96 := rfl
            have hA1 : (fData + PortfolioHeader.totalLockedMmOff).toNat = fData.toNat + 16 :=
              u64_add_toNat_noWrap (by omega)
            have hA2 : (legPtrAt fData slotIdx + Leg.lockedMmOff).toNat = (legPtrAt fData slotIdx).toNat + 96 :=
              u64_add_toNat_noWrap (by omega)
            have hLegS : Leg.size.toNat = 104 := by decide
            have hEq2 : s2.mem x = s1.mem x := by
              change s2.readU8 x = s1.readU8 x
              rw [hS2]
              exact readU8_writeU64_disj s1 (fData + PortfolioHeader.totalLockedMmOff) x _ (by omega) (by omega)
            have hEq1 : s1.mem x = sB.mem x := by
              change s1.readU8 x = sB.readU8 x
              rw [hS1]
              exact readU8_writeU64_disj sB (legPtrAt fData slotIdx + Leg.lockedMmOff) x _ (by omega) (by omega)
            exact (hEq2.trans hEq1).symm
          exact ⟨s2, h2', hM.trans_same (hF12.mem.to_memStackOr hSpB),
            (by rw [hS2, hS1]
                exact hSp), hRt2, hCap2, hLk2, hPnl2, hOth2⟩
        · simp only [hFL, ↓reduceIte] at h1
          have hFL0 : feeLock = 0 := UInt64.toNat_inj.mp (by
            have hNot : ¬ (0 < feeLock.toNat) := fun h => hFL (UInt64.lt_iff_toNat_lt.mpr h)
            have : (0 : UInt64).toNat = 0 := rfl
            omega)
          refine ⟨sB, h1, hM, hSp, hRtB, hCapB, ?_, hPnlB, hOthB⟩
          rw [hFL0, UInt64.sub_zero]
          exact hLockB
      by_cases hFF : feeFree > 0
      · simp only [feeFree, hFF, ↓reduceIte] at hFee
        obtain ⟨_, s1, hC1, hFee'⟩ := (bind_ok_iff ..).mp hFee
        have hS1 := (storeU64_ok_iff ..).mp hC1
        have hRt1 := hRt.trans (set_capital_rt hC1)
        have hF1 : SymFrame (NoLegSRP fData slotIdx) s0 s1 := by
          have hW : SymFrame (WSpan (fData + PortfolioHeader.capitalOff) 8) s0 s1 := by
            rw [hS1]
            exact SymFrame.of_writeU64 ..
          exact SymFrame.weaken hW (by
            open Percolator.Verify.PromiseCoreKernelFootprints in
            foot_sub [NoLegSRP])
        have hCap1 : (PortfolioHeader.read s1 fData).capital = freeCap - feeFree := by
          change s1.readU64 (fData + PortfolioHeader.capitalOff) = _
          rw [hS1, readU64_writeU64_same']
        have hLk1 : (Leg.read s1 (legPtrAt fData slotIdx)).lockedMm = legLock := by
          change s1.readU64 (legPtrAt fData slotIdx + Leg.lockedMmOff) = _
          rw [hS1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCapP.2)
            (Nat.le_of_lt hSpLegLk.2) hCapDisjLk]
          exact hLock0
        have hPnl1 : (Leg.read s1 (legPtrAt fData slotIdx)).posPnl =
            (Leg.read s0 (legPtrAt fData slotIdx)).posPnl := by
          change s1.readU64 (legPtrAt fData slotIdx + Leg.posPnlOff) = _
          rw [hS1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCapP.2)
            (Nat.le_of_lt hSpLegPnl.2) hPnlDisjCap.symm]
          rfl
        have hOth1 : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
            Leg.read s1 (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k) := fun k hk _ => by
          have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
          have hLkP : (legPtrAt fData k).toNat = fData.toNat + 144 + k.toNat * 104 :=
            legPtrAt_toNat pf.vp hkLt
          refine Leg.read_eq_of_mem_agree (legSpanValid pf.vp hkLt) fun x hx => ?_
          unfold inSpan at hx
          have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
          have hA1 : (fData + PortfolioHeader.capitalOff).toNat = fData.toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          have hLegS : Leg.size.toNat = 104 := by decide
          have hEq1 : s1.mem x = s0.mem x := by
            change s1.readU8 x = s0.readU8 x
            rw [hS1]
            exact readU8_writeU64_disj s0 (fData + PortfolioHeader.capitalOff) x _ (by omega) (by omega)
          exact hEq1.symm
        exact hSub s1 hFee' (hF1.mem.to_memStackOr hRoom.2) (hS1 ▸ rfl) hRt1 hCap1 hLk1 hPnl1 hOth1
      · simp only [feeFree, hFF, ↓reduceIte] at hFee
        have hFF0 : feeFree = 0 := UInt64.toNat_inj.mp (by
          have hNot : ¬ (0 < feeFree.toNat) := fun h => hFF (UInt64.lt_iff_toNat_lt.mpr h)
          have : (0 : UInt64).toNat = 0 := rfl
          omega)
        exact hSub s0 hFee (MemStackOr.refl _ _) rfl hRt
          (by rw [hFF0, UInt64.sub_zero]
              exact hCap0) hLock0 rfl (fun _ _ _ => rfl)
    obtain ⟨sP, hDexSteps, hMsoP, hSpP, hRtP, hCapP, hLkP, hPnlP, hOthP⟩ := hStepPfl
    obtain ⟨_, sD1, hSubC, hDexSteps⟩ := (bind_ok_iff ..).mp hDexSteps
    obtain ⟨hCapLe, _, _, hSD1⟩ := (subU64At_ok_iff ..).mp hSubC
    have hRtD1 := hRtP.trans (sub_totalCapital_rt hSubC)
    obtain ⟨_, sD2, hSubV, hDexSteps⟩ := (bind_ok_iff ..).mp hDexSteps
    obtain ⟨hVbLe, _, _, hSD2⟩ := (subU64At_ok_iff ..).mp hSubV
    have hRtD2 := hRtD1.trans (sub_vaultBalance_rt hSubV)
    obtain ⟨dec, sD3, hDec, hDexSteps⟩ := (bind_ok_iff ..).mp hDexSteps
    obtain ⟨_, hD3Eq⟩ := (loadU8_ok_iff ..).mp hDec
    subst sD3
    obtain ⟨bump, sD4, hBump, hDexSteps⟩ := (bind_ok_iff ..).mp hDexSteps
    obtain ⟨_, hD4Eq⟩ := (loadU8_ok_iff ..).mp hBump
    subst sD4
    obtain ⟨_, sM, hX, hK⟩ := (bind_ok_iff ..).mp hDexSteps
    have hSpD2 : sD2.stackSp = s0.stackSp := by
      rw [hSD2, hSD1]
      exact hSpP
    have hRoomD2 : StackRoom sD2 449 :=
      ⟨by have := hRoom.1
          rw [hSpD2]
          omega,
       by have := hRoom.2
          rw [hSpD2]
          omega⟩
    have hMso0D2 : MemStackOr s0 sD2 (fun x => Rec dData 136 x ∨ NoLegSRP fData slotIdx x) := by
      have hFD : SymFrame (Rec dData 136) sP sD2 := by
        have hW1 : SymFrame (WSpan (dData + Dex.totalCapitalOff) 8) sP sD1 := by
          rw [hSD1]
          exact SymFrame.of_writeU64 ..
        have hW2 : SymFrame (WSpan (dData + Dex.vaultBalanceOff) 8) sD1 sD2 := by
          rw [hSD2]
          exact SymFrame.of_writeU64 ..
        exact SymFrame.weaken (SymFrame.trans hW1 hW2) (by
          open Percolator.Verify.PromiseCoreKernelFootprints in
          foot_sub [])
      have hSpP2 : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rw [hSpP]
        exact hRoom.2
      exact (hMsoP.weaken fun _ h => .inr h).trans_same
        ((hFD.mem.to_memStackOr hSpP2).weaken fun _ h => .inl h)
    have hPreD2 : MemStackOr b.sPre sD2 (b.inDirtyDataSlots [0, 1, 2]) :=
      hPre.trans_same (hMso0D2.weaken fun x hx => by
        rcases hx with hD | hP
        · refine ⟨0, by simp, P.nd 0, ?_⟩
          have hIn := rec_inSpan pf.vd (by decide) hD
          unfold inSpan at hIn
          unfold inSpanNat
          change (P.b.dataPtr 0).toNat ≤ x.toNat ∧
            x.toNat < (P.b.dataPtr 0).toNat + ((P.b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
          have hSz0 := P.hSz0
          omega
        · refine ⟨2, by simp, P.nd 2, ?_⟩
          simp only [NoLegSRP] at hP
          have hIn := rec_inSpan pf.vp (by decide) hP.1
          unfold inSpan at hIn
          unfold inSpanNat
          change (P.b.dataPtr 2).toNat ≤ x.toNat ∧
            x.toNat < (P.b.dataPtr 2).toNat + ((P.b.acct 2).data.size + ABI.maxPermittedDataIncrease.toNat)
          have hSz2 := P.hSz2
          omega)
    have hKey6 : b.key 6 = P.tok.key := by
      unfold TxSlotBundle.key TxSlotBundle.accMeta
      simp only [P.hMs]
      rfl
    have hTokKey : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId :=
      hKey6 ▸ P.hLink.2.2.2.2.2.2
    obtain ⟨hCpiMem, hCpiSp, hEff⟩ := xfer_frame_default b P.nd hTokKey hPreD2 hRtD2 hRoomD2 hX
    have hRoomM : StackRoom sM 700 := by
      have hSpM : sM.stackSp = s0.stackSp - 448 := hCpiSp.trans (congrArg (· - 448) hSpD2)
      have h1 := hRoom.1
      have h2 := hRoom.2
      have h448 : (448 : UInt64).toNat = 448 := rfl
      have hSub : (s0.stackSp - 448).toNat = s0.stackSp.toNat - 448 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h448]
      change 700 ≤ sM.stackSp.toNat ∧ sM.stackSp.toNat ≤ STACK_MEM_HI.toNat
      rw [hSpM, hSub]
      omega
    have hFrameM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ b.inDirtyDataSlots [0, 1, 2] x → ¬ b.inDirtySlots [5, 3] x → sM.mem x = b.sPre.mem x := by
      intro x hLo hN012 hN53
      rw [hCpiMem x hLo hN53]
      exact hPreD2 x (by
        rintro (hSt | hD)
        · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          omega
        · exact hN012 hD)
    have hSlotEq (i : Fin 7) (hNot : i.val ∉ ([5, 3] : List Nat)) {x : Ptr}
        (hIn : inSpanNat (b.dataPtr i.val) (b.acct i).data.size x) :
        sM.mem x = sD2.mem x := by
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
        have hI := b.slot_info (P.nd i)
        have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 := by
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have := hI.2.1
          exact u64_add_toNat_noWrap (by omega)
        unfold inSpanNat at hIn
        change (b.slotPtr i.val + 88).toNat ≤ x.toNat ∧ _ at hIn
        rw [hP88] at hIn
        have := hI.1
        omega
      exact hCpiMem x hLo (slot_in_dirty_data_disj b (P.nd i) hNot hIn)
    have hDexEqM : Dex.read sM dData = Dex.read sD2 dData :=
      Dex.read_eq_of_mem_agree pf.vd fun x hx =>
        (hSlotEq 0 (by decide) (by rw [P.hSz0]
                                   exact hx)).symm
    have hMktEqM : Market.read sM mData = Market.read sD2 mData :=
      Market.read_eq_of_mem_agree pf.vm fun x hx =>
        (hSlotEq 1 (by decide) (by rw [P.hSz1]
                                   exact hx)).symm
    have hMktEq0 : Market.read sD2 mData = Market.read s0 mData :=
      Market.read_eq_of_memStackOr pf.vm hMso0D2 fun x hx hW => by
        rcases hW with hD | hP
        · exact not_inSpan_of_spansDisjoint pf.dm hx (rec_inSpan pf.vd (by decide) hD)
        · simp only [NoLegSRP] at hP
          exact not_inSpan_of_spansDisjoint pf.mp (rec_inSpan pf.vp (by decide) hP.1) hx
    have hDexEqP : Dex.read sP dData = Dex.read s0 dData :=
      Dex.read_eq_of_memStackOr pf.vd hMsoP fun x hx hP => by
        simp only [NoLegSRP] at hP
        exact not_inSpan_of_spansDisjoint pf.dp (rec_inSpan pf.vp (by decide) hP.1) hx
    have hSpCap : SpanValid (dData + Dex.totalCapitalOff) 8 := sub_span_valid pf.vd (by decide)
    have hSpVb : SpanValid (dData + Dex.vaultBalanceOff) 8 := sub_span_valid pf.vd (by decide)
    have hDisjCV := off_disj Dex.totalCapitalOff 8 Dex.vaultBalanceOff 8 pf.vd (by decide) (by decide) (by decide)
    have hD2Unch (off : UInt64) (hFit : off.toNat + 8 ≤ Dex.size.toNat)
        (hNC : off.toNat + 8 ≤ Dex.totalCapitalOff.toNat ∨ Dex.totalCapitalOff.toNat + 8 ≤ off.toNat)
        (hNV : off.toNat + 8 ≤ Dex.vaultBalanceOff.toNat ∨ Dex.vaultBalanceOff.toNat + 8 ≤ off.toNat) :
        sD2.readU64 (dData + off) = s0.readU64 (dData + off) := by
      have hSpO : SpanValid (dData + off) 8 := sub_span_valid pf.vd hFit
      have hDC := off_disj Dex.totalCapitalOff 8 off 8 pf.vd (by decide) hFit hNC.symm
      have hDV := off_disj Dex.vaultBalanceOff 8 off 8 pf.vd (by decide) hFit hNV.symm
      rw [hSD2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpVb.2) (Nat.le_of_lt hSpO.2) hDV]
      rw [hSD1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCap.2) (Nat.le_of_lt hSpO.2) hDC]
      exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpO.2) fun x hx => by
        have hInD : inSpan dData Dex.size x := by
          have h2 : dData.toNat + Dex.size.toNat < 2 ^ 64 := pf.vd.2
          have hAdd : (dData + off).toNat = dData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hx
          unfold inSpan
          omega
        exact hMsoP x fun hW => hW.elim
          (fun hSt => by
            have := hSpO.1
            unfold inSpanNat at hx
            omega)
          (fun hP => by
            simp only [NoLegSRP] at hP
            exact not_inSpan_of_spansDisjoint pf.dp (rec_inSpan pf.vp (by decide) hP.1) hInD)
    have hCapLe' : liqFee ≤ (Dex.read s0 dData).totalCapital := by
      have hEq : sP.readU64 (dData + Dex.totalCapitalOff) = (Dex.read s0 dData).totalCapital :=
        congrArg Dex.totalCapital hDexEqP
      exact UInt64.le_iff_toNat_le.mpr (hEq ▸ hCapLe)
    have hVbLe' : liqFee ≤ (Dex.read s0 dData).vaultBalance := by
      have hEq1 : sD1.readU64 (dData + Dex.vaultBalanceOff) = (Dex.read s0 dData).vaultBalance := by
        rw [hSD1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCap.2) (Nat.le_of_lt hSpVb.2) hDisjCV]
        exact congrArg Dex.vaultBalance hDexEqP
      exact UInt64.le_iff_toNat_le.mpr (hEq1 ▸ hVbLe)
    have hD2Cap : (Dex.read sD2 dData).totalCapital = (Dex.read s0 dData).totalCapital - liqFee := by
      change sD2.readU64 (dData + Dex.totalCapitalOff) = _
      rw [hSD2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpVb.2) (Nat.le_of_lt hSpCap.2) hDisjCV.symm]
      rw [hSD1, readU64_writeU64_same']
      have hEq : sP.readU64 (dData + Dex.totalCapitalOff) = (Dex.read s0 dData).totalCapital :=
        congrArg Dex.totalCapital hDexEqP
      rw [← hEq]
      exact (subU64At_ok_iff ..).mp hSubC |>.2.1
    have hD2Vb : (Dex.read sD2 dData).vaultBalance = (Dex.read s0 dData).vaultBalance - liqFee := by
      change sD2.readU64 (dData + Dex.vaultBalanceOff) = _
      rw [hSD2, readU64_writeU64_same']
      have hEq1 : sD1.readU64 (dData + Dex.vaultBalanceOff) = (Dex.read s0 dData).vaultBalance := by
        rw [hSD1, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpCap.2) (Nat.le_of_lt hSpVb.2) hDisjCV]
        exact congrArg Dex.vaultBalance hDexEqP
      rw [← hEq1]
      exact (subU64At_ok_iff ..).mp hSubV |>.2.1
    have hLPos : (legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 :=
      legPtrAt_toNat pf.vp hi
    have hVl2 : (legPtrAt fData slotIdx).toNat + 104 < 2 ^ 64 := by
      have hLeg : Leg.size.toNat = 104 := by decide
      have := hVl.2
      change (legPtrAt fData slotIdx).toNat + Leg.size.toNat < 2 ^ 64 at this
      omega
    have hRawM : sM.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) =
        s0.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) := by
      have hC : sM.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) =
          sD2.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff) :=
        readU64_eq_of_mem_agree (Nat.le_of_lt hSpanRaw.2) fun x hx =>
          hSlotEq 2 (by decide) (by
            have hHi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
            have hPfl : PflOff.size.toNat = 976 := by decide
            have h48 : Leg.rawBasisOff.toNat = 48 := rfl
            have hAdd : (legPtrAt fData slotIdx + Leg.rawBasisOff).toNat = (legPtrAt fData slotIdx).toNat + 48 :=
              u64_add_toNat_noWrap (by omega)
            rw [P.hSz2]
            unfold inSpanNat at hx ⊢
            change fData.toNat ≤ x.toNat ∧ x.toNat < fData.toNat + PflOff.size.toNat
            omega)
      rw [hC]
      refine rd64_of_mso hSpanRaw hMso0D2 fun x hx hW => ?_
      have hInP : inSpan fData PflOff.size x := by
        have hHi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
        have hPfl : PflOff.size.toNat = 976 := by decide
        have h48 : Leg.rawBasisOff.toNat = 48 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hAdd : (legPtrAt fData slotIdx + Leg.rawBasisOff).toNat = (legPtrAt fData slotIdx).toNat + 48 :=
          u64_add_toNat_noWrap (by omega)
        unfold inSpan at hx ⊢
        omega
      rcases hW with hD | hP
      · exact not_inSpan_of_spansDisjoint pf.dp hInP (rec_inSpan pf.vd (by decide) hD)
      · have hLeg48 := (wspan_leg (p := fData) (i := slotIdx) (c := Leg.rawBasisOff) (k := 8) hi (by decide)).mp
          (inSpan_to_wspan hSpanRaw.2 hx)
        simp only [NoLegSRP] at hP
        exact hP.2.2 ⟨hLeg48.2.1, hLeg48.2.2⟩
    have hSideM : sM.readU8 (legPtrAt fData slotIdx + Leg.sideOff) =
        s0.readU8 (legPtrAt fData slotIdx + Leg.sideOff) := by
      have hInP2 : inSpanNat fData (b.acct 2).data.size (legPtrAt fData slotIdx + Leg.sideOff) := by
        have hHi8 : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
        have hPfl : PflOff.size.toNat = 976 := by decide
        have h1 : Leg.sideOff.toNat = 1 := rfl
        have hAdd : (legPtrAt fData slotIdx + Leg.sideOff).toNat = (legPtrAt fData slotIdx).toNat + 1 :=
          u64_add_toNat_noWrap (by omega)
        rw [P.hSz2]
        unfold inSpanNat
        omega
      have hC : sM.readU8 (legPtrAt fData slotIdx + Leg.sideOff) =
          sD2.readU8 (legPtrAt fData slotIdx + Leg.sideOff) := hSlotEq 2 (by decide) hInP2
      rw [hC]
      refine rd8_of_mso hSpanSide.1 hMso0D2 fun hW => ?_
      have hInP : inSpan fData PflOff.size (legPtrAt fData slotIdx + Leg.sideOff) := by
        rw [P.hSz2] at hInP2
        exact hInP2
      rcases hW with hD | hP
      · exact not_inSpan_of_spansDisjoint pf.dp hInP (rec_inSpan pf.vd (by decide) hD)
      · have hW1 : WSpan (legPtrAt fData slotIdx + Leg.sideOff) 1 (legPtrAt fData slotIdx + Leg.sideOff) :=
          inSpan_to_wspan hSpanSide.2 (by
            unfold inSpanNat
            omega)
        have hLeg1 := (wspan_leg (p := fData) (i := slotIdx) (c := Leg.sideOff) (k := 1) hi (by decide)).mp hW1
        simp only [NoLegSRP] at hP
        exact hP.2.1 ⟨hLeg1.2.1, hLeg1.2.2⟩
    have hPflEqMD2 : ∀ x, inSpanNat fData (b.acct 2).data.size x → sM.mem x = sP.mem x := fun x hx => by
      have h1 := hSlotEq 2 (by decide) hx
      have hInP : inSpan fData PflOff.size x := by
        rw [P.hSz2] at hx
        exact hx
      have hNotD (y : Ptr) (hy : inSpan dData Dex.size y) : y ≠ x := fun hEq =>
        not_inSpan_of_spansDisjoint pf.dp hInP (hEq ▸ hy)
      have hD2P : sD2.mem x = sP.mem x := by
        have hInCap : ¬ inSpanNat (dData + Dex.totalCapitalOff) 8 x := fun hC =>
          hNotD x (by
            have h2 : dData.toNat + Dex.size.toNat < 2 ^ 64 := pf.vd.2
            have hFit : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat := by decide
            have hA : (dData + Dex.totalCapitalOff).toNat = dData.toNat + Dex.totalCapitalOff.toNat :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hC
            unfold inSpan
            omega) rfl
        have hInVb : ¬ inSpanNat (dData + Dex.vaultBalanceOff) 8 x := fun hV =>
          hNotD x (by
            have h2 : dData.toNat + Dex.size.toNat < 2 ^ 64 := pf.vd.2
            have hFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
            have hA : (dData + Dex.vaultBalanceOff).toNat = dData.toNat + Dex.vaultBalanceOff.toNat :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hV
            unfold inSpan
            omega) rfl
        change sD2.readU8 x = sP.readU8 x
        rw [hSD2, readU8_writeU64_disj sD1 (dData + Dex.vaultBalanceOff) x _ (Nat.le_of_lt hSpVb.2) (by
          unfold inSpanNat at hInVb
          omega)]
        rw [hSD1, readU8_writeU64_disj sP (dData + Dex.totalCapitalOff) x _ (Nat.le_of_lt hSpCap.2) (by
          unfold inSpanNat at hInCap
          omega)]
      exact h1.trans hD2P
    have hCapM : (PortfolioHeader.read sM fData).capital =
        freeCap - (if liqFee < freeCap then liqFee else freeCap) := by
      rw [← hCapP]
      exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpCapP.2) fun x hx =>
        hPflEqMD2 x (by
          have h2 := pf.vp.2
          have h88 : PortfolioHeader.capitalOff.toNat = 88 := rfl
          have hA : (fData + PortfolioHeader.capitalOff).toNat = fData.toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          rw [P.hSz2]
          unfold inSpanNat at hx ⊢
          have : PflOff.size.toNat = 976 := by decide
          omega)
    have hLkM : (Leg.read sM (legPtrAt fData slotIdx)).lockedMm =
        legLock - (liqFee - (if liqFee < freeCap then liqFee else freeCap)) := by
      rw [← hLkP]
      exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpLegLk.2) fun x hx =>
        hPflEqMD2 x (by
          have h2 := pf.vp.2
          have h96 : Leg.lockedMmOff.toNat = 96 := rfl
          have hA : (legPtrAt fData slotIdx + Leg.lockedMmOff).toNat = (legPtrAt fData slotIdx).toNat + 96 :=
            u64_add_toNat_noWrap (by
              have := hVl.2
              have : Leg.size.toNat = 104 := by decide
              omega)
          rw [P.hSz2]
          unfold inSpanNat at hx ⊢
          have : PflOff.size.toNat = 976 := by decide
          omega)
    have hPnlM : (Leg.read sM (legPtrAt fData slotIdx)).posPnl =
        (Leg.read s0 (legPtrAt fData slotIdx)).posPnl := by
      rw [← hPnlP]
      exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpLegPnl.2) fun x hx =>
        hPflEqMD2 x (by
          have h2 := pf.vp.2
          have h64 : Leg.posPnlOff.toNat = 64 := rfl
          have hA : (legPtrAt fData slotIdx + Leg.posPnlOff).toNat = (legPtrAt fData slotIdx).toNat + 64 :=
            u64_add_toNat_noWrap (by
              have := hVl.2
              have : Leg.size.toNat = 104 := by decide
              omega)
          rw [P.hSz2]
          unfold inSpanNat at hx ⊢
          have : PflOff.size.toNat = 976 := by decide
          omega)
    have hPostAvailM : (PortfolioHeader.read sM fData).capital.toNat +
        (Leg.read sM (legPtrAt fData slotIdx)).lockedMm.toNat =
        freeCap.toNat + legLock.toNat - liqFee.toNat := by
      rw [hCapM, hLkM]
      by_cases hLt : liqFee < freeCap
      · simp only [hLt, ↓reduceIte, UInt64.sub_self, UInt64.sub_zero]
        have hLtN : liqFee.toNat < freeCap.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hLtN))]
        omega
      · simp only [hLt, ↓reduceIte, UInt64.sub_self]
        have hGeN : freeCap.toNat ≤ liqFee.toNat := by
          have := UInt64.not_lt.mp hLt
          exact UInt64.le_iff_toNat_le.mp this
        have hSub1 : (liqFee - freeCap).toNat = liqFee.toNat - freeCap.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hGeN)
        have hSub2 : (legLock - (liqFee - freeCap)).toNat = legLock.toNat - (liqFee - freeCap).toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
    have hOthM : ∀ k : UInt64, k.toNat < 8 → k ≠ slotIdx →
        Leg.read sM (legPtrAt fData k) = Leg.read s0 (legPtrAt fData k) := fun k hk hNe => by
      rw [← hOthP k hk hNe]
      have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
      have hLkP : (legPtrAt fData k).toNat = fData.toNat + 144 + k.toNat * 104 :=
        legPtrAt_toNat pf.vp hkLt
      have hLegS : Leg.size.toNat = 104 := by decide
      have hPflS : PflOff.size.toNat = 976 := by decide
      exact Leg.read_eq_of_mem_agree (legSpanValid pf.vp hkLt) fun x hx => by
        unfold inSpan at hx
        exact (hPflEqMD2 x (by
          rw [P.hSz2]
          unfold inSpanNat
          omega)).symm
    refine ⟨sM, hK, hRoomM, hFrameM, ?_, hVbLe', ?_, hMktEqM.trans hMktEq0, hRawM, hSideM,
      hPostAvailM, hPnlM, Or.inr ⟨hPos, sD2, hEff⟩, hOthM⟩
    · rw [hDexEqM, hD2Vb]
    · intro hSol
      change dexBucketSum (Dex.read sM dData) ≤ (Dex.read sM dData).vaultBalance.toNat
      change dexSolvent (Dex.read s0 dData) at hSol
      rw [hDexEqM]
      unfold dexSolvent at hSol
      unfold dexBucketSum
      have hBuf : (Dex.read sD2 dData).totalBuffer = (Dex.read s0 dData).totalBuffer :=
        hD2Unch Dex.totalBufferOff (by decide) (by decide) (by decide)
      have hIns : (Dex.read sD2 dData).totalInsurance = (Dex.read s0 dData).totalInsurance :=
        hD2Unch Dex.totalInsuranceOff (by decide) (by decide) (by decide)
      have hRes : (Dex.read sD2 dData).totalResidual = (Dex.read s0 dData).totalResidual :=
        hD2Unch Dex.totalResidualOff (by decide) (by decide) (by decide)
      have hRew : (Dex.read sD2 dData).totalRewards = (Dex.read s0 dData).totalRewards :=
        hD2Unch Dex.totalRewardsOff (by decide) (by decide) (by decide)
      rw [hD2Cap, hD2Vb, hBuf, hIns, hRes, hRew]
      rw [UInt64.toNat_sub_of_le _ _ hCapLe', UInt64.toNat_sub_of_le _ _ hVbLe']
      have hC' := UInt64.le_iff_toNat_le.mp hCapLe'
      have hV' := UInt64.le_iff_toNat_le.mp hVbLe'
      omega
  · -- Fee == 0 path: zero state mutation
    rename_i hNotPos
    have hFee0 : liqFee = 0 := UInt64.toNat_inj.mp (by
      have hN : ¬ (0 < liqFee.toNat) := fun h => hNotPos (UInt64.lt_iff_toNat_lt.mpr h)
      have : (0 : UInt64).toNat = 0 := rfl
      omega)
    refine ⟨s0, hFee, hRoom.mono (by decide), ?_,
      by rw [hFee0, UInt64.sub_zero],
      by rw [hFee0]
         exact UInt64.zero_le,
      fun hSol => hSol, rfl, rfl, rfl,
      by rw [hCap0, hLock0, hFee0]
         have : (0 : UInt64).toNat = 0 := rfl
         omega,
      rfl,
      Or.inl ⟨hFee0, fun x hLo hIn53 => hPre x fun hW => hW.elim
        (fun hLt => by
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          omega)
        (fun hIn012 => by
          obtain ⟨i, hi, hNdI, hDataI⟩ := hIn012
          obtain ⟨j, hj, hNdJ, hFullJ⟩ := hIn53
          have hNe : i.val ≠ j.val := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
            omega
          have hInfoI := b.slot_info hNdI
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 :=
            u64_add_toNat_noWrap (by
              have := hInfoI.2.1
              omega)
          have hFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
              (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size x := by
            have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b.slotPtr i.val := rfl
            have hEqSz : (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size =
                (b.acct i).data.size := rfl
            have hD1 : (b.slotPtr i.val + 88).toNat ≤ x.toNat := hDataI.1
            have hD2 : x.toNat < (b.slotPtr i.val + 88).toNat +
                ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) := hDataI.2
            unfold inSlotFull
            rw [hEqSlot, hEqSz]
            exact ⟨by omega, by omega⟩
          exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB
            (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen) hNe
            (b.hNonDup i hNdI) (b.hNonDup j hNdJ) hFullJ hFullI)⟩,
      fun _ _ _ => rfl⟩
    intro x hLo hN012 _
    exact hPre x fun hW => hW.elim
      (fun hLt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      hN012


end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
