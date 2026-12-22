import Percolator.Core.Proofs.LiquidateDslNVMode1Fee
import Percolator.Core.Proofs.LiquidateDslNVFixM1

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.ConstructiveAuto (tokenTransferCheckedSigned_succeeds_general)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_iff_spanValid)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFwd (leg_in_pfl wall_sub)
open Percolator.Verify.TypedChainComposition (concreteTypedWorld)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Generic Mode 1 Fee + SPL CPI Stage (Parameterized over Chain, Victim, Taker, Fee) -/

theorem liq1_spl_facts_cap :
    SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct liqMintK liqVaultK 100_000 6 := by
  constructor
  all_goals decide +kernel

private theorem subU64At_gen_fwd {p off v val err : UInt64} {s : SvmState}
    (hRd : s.readU64 (p + off) = v) (hLe : val ≤ v) :
    subU64At p off val err s = .ok (v - val) (s.writeU64 (p + off) (v - val)) :=
  (subU64At_ok_iff p off val err (v - val) s (s.writeU64 (p + off) (v - val))).mpr
    ⟨hRd.symm ▸ UInt64.le_iff_toNat_le.mp hLe, hRd ▸ rfl, by
      rw [UInt64.toNat_sub_of_le _ _ hLe, hRd], hRd ▸ rfl⟩

private theorem tbw_in_slot_gen {p x : Ptr} {sz : Nat}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hSz : sz = 165) (hIn : inSpan (AccountView.dataPtr p + 64) 8 x) :
    inSlotFull p sz x := by
  have hD := dataPtr_toNat_of_lt (a := p) (by omega)
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 88 + 64 := by
    rw [u64_add_toNat_noWrap (by omega), hD, h64n]
  unfold inSpan at hIn
  unfold inSlotFull inSpanNat
  omega

private theorem dex_upd2_dec {D0 : Dex} {a b : UInt64} {v : UInt8} (h : D0.decimals = v) :
    ({ ({ D0 with totalCapital := a } : Dex) with vaultBalance := b } : Dex).decimals = v := h

private theorem dex_upd2_bump {D0 : Dex} {a b : UInt64} {v : UInt8} (h : D0.vaultBump = v) :
    ({ ({ D0 with totalCapital := a } : Dex) with vaultBalance := b } : Dex).vaultBump = v := h

private theorem dex_get_decimals_gen {d : Ptr} {s : SvmState} {D : Dex} {v : UInt8}
    (hR : Dex.read s d = D) (hV : D.decimals = v) : Dex.get_decimals d s = .ok v s := by
  have h1 : s.readU8 (d + Dex.decimalsOff) = v := (congrArg Dex.decimals hR).trans hV
  exact (loadU8_ok_iff ..).mpr ⟨h1.symm, rfl⟩

private theorem dex_get_vaultBump_gen {d : Ptr} {s : SvmState} {D : Dex} {v : UInt8}
    (hR : Dex.read s d = D) (hV : D.vaultBump = v) : Dex.get_vaultBump d s = .ok v s := by
  have h1 : s.readU8 (d + Dex.vaultBumpOff) = v := (congrArg Dex.vaultBump hR).trans hV
  exact (loadU8_ok_iff ..).mpr ⟨h1.symm, rfl⟩

theorem liq1_stage_fee_gen {c : Chain} {ms : List TxAccMeta}
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hNd : ∀ i : Fin ms.length, i.val < 8 → S.slots.nonDup i = true)
    (hA0 : S.slots.acct ⟨0, by omega⟩ = liq1DexAcct)
    (hA1 : S.slots.acct ⟨1, by omega⟩ = mkLiq1MktAcct)
    (hA3 : S.slots.acct ⟨3, by omega⟩ = liq0DestAcct)
    (hA4 : S.slots.acct ⟨4, by omega⟩ = Core.Abi.abiMintAcct)
    (hA5 : S.slots.acct ⟨5, by omega⟩ = liq1VaultAcct)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK4 : (ms[4]'(by omega)).key = liqMintK)
    (hK5 : (ms[5]'(by omega)).key = liqVaultK)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW3 : (ms[3]'(by omega)).isWritable = true)
    (hW5 : (ms[5]'(by omega)).isWritable = true)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hSz7 : (S.slots.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat)
    {H1 : PortfolioHeader} {L1 : Leg} {lk0 totLk0 fee : UInt64}
    {trailStart trailCnt : Ptr}
    (hTotLk0 : H1.totalLockedMm = totLk0)
    (hFeeTot : fee ≤ totLk0) (hFee5900 : fee ≤ 5_900_000)
    (hSpl : SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct liqMintK liqVaultK fee 6)
    {sSet sFc : SvmState}
    (hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCtxFc :
      let b := S.slots
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 H1 L1)
    (hPlainFc : PlainEq S.slots.sPre sFc)
    (hSpFc : sFc.stackSp = (sSet.stackSp - 8) - 40)
    (hFc0 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hFc1 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.mktArrOff) =
      (sSet.stackSp - 8) - 40 + 40)
    (hFc2 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.nArrOff) = 1)
    (hFc3 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.trailStartOff) = trailStart)
    (hFc4 : sFc.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.trailCntOff) = trailCnt)
    (hArr0 : sFc.readU64 ((sSet.stackSp - 8) - 40 + 40) = S.slots.slotPtr 1) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let lData := b.dataPtr 7
    let fc := (sSet.stackSp - 8) - 40
    let D' : Dex := { liq1D0 with totalCapital := 5_900_000 - fee, vaultBalance := 5_900_000 - fee }
    let H' : PortfolioHeader := { H1 with totalLockedMm := totLk0 - fee }
    let L' : Leg := { L1 with lockedMm := lk0 - fee }
    ∃ sF1 sF2 sF3 sF4 sFee,
      Leg.set_lockedMm (legPtrAt fData 0) (lk0 - fee) sFc = .ok () sF1 ∧
      (PortfolioHeader.sub_totalLockedMm fData fee) sF1 = .ok (totLk0 - fee) sF2 ∧
      (Dex.sub_totalCapital dData fee) sF2 = .ok (5_900_000 - fee) sF3 ∧
      (Dex.sub_vaultBalance dData fee) sF3 = .ok (5_900_000 - fee) sF4 ∧
      Dex.get_decimals dData sF4 = .ok 6 sF4 ∧
      Dex.get_vaultBump dData sF4 = .ok 255 sF4 ∧
      runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        6 255 fee sF4 = .ok () sFee ∧
      Dex.read sFee dData = D' ∧
      Market.read sFee mData = liq1M0 ∧
      PortfolioHeader.read sFee fData = H' ∧
      Leg.read sFee (legPtrAt fData 0) = L' ∧
      PortfolioHeader.read sFee lData = PortfolioHeader.readBytes (b.acct ⟨7, by omega⟩).data ∧
      Leg.read sFee (legPtrAt lData 0) = legAt (b.acct ⟨7, by omega⟩).data 0 ∧
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read sFee (legPtrAt lData j) = legAt (b.acct ⟨7, by omega⟩).data j.toNat) ∧
      sFee.stackSp = fc - 448 ∧
      sFee.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr ∧
      sFee.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFee.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFee.readU64 (fc + FreshCtx.trailStartOff) = trailStart ∧
      sFee.readU64 (fc + FreshCtx.trailCntOff) = trailCnt ∧
      sFee.readU64 (fc + 40) = b.slotPtr 1 ∧
      MemStackOr b.sPre sFee (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  let fc := (sSet.stackSp - 8) - 40
  obtain ⟨hSzD, hSzM, _⟩ := liq1_data_props
  obtain ⟨hDCap, hDVb, hDDec, hDBump⟩ := liq1_dex_fee_props
  have hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hSzD
  have hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat := hA1 ▸ hSzM
  have hS2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := hSz2
  have hS7 : (b.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat := hSz7
  have hNd' : ∀ (k : Nat) (hk : k < 8), b.nonDup ⟨k, by omega⟩ = true :=
    fun k hk => hNd ⟨k, by omega⟩ hk
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
      (hNd' 2 (by decide)) hSz0 hSz1 hSz2
  have hF0L := hPf.leg (i := 0) (by decide)
  have hVl : SpanValid lData PflOff.size :=
    (S.facts 7 (by omega)).spanValid (w := PflOff.size) (by omega)
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 0 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz0.symm) (Nat.le_of_eq hSz7.symm)
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 1 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz1.symm) (Nat.le_of_eq hSz7.symm)
  have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 2 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz2.symm) (Nat.le_of_eq hSz7.symm)
  -- Step 1..4 via Ctx: sFc -> sF1 -> sF2 -> sF3 -> sF4
  let sF1 := sFc.writeU64 (legPtrAt fData 0 + Leg.lockedMmOff) (lk0 - fee)
  have hF1 : Leg.set_lockedMm (legPtrAt fData 0) (lk0 - fee) sFc = .ok () sF1 := rfl
  have hRd1 := Leg.read_after_set_lockedMm (legPtrAt fData 0) (lk0 - fee) sFc sF1 hF0L.vl rfl
  have hCtx1 := hCtxFc.wL hF0L (by decide) (by decide) (by rw [hRd1.1, hCtxFc.rl]) hRd1.2
  have hTotLkF1 : sF1.readU64 (fData + PortfolioHeader.totalLockedMmOff) = totLk0 := by
    change (PortfolioHeader.read sF1 fData).totalLockedMm = totLk0
    rw [hCtx1.rh, hTotLk0]
  let sF2 := sF1.writeU64 (fData + PortfolioHeader.totalLockedMmOff) (totLk0 - fee)
  have hF2 : (PortfolioHeader.sub_totalLockedMm fData fee) sF1 = .ok (totLk0 - fee) sF2 :=
    subU64At_gen_fwd hTotLkF1 hFeeTot
  have hRd2 := PortfolioHeader.read_after_set_totalLockedMm fData (totLk0 - fee) sF1 sF2
    (legLayout.hdrSpan_valid hPf.vp) rfl
  have hCtx2 := hCtx1.wH hF0L (by decide) (by decide) (by rw [hRd2.1, hCtx1.rh]) hRd2.2
  have hCapF2 : sF2.readU64 (dData + Dex.totalCapitalOff) = 5_900_000 :=
    (congrArg Dex.totalCapital hCtx2.rd).trans hDCap
  let sF3 := sF2.writeU64 (dData + Dex.totalCapitalOff) (5_900_000 - fee)
  have hF3 : (Dex.sub_totalCapital dData fee) sF2 = .ok (5_900_000 - fee) sF3 :=
    subU64At_gen_fwd hCapF2 hFee5900
  have hRd3 := Dex.read_after_set_totalCapital dData (5_900_000 - fee) sF2 sF3 hF0L.vd rfl
  have hCtx3 := hCtx2.wD hF0L (by decide) (by decide) (by rw [hRd3.1, hCtx2.rd]) hRd3.2
  have hVbF3 : sF3.readU64 (dData + Dex.vaultBalanceOff) = 5_900_000 :=
    (congrArg Dex.vaultBalance hCtx3.rd).trans hDVb
  let sF4 := sF3.writeU64 (dData + Dex.vaultBalanceOff) (5_900_000 - fee)
  have hF4 : (Dex.sub_vaultBalance dData fee) sF3 = .ok (5_900_000 - fee) sF4 :=
    subU64At_gen_fwd hVbF3 hFee5900
  have hRd4 := Dex.read_after_set_vaultBalance dData (5_900_000 - fee) sF3 sF4 hF0L.vd rfl
  have hCtx4 := hCtx3.wD hF0L (by decide) (by decide) (by rw [hRd4.1, hCtx3.rd]) hRd4.2
  have hDecF4 : Dex.get_decimals dData sF4 = .ok 6 sF4 :=
    dex_get_decimals_gen hCtx4.rd (dex_upd2_dec (D0 := liq1D0) hDDec)
  have hBumpF4 : Dex.get_vaultBump dData sF4 = .ok 255 sF4 :=
    dex_get_vaultBump_gen hCtx4.rd (dex_upd2_bump (D0 := liq1D0) hDBump)
  -- MemStackOr and PlainEq at sF4
  have hPlainF4 : PlainEq b.sPre sF4 :=
    (((hPlainFc.writeU64 _ _).writeU64 _ _).writeU64 _ _).writeU64 _ _
  have hSpF4 : sF4.stackSp = fc := hSpFc
  have hWall0127 : ∀ x, Wall dData mData fData (legPtrAt fData 0) x →
      b.inDirtyDataSlots [0, 1, 2, 7] x := fun x hx => by
    rcases wall_sub hPf (i := 0) (by decide) hx with hD | hM | hP
    · refine ⟨⟨0, by omega⟩, by simp, hNd' 0 (by decide), ?_⟩
      unfold inSpan at hD
      unfold inSpanNat
      change dData.toNat ≤ x.toNat ∧
        x.toNat < dData.toNat + ((b.acct ⟨0, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨⟨1, by omega⟩, by simp, hNd' 1 (by decide), ?_⟩
      unfold inSpan at hM
      unfold inSpanNat
      change mData.toNat ≤ x.toNat ∧
        x.toNat < mData.toNat + ((b.acct ⟨1, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨⟨2, by omega⟩, by simp, hNd' 2 (by decide), ?_⟩
      unfold inSpan at hP
      unfold inSpanNat
      change fData.toNat ≤ x.toNat ∧
        x.toNat < fData.toNat + ((b.acct ⟨2, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
  have hF4Mso0127 : MemStackOr b.sPre sF4 (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    hCtx4.w.weaken hWall0127
  have hF4DirtyData : MemStackOr b.sPre sF4
      (dirtyData b [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩]) := by
    refine hF4Mso0127.weaken fun x ⟨j, hj, hNdJ, hInJ⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h0 | h1 | h2 | h7
    · exact ⟨⟨0, by omega⟩, by simp, hNd' 0 (by decide), by
        have hEq : j = ⟨0, by omega⟩ := Fin.ext h0
        simpa [hEq] using hInJ⟩
    · exact ⟨⟨1, by omega⟩, by simp, hNd' 1 (by decide), by
        have hEq : j = ⟨1, by omega⟩ := Fin.ext h1
        simpa [hEq] using hInJ⟩
    · exact ⟨⟨2, by omega⟩, by simp, hNd' 2 (by decide), by
        have hEq : j = ⟨2, by omega⟩ := Fin.ext h2
        simpa [hEq] using hInJ⟩
    · exact ⟨⟨7, by omega⟩, by simp, hNd' 7 (by decide), by
        have hEq : j = ⟨7, by omega⟩ := Fin.ext h7
        simpa [hEq] using hInJ⟩
  -- Step 5: SPL Fee CPI via tokenTransferCheckedSigned_succeeds_general
  have hSpl' : SplTransferFacts (S.slots.acct ⟨5, by omega⟩) (S.slots.acct ⟨4, by omega⟩)
      (S.slots.acct ⟨3, by omega⟩) (ms[4]'(by omega)).key (ms[5]'(by omega)).key fee 6 := by
    rw [hA5, hA4, hA3, hK4, hK5]
    exact hSpl
  have hI := pdaTransferInputs S (tok := ⟨6, by omega⟩) (src := ⟨5, by omega⟩)
    (mint := ⟨4, by omega⟩) (dst := ⟨3, by omega⟩) (auth := ⟨5, by omega⟩)
    (tokenId := hK6) (by simp [Fin.ext_iff])
    (S.metaWritable ⟨5, by omega⟩ hW5) (S.metaWritable ⟨3, by omega⟩ hW3) hSpl'
  have hJ := transferInputs_after S hI (by rw [hA5]
                                           rfl) (by rw [hA3]
                                                    rfl) hPlainF4
    hF4DirtyData (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega)
  have hF0 := S.facts 0 (by omega)
  have hSeed : readPubkey sF4 (AccountView.keyPtr (b.slotPtr 0)) = liqDexK :=
    (((b.hdr_unchanged_of_inDirtyDataSlots hF4DirtyData (hNd' 0 (by decide))).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid b (hNd' 0 (by decide)))
      (off := ABI.accKeyOffset) (by decide)).symm.trans hF0.key).trans hK0
  have hAuth : accKey sF4 (b.slotPtr 5) = liqVaultK :=
    (key_after S hF4DirtyData (i := ⟨5, by omega⟩) (by simp [Fin.ext_iff])).trans hK5
  have hCaller : sF4.callerProgramId = pubkeyToBytes liqPid :=
    congrArg SvmState.callerProgramId hPlainF4
  have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h1 : (sSet.stackSp - 8).toNat = sSet.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, h40]
    omega
  have hFcSpLeHi : fc.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hRoomF4 : StackRoom sF4 449 := ⟨by rw [hSpF4, hFcNat]
                                          omega, hSpF4 ▸ hFcSpLeHi⟩
  obtain ⟨⟨⟩, sFee, hCpiExec, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ hRoomF4 (inAccMem_iff_spanValid.mpr hF0.keySpan)
    (hCaller ▸ (rfl : (pubkeyToBytes liqPid).length = 32))
    (by rw [hSeed, hCaller, hAuth]
        exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hCpiRun : runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      6 255 fee sF4 = .ok () sFee := hCpiExec.run
  have hInfo6 := b.slot_info (i := ⟨6, by omega⟩) (hNd' 6 (by decide))
  have hInfo5 := b.slot_info (i := ⟨5, by omega⟩) (hNd' 5 (by decide))
  have hInfo3 := b.slot_info (i := ⟨3, by omega⟩) (hNd' 3 (by decide))
  have hSz5 : (b.acct ⟨5, by omega⟩).data.size = 165 := by
    rw [hA5]
    decide +kernel
  have hSz3 : (b.acct ⟨3, by omega⟩).data.size = 165 := by
    rw [hA3]
    decide +kernel
  have ⟨hFeeSpRaw, hFeeStackAbove⟩ := tokenTransferCheckedSigned_stackAbove_and_sp
    (defaultCpiHandler_satisfies_cpiPolicyAgave liqPid) hJ.handler
    (by rw [hSpF4, hFcNat]
        omega) (hSpF4 ▸ hFcSpLeHi) hInfo6.1 (by have := hInfo6.2.1
                                                omega) hJ.tokenKey
    ⟨hInfo5.1, by rw [hJ.sourceSize]
                  have : (165 : UInt64).toNat = 165 := rfl
                  have := hInfo5.2.1
                  omega⟩
    ⟨hInfo3.1, by rw [hJ.destSize]
                  have : (165 : UInt64).toNat = 165 := rfl
                  have := hInfo3.2.1
                  omega⟩ hCpiRun
  have hFeeSp : sFee.stackSp = fc - 448 := hFeeSpRaw.trans (by rw [hSpF4])
  have hTbwSub53 : ∀ x, ConstructiveAuto.transferBalanceWrites (b.slotPtr 5) (b.slotPtr 3) x →
      b.inDirtySlots [5, 3] x := fun x hx => by
    rcases hx with h5 | h3
    · exact ⟨⟨5, by omega⟩, by simp, hNd' 5 (by decide), tbw_in_slot_gen hInfo5.2.1 hSz5 h5⟩
    · exact ⟨⟨3, by omega⟩, by simp, hNd' 3 (by decide), tbw_in_slot_gen hInfo3.2.1 hSz3 h3⟩
  have hSlotDataAgree (i : Fin ms.length) (hNdI : b.nonDup i = true) (hNe5 : i.val ≠ 5)
      (hNe3 : i.val ≠ 3) (w : UInt64) (hW : w.toNat ≤ (b.acct i).data.size) :
      ∀ x, inSpan (b.dataPtr i.val) w x → sFee.mem x = sF4.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) hNdI
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      change (b.slotPtr i.val + ABI.accDataOffset).toNat = _
      rw [u64_add_toNat_noWrap (by have := hInfoI.2.1
                                   omega), h88]
    have hFullI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      omega
    refine hCpiExec.mem x fun hW' => hW'.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSlotFull inSpanNat at hFullI
        omega)
      (fun hTw => by
        obtain ⟨j, hj, hNdJ, hInJ⟩ := hTbwSub53 x hTw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        have hNeIJ : j.val ≠ i.val := by omega
        exact inSlotFull_disjoint_of_ne c ms [liqTakOwnK] (liquidateIx 1 0) liqPid b.hB
          j.isLt i.isLt hNeIJ (b.hNonDup j hNdJ) (b.hNonDup i hNdI) hFullI hInJ)
  have hDexFee : Dex.read sFee dData =
      { liq1D0 with totalCapital := 5_900_000 - fee, vaultBalance := 5_900_000 - fee } := by
    rw [← hCtx4.rd]
    exact Dex.read_eq_of_mem_agree hPf.vd fun x hx =>
      (hSlotDataAgree ⟨0, by omega⟩ (hNd' 0 (by decide)) (by simp) (by simp)
        Dex.size (Nat.le_of_eq hSz0.symm) x hx).symm
  have hMktFee : Market.read sFee mData = liq1M0 := by
    rw [← hCtx4.rm]
    exact Market.read_eq_of_mem_agree hPf.vm fun x hx =>
      (hSlotDataAgree ⟨1, by omega⟩ (hNd' 1 (by decide)) (by simp) (by simp)
        Market.size (Nat.le_of_eq hSz1.symm) x hx).symm
  have hPflFee : PortfolioHeader.read sFee fData = { H1 with totalLockedMm := totLk0 - fee } := by
    rw [← hCtx4.rh]
    exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx =>
      (hSlotDataAgree ⟨2, by omega⟩ (hNd' 2 (by decide)) (by simp) (by simp)
        PortfolioHeader.size (by
          have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
          omega) x hx).symm
  have hLegFee : Leg.read sFee (legPtrAt fData 0) = { L1 with lockedMm := lk0 - fee } := by
    rw [← hCtx4.rl]
    exact Leg.read_eq_of_mem_agree hF0L.vl fun x hx =>
      (hSlotDataAgree ⟨2, by omega⟩ (hNd' 2 (by decide)) (by simp) (by simp)
        PflOff.size (Nat.le_of_eq hS2.symm) x (leg_in_pfl hPf (by decide : (0 : UInt64).toNat < 8) hx)).symm
  have hFeeMso : MemStackOr b.sPre sFee
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) :=
    (hF4Mso0127.weaken fun _ h => .inl h).trans_same
      (hCpiExec.mem.weaken fun _ h => .inr (hTbwSub53 _ h))
  -- Taker slot 7 unchanged from b.sPre to sFee
  have hSlot7FeePre : ∀ x, inSpan lData PflOff.size x → sFee.mem x = b.sPre.mem x := fun x hx => by
    have hF4Pre : sF4.mem x = b.sPre.mem x :=
      hCtx4.w x fun hW => hW.elim
        (fun hSt => by
          have := hVl.1
          unfold inSpan at hx
          omega)
        (fun hWall => by
          rcases wall_sub hPf (i := 0) (by decide) hWall with hD | hM | hP
          · exact not_inSpan_of_spansDisjoint hDisjDL hx hD
          · exact not_inSpan_of_spansDisjoint hDisjML hx hM
          · exact not_inSpan_of_spansDisjoint hDisjPL hx hP)
    exact (hSlotDataAgree ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp)
      PflOff.size (Nat.le_of_eq hS7.symm) x hx).trans hF4Pre
  have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
  have hHTFee : PortfolioHeader.read sFee lData =
      PortfolioHeader.readBytes (b.acct ⟨7, by omega⟩).data := by
    have hRd := (PortfolioHeader.readBytes_eq_read_pre b (hNd' 7 (by decide)) (by
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm
    rw [← hRd]
    exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVl) fun x hx =>
      (hSlot7FeePre x (by
        unfold inSpan at hx ⊢
        have : PortfolioHeader.size.toNat = 144 := by decide
        have : PflOff.size.toNat = 976 := by decide
        omega)).symm
  have hTakLegs : ∀ j : UInt64, j.toNat < 8 →
      Leg.read sFee (legPtrAt lData j) = legAt (b.acct ⟨7, by omega⟩).data j.toNat := by
    intro j hj
    have hRd := (legAt_eq_read_pre b (i := ⟨7, by omega⟩) (hNd' 7 (by decide))
      hVl hSz7 hj).symm
    have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [hJ] at hRd
    rw [← hRd]
    exact Leg.read_eq_of_mem_agree (legSpanValid hVl (UInt64.lt_iff_toNat_lt.mpr hj)) fun x hx =>
      (hSlot7FeePre x (leg_in_pfl hPfL hj hx)).symm
  have hLTFee : Leg.read sFee (legPtrAt lData 0) = legAt (b.acct ⟨7, by omega⟩).data 0 :=
    hTakLegs 0 (by decide)
  -- Stack cells fc + 0, 8, 16, 24, 32, 40 preserved across sFc -> sF4 -> sFee
  have hFcCellPres (off : UInt64) (hOff : off.toNat + 8 ≤ 48) :
      sFee.readU64 (fc + off) = sFc.readU64 (fc + off) := by
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega)
    refine readU64_eq_of_mem_agree (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega) fun x hx => ?_
    unfold inSpanNat at hx
    have hHiX : x.toNat < STACK_MEM_HI.toNat := by omega
    have hLoX : fc.toNat ≤ x.toNat := by omega
    have hF4Fc : sF4.mem x = sFc.mem x := by
      have hSpLk := sub_span_valid hF0L.vl (off := Leg.lockedMmOff) (len := 8) (by decide)
      have hSpTot := sub_span_valid hPf.vp (off := PortfolioHeader.totalLockedMmOff) (len := 8) (by decide)
      have hSpCap := sub_span_valid hPf.vd (off := Dex.totalCapitalOff) (len := 8) (by decide)
      have hSpVb := sub_span_valid hPf.vd (off := Dex.vaultBalanceOff) (len := 8) (by decide)
      change sF4.readU8 x = sFc.readU8 x
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpVb.2) (Or.inl (by have := hSpVb.1
                                                                          omega))]
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpCap.2) (Or.inl (by have := hSpCap.1
                                                                           omega))]
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpTot.2) (Or.inl (by have := hSpTot.1
                                                                           omega))]
      exact readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpLk.2) (Or.inl (by have := hSpLk.1
                                                                            omega))
    exact (hFeeStackAbove x (by rw [hSpF4]
                                exact hLoX) hHiX).trans hF4Fc
  exact ⟨sF1, sF2, sF3, sF4, sFee, hF1, hF2, hF3, hF4, hDecF4, hBumpF4, hCpiRun,
    hDexFee, hMktFee, hPflFee, hLegFee, hHTFee, hLTFee, hTakLegs, hFeeSp,
    (hFcCellPres FreshCtx.progIdOff (by decide)).trans hFc0,
    (hFcCellPres FreshCtx.mktArrOff (by decide)).trans hFc1,
    (hFcCellPres FreshCtx.nArrOff (by decide)).trans hFc2,
    (hFcCellPres FreshCtx.trailStartOff (by decide)).trans hFc3,
    (hFcCellPres FreshCtx.trailCntOff (by decide)).trans hFc4,
    (hFcCellPres 40 (by decide)).trans hArr0, hFeeMso⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
