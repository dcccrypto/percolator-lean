import Percolator.Core.Proofs.LiquidateDslNVMode1FeeGen
import Percolator.Core.Proofs.LiquidateDslNVMode1Pre

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFootprints (Rec findOrAllocLegSlot_foot wspan_off)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Generic Mode 1 Taker Takeover (`cF`, `cCap`, `cEq`) -/

private theorem readDataU32_0_gen (acc : Ptr) (s : SvmState) (v : UInt32)
    (h : (PortfolioHeader.read s (AccountView.dataPtr acc)).magic = v) :
    AccountView.readDataU32 acc 0 s = .ok v s := by
  unfold AccountView.readDataU32 rawLoadU32
  have h1 : ABI.accDataOffset + (0 : UInt64) = ABI.accDataOffset := rfl
  rw [h1]
  change SvmStep.ok (s.readU32 (AccountView.dataPtr acc)) s = SvmStep.ok v s
  rw [← h]
  unfold PortfolioHeader.read
  simp only [UInt64.add_zero]

theorem liq1_stage2b_taker_gen {c : Chain} {ms : List TxAccMeta}
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hNd : ∀ i : Fin ms.length, i.val < 9 → S.slots.nonDup i = true)
    (hA0 : S.slots.acct ⟨0, by omega⟩ = liq1DexAcct)
    (hA1 : S.slots.acct ⟨1, by omega⟩ = mkLiq1MktAcct)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hK2 : (ms[2]'(by omega)).key = liqPflK)
    (hK7 : (ms[7]'(by omega)).key = liqTakPflK)
    (hK8 : (ms[8]'(by omega)).key = liqTakOwnK)
    (hOwn1 : (S.slots.acct ⟨1, by omega⟩).owner = liqPid)
    (hOwn7 : (S.slots.acct ⟨7, by omega⟩).owner = liqPid)
    (hW7 : (ms[7]'(by omega)).isWritable = true)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hSz7 : (S.slots.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat)
    {DFee : Dex} {HFee : PortfolioHeader} {LFee : Leg}
    {HT0 : PortfolioHeader} {LT0 : Leg}
    (hLT0Eq : LT0 = liq1LT0)
    (hLT2Eq : refLeg HT0 liq1LT1 liq1M0 2 = liq1LT2)
    (hTMag : HT0.magic = MAGIC_PORTFOLIO)
    (hTDexP : HT0.dex = liqDexK) (hTOwnP : HT0.owner = liqTakOwnK)
    (hFit1 : SyncFits liq1LT1 liq1M0 HT0)
    (hFit2 : SyncFits (liq1LT3 2_000_000) liq1M1 (refHdr HT0 liq1LT1 liq1M0))
    (hLT4 :
      let HT1 := refHdr HT0 liq1LT1 liq1M0
      let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
      let LT4 := refLeg HT1 (liq1LT3 2_000_000) liq1M1 2
      LT4.side = SIDE_LONG ∧ LT4.rawBasis = 2_000_000 ∧ LT4.entryK = K_ZERO ∧
      LT4.bankruptMark = 0 ∧ LT4.lastRefreshSlot = 2 ∧ LT4.market = liqMktK ∧
      LT4.lockedMm = 1_000_000 ∧ LT4.cachedMm = 1_000_000 ∧ LT4.cachedIm = 2_000_000 ∧
      HT2.capital.toNat + HT2.totalLockedMm.toNat < 2 ^ 64 ∧
      HT2.totalIm.toNat ≤ HT2.capital.toNat + HT2.totalLockedMm.toNat)
    {sSet sFee : SvmState}
    (hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexFee : Dex.read sFee (S.slots.dataPtr 0) = DFee)
    (hMktFee : Market.read sFee (S.slots.dataPtr 1) = liq1M0)
    (hPflFee : PortfolioHeader.read sFee (S.slots.dataPtr 2) = HFee)
    (hLegFee : Leg.read sFee (legPtrAt (S.slots.dataPtr 2) 0) = LFee)
    (hHTFee : PortfolioHeader.read sFee (S.slots.dataPtr 7) = HT0)
    (hLTFee : Leg.read sFee (legPtrAt (S.slots.dataPtr 7) 0) = LT0)
    (hTakAllZero : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read sFee (legPtrAt (S.slots.dataPtr 7) j)).active = 0)
    (hSpFee : sFee.stackSp = ((sSet.stackSp - 8) - 40) - 448)
    (hFcNe : (sSet.stackSp - 8) - 40 ≠ 0)
    (hFc0 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hFc1 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.mktArrOff) =
      (sSet.stackSp - 8) - 40 + 40)
    (hFc2 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.nArrOff) = 1)
    (hArr0 : sFee.readU64 ((sSet.stackSp - 8) - 40 + 40) = S.slots.slotPtr 1)
    (hFeeMso : MemStackOr S.slots.sPre sFee
      (fun x => S.slots.inDirtyDataSlots [0, 1, 2, 7] x ∨ S.slots.inDirtySlots [5, 3] x)) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let lData := b.dataPtr 7
    let fc := (sSet.stackSp - 8) - 40
    let HT1 := refHdr HT0 liq1LT1 liq1M0
    let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
    ∃ sAlloc sTSet sCr,
      AccountView.nextCursor (b.slotPtr 6) sFee = .ok (b.slotPtr 7) sFee ∧
      AccountView.nextCursor (b.slotPtr 7) sFee = .ok (b.slotPtr 8) sFee ∧
      AccountView.requireNonDup (b.slotPtr 7) PErr.aliasedAccounts sFee = .ok () sFee ∧
      AccountView.requireNonDup (b.slotPtr 8) PErr.aliasedAccounts sFee = .ok () sFee ∧
      (AccountView.requireSigner (b.slotPtr 8)) sFee = .ok () sFee ∧
      (AccountView.requireWritable (b.slotPtr 7)) sFee = .ok () sFee ∧
      requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr (b.slotPtr 7))
        PErr.aliasedAccounts sFee = .ok () sFee ∧
      checkOwnedMagic (b.slotPtr 7) b.progIdPtr PflOff.size MAGIC_PORTFOLIO
        PErr.invalidMagic sFee = .ok () sFee ∧
      PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch sFee =
        .ok () sFee ∧
      PortfolioHeader.require_owner lData (AccountView.keyPtr (b.slotPtr 8)) PErr.ownerMismatch sFee =
        .ok () sFee ∧
      findOrAllocLegSlot lData (AccountView.keyPtr (b.slotPtr 1)) 0 sFee = .ok 0 sAlloc ∧
      Leg.get_side (legPtrAt lData 0) sAlloc = .ok SIDE_FLAT sAlloc ∧
      settleAndRefreshLeg dData mData lData 0 2 false sAlloc = .ok 0 sTSet ∧
      creditLegRaw mData lData 0 SIDE_LONG 2_000_000 2 sTSet = .ok () sCr ∧
      requirePortfolioIm lData fc 2 sCr = .ok () sCr ∧
      Ctx sCr sCr dData mData fData (legPtrAt fData 0) DFee liq1M1 HFee LFee ∧
      StackRoom sCr 350 ∧
      MemStackOr b.sPre sCr (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      PortfolioHeader.read sCr lData = HT2 ∧
      (Leg.read sCr (legPtrAt lData 0)).rawBasis = 2_000_000 := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨hSzM, hMMag, _, _, _, hMark, hMLast, _, hImB, hMmB, _,
    hOiL, hRawL, hKL, hActL, hMinMm⟩ := liq1_mkt_props
  obtain ⟨hSzD, _⟩ := liq1_data_props
  have hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hSzD
  have hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat := hA1 ▸ hSzM
  have hS2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := hSz2
  have hS7 : (b.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat := hSz7
  have hNd' : ∀ (k : Nat) (hk : k < 9), b.nonDup ⟨k, by omega⟩ = true :=
    fun k hk => hNd ⟨k, by omega⟩ hk
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
      (hNd' 2 (by decide)) hSz0 hSz1 hS2
  have hVl : SpanValid lData PflOff.size :=
    (S.facts 7 (by omega)).spanValid (w := PflOff.size) (Nat.le_of_eq hS7.symm)
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 0 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz0.symm) (Nat.le_of_eq hS7.symm)
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 1 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz1.symm) (Nat.le_of_eq hS7.symm)
  have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 2 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hS2.symm) (Nat.le_of_eq hS7.symm)
  have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
  have hF0 := S.facts 0 (by omega)
  have hF1 := S.facts 1 (by omega)
  have hF2 := S.facts 2 (by omega)
  have hF7 := S.facts 7 (by omega)
  have hF8 := S.facts 8 (by omega)
  have fk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = liqDexK := hF0.key.trans hK0
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := hF1.key.trans hK1
  have fk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = liqPflK := hF2.key.trans hK2
  have fk7 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 7)) = liqTakPflK := hF7.key.trans hK7
  have fk8 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 8)) = liqTakOwnK := hF8.key.trans hK8
  have hHdrAgree (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin ms.length) (hNdI : b.nonDup i = true) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      ∀ x, inSpanNat (b.slotPtr i.val) 88 x → u.mem x = b.sPre.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) hNdI
    refine hU x fun hW => hW.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSpanNat at hx
        omega)
      (fun hDir => by
        have hInFullI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpanNat at hx
          omega
        rcases hDir with ⟨j, _, hNdJ, hInJ⟩ | ⟨j, hj, hNdJ, hInJ⟩
        · have hP88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 := by
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have := (b.slot_info (i := j) hNdJ).2.1
            exact u64_add_toNat_noWrap (by omega)
          by_cases hEq : j = i
          · subst hEq
            unfold inSpanNat at hx hInJ
            change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧ _ at hInJ
            omega
          · have hInFullJ : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
              have hD : b.dataPtr j.val = b.slotPtr j.val + 88 := rfl
              unfold inSlotFull inSpanNat
              unfold inSpanNat at hInJ
              rw [hD, hP88] at hInJ
              omega
            exact inSlotFull_disjoint_of_ne c ms [liqTakOwnK] (liquidateIx 1 0) liqPid b.hB
              j.isLt i.isLt (fun e => hEq (Fin.ext e)) (b.hNonDup j hNdJ) (b.hNonDup i hNdI)
              hInFullI hInFullJ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          have hNeJI : j.val ≠ i.val := by omega
          exact inSlotFull_disjoint_of_ne c ms [liqTakOwnK] (liquidateIx 1 0) liqPid b.hB
            j.isLt i.isLt hNeJI (b.hNonDup j hNdJ) (b.hNonDup i hNdI) hInFullI hInJ)
  have hPidAgree (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x)) :
      readPubkey u b.progIdPtr = readPubkey b.sPre b.progIdPtr := by
    have hInfoP := b.disj_progId (i := ⟨0, by omega⟩) (hNd' 0 (by decide))
    dsimp only at hInfoP
    refine readPubkey_eq_of_mem_agree (Nat.le_of_lt hInfoP.2) fun x hx =>
      hU x fun hW => hW.elim
        (fun hSt => by
          have hSep : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat :=
            Nat.le_of_lt (b.disj_stack (i := ⟨0, by omega⟩) (hNd' 0 (by decide))).1
          unfold inSpanNat at hx
          omega)
        (fun hDir => by
          rcases hDir with ⟨j, _, hNdJ, hInJ⟩ | ⟨j, _, hNdJ, hInJ⟩
          · have hDj := b.disj_progId hNdJ
            have hInfoJ := b.slot_info hNdJ
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hA88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hInJ hx
            change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
              x.toNat < (b.slotPtr j.val + 88).toNat +
                ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) at hInJ
            omega
          · have hDj := b.disj_progId hNdJ
            unfold inSlotFull inSpanNat at hInJ
            unfold inSpanNat at hx
            omega)
  have hSlotKeyEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin ms.length) (hNdI : b.nonDup i = true) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      readPubkey u (AccountView.keyPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) hNdI
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accKeyOffset).toNat = (b.slotPtr i.val).toNat + 8 :=
      u64_add_toNat_noWrap (by have := hInfoI.2.1
                               omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
      have := hInfoI.2.1
      omega) fun x hx => hHdrAgree u hU i hNdI hNe5 hNe3 x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accKeyOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 at hx
        omega)
  have hSlotOwnEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin ms.length) (hNdI : b.nonDup i = true) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      readPubkey u (AccountView.ownerPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) hNdI
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accOwnerOffset).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by have := hInfoI.2.1
                               omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64
      have := hInfoI.2.1
      omega) fun x hx => hHdrAgree u hU i hNdI hNe5 hNe3 x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accOwnerOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 at hx
        omega)
  have hSlotLenEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin ms.length) (hNdI : b.nonDup i = true) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
    have hInfoI := b.slot_info (i := i) hNdI
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfoI.2.1
                               omega)
    exact readU64_eq_of_mem_agree (by have := hInfoI.2.1
                                      omega) fun x hx => hHdrAgree u hU i hNdI hNe5 hNe3 x (by
      unfold inSpanNat at hx ⊢
      omega)
  have hNextSlot (k : Fin ms.length) (hNdK : b.nonDup k = true) (hkLt : k.val < 8)
      (hNe5 : k.val ≠ 5) (hNe3 : k.val ≠ 3) :
      AccountView.nextCursor (b.slotPtr k.val) sFee = .ok (b.slotPtr (k.val + 1)) sFee := by
    have hInfoK := b.slot_info (i := k) hNdK
    have hPre := b.validInput.nextCursor_at (k := k.val) (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      omega)
    have hA8 : sFee.readU8 (b.slotPtr k.val) = b.sPre.readU8 (b.slotPtr k.val) :=
      hHdrAgree sFee hFeeMso k hNdK hNe5 hNe3 (b.slotPtr k.val) (by
        unfold inSpanNat
        omega)
    have hA64 := hSlotLenEq sFee hFeeMso k hNdK hNe5 hNe3
    have h1 := (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) b.sPre b.sPre).mp hPre
    refine (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) sFee sFee).mpr ⟨rfl, ?_⟩
    rw [hA8, hA64]
    exact h1.2
  have hNext6Fee := hNextSlot ⟨6, by omega⟩ (hNd' 6 (by decide)) (by simp) (by simp) (by simp)
  have hNext7Fee := hNextSlot ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp) (by simp)
  have hNd7 : AccountView.requireNonDup (b.slotPtr 7) PErr.aliasedAccounts sFee = .ok () sFee := by
    unfold AccountView.requireNonDup
    have hA : sFee.readU8 (b.slotPtr 7) = b.sPre.readU8 (b.slotPtr 7) :=
      hHdrAgree sFee hFeeMso ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp) (b.slotPtr 7) (by
        unfold inSpanNat
        dsimp only
        omega)
    have hPre : b.sPre.readU8 (b.slotPtr 7) = ABI.nonDupMarker :=
      (b.slot_info (i := ⟨7, by omega⟩) (hNd' 7 (by decide))).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 7) sFee = .ok (sFee.readU8 (b.slotPtr 7)) sFee), hA, hPre]
    exact require_succeeds _ _ sFee (by decide)
  have hNd8 : AccountView.requireNonDup (b.slotPtr 8) PErr.aliasedAccounts sFee = .ok () sFee := by
    unfold AccountView.requireNonDup
    have hA : sFee.readU8 (b.slotPtr 8) = b.sPre.readU8 (b.slotPtr 8) :=
      hHdrAgree sFee hFeeMso ⟨8, by omega⟩ (hNd' 8 (by decide)) (by simp) (by simp) (b.slotPtr 8) (by
        unfold inSpanNat
        dsimp only
        omega)
    have hPre : b.sPre.readU8 (b.slotPtr 8) = ABI.nonDupMarker :=
      (b.slot_info (i := ⟨8, by omega⟩) (hNd' 8 (by decide))).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 8) sFee = .ok (sFee.readU8 (b.slotPtr 8)) sFee), hA, hPre]
    exact require_succeeds _ _ sFee (by decide)
  have hSig8 : (AccountView.requireSigner (b.slotPtr 8)) sFee = .ok () sFee := by
    unfold AccountView.requireSigner
    have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hInfo8 := b.slot_info (i := ⟨8, by omega⟩) (hNd' 8 (by decide))
    dsimp only at hInfo8
    have hAdd : (b.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b.slotPtr 8).toNat + 1 :=
      u64_add_toNat_noWrap (by have := hInfo8.2.1
                               omega)
    have hA : sFee.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) =
        b.sPre.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) :=
      hHdrAgree sFee hFeeMso ⟨8, by omega⟩ (hNd' 8 (by decide)) (by simp) (by simp)
        (b.slotPtr 8 + ABI.accIsSignerOffset) (by unfold inSpanNat
                                                  dsimp only
                                                  omega)
    have hS : (b.sPre.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) != 0) = true :=
      bne_iff_ne.mpr (hF8.signer_ne (by change (ms[8]'(by omega)).key ∈ [liqTakOwnK]
                                        rw [hK8]
                                        exact List.mem_singleton_self _))
    have hIs : AccountView.isSigner (b.slotPtr 8) sFee = .ok true sFee := by
      unfold AccountView.isSigner
      rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 8 + ABI.accIsSignerOffset) sFee =
        .ok (sFee.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset)) sFee), hA]
      exact congrArg (SvmStep.ok · sFee) hS
    rw [bind_ok hIs]
    exact require_succeeds _ _ sFee rfl
  have hWr7 : (AccountView.requireWritable (b.slotPtr 7)) sFee = .ok () sFee := by
    unfold AccountView.requireWritable
    have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hInfo7 := b.slot_info (i := ⟨7, by omega⟩) (hNd' 7 (by decide))
    dsimp only at hInfo7
    have hAdd : (b.slotPtr 7 + ABI.accIsWritableOffset).toNat = (b.slotPtr 7).toNat + 2 :=
      u64_add_toNat_noWrap (by have := hInfo7.2.1
                               omega)
    have hA : sFee.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) =
        b.sPre.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) :=
      hHdrAgree sFee hFeeMso ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp)
        (b.slotPtr 7 + ABI.accIsWritableOffset) (by unfold inSpanNat
                                                    dsimp only
                                                    omega)
    have hW : (b.sPre.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) != 0) = true :=
      bne_iff_ne.mpr (hF7.writable_ne (S.metaWritable ⟨7, by omega⟩ hW7))
    have hIs : AccountView.isWritable (b.slotPtr 7) sFee = .ok true sFee := by
      unfold AccountView.isWritable
      rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 7 + ABI.accIsWritableOffset) sFee =
        .ok (sFee.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset)) sFee), hA]
      exact congrArg (SvmStep.ok · sFee) hW
    rw [bind_ok hIs]
    exact require_succeeds _ _ sFee rfl
  have hNe27 : requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr (b.slotPtr 7))
      PErr.aliasedAccounts sFee = .ok () sFee :=
    (requireKeyNe_ok_iff ..).mpr ⟨by
      rw [hSlotKeyEq sFee hFeeMso ⟨2, by omega⟩ (hNd' 2 (by decide)) (by simp) (by simp),
        hSlotKeyEq sFee hFeeMso ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp), fk2, fk7]
      decide, rfl⟩
  have hOwnMag7 : checkOwnedMagic (b.slotPtr 7) b.progIdPtr PflOff.size MAGIC_PORTFOLIO
      PErr.invalidMagic sFee = .ok () sFee := by
    unfold checkOwnedMagic checkOwned checkMagic
    have hO : requireKeyEq (AccountView.ownerPtr (b.slotPtr 7)) b.progIdPtr Err.illegalOwner sFee =
        .ok () sFee :=
      (requireKeyEq_ok_iff ..).mpr ⟨by
        rw [hSlotOwnEq sFee hFeeMso ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp),
          hPidAgree sFee hFeeMso]
        exact hF7.owned hOwn7, rfl⟩
    have hL : AccountView.dataLen (b.slotPtr 7) sFee = .ok PflOff.size sFee := by
      change SvmStep.ok (sFee.readU64 (b.slotPtr 7 + ABI.accDataLenOffset)) sFee = _
      rw [hSlotLenEq sFee hFeeMso ⟨7, by omega⟩ (hNd' 7 (by decide)) (by simp) (by simp),
        hF7.dataLen, hS7]
      rfl
    have hM : AccountView.readDataU32 (b.slotPtr 7) 0 sFee = .ok MAGIC_PORTFOLIO sFee :=
      readDataU32_0_gen (b.slotPtr 7) sFee MAGIC_PORTFOLIO (by
        change (PortfolioHeader.read sFee lData).magic = MAGIC_PORTFOLIO
        rw [hHTFee]
        exact hTMag)
    have hCO : (do
        requireKeyEq (AccountView.ownerPtr (b.slotPtr 7)) b.progIdPtr Err.illegalOwner
        let dlen ← AccountView.dataLen (b.slotPtr 7)
        SolanaM.require (dlen == PflOff.size) Err.invalidAccountData) sFee = .ok () sFee := by
      rw [bind_ok hO, bind_ok hL]
      exact require_succeeds _ _ sFee (by decide)
    rw [bind_ok hCO, bind_ok hM]
    exact require_succeeds _ _ sFee (by decide)
  have hTDex : PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch sFee = .ok () sFee :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sFee lData).dex = readPubkey sFee (AccountView.keyPtr (b.slotPtr 0))
      rw [hHTFee, hSlotKeyEq sFee hFeeMso ⟨0, by omega⟩ (hNd' 0 (by decide)) (by simp) (by simp), fk0]
      exact hTDexP, rfl⟩
  have hTOwn : PortfolioHeader.require_owner lData (AccountView.keyPtr (b.slotPtr 8))
      PErr.ownerMismatch sFee = .ok () sFee :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sFee lData).owner = readPubkey sFee (AccountView.keyPtr (b.slotPtr 8))
      rw [hHTFee, hSlotKeyEq sFee hFeeMso ⟨8, by omega⟩ (hNd' 8 (by decide)) (by simp) (by simp), fk8]
      exact hTOwnP, rfl⟩
  have hCtxTakFee : Ctx sFee sFee dData mData lData (legPtrAt lData 0) DFee liq1M0 HT0 liq1LT0 :=
    ⟨hDexFee, hMktFee, hHTFee, hLT0Eq ▸ hLTFee, MemStackOr.refl _ _⟩
  have hMktKeySpan : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hInfo1 := b.slot_info (i := ⟨1, by omega⟩) (hNd' 1 (by decide))
    dsimp only at hInfo1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hAdd : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by have := hInfo1.2.1
                               omega)
    change STACK_MEM_HI.toNat ≤ (b.slotPtr 1 + ABI.accKeyOffset).toNat ∧
      (b.slotPtr 1 + ABI.accKeyOffset).toNat + (32 : UInt64).toNat < 2 ^ 64
    have : (32 : UInt64).toNat = 32 := rfl
    have := hInfo1.1
    have := hInfo1.2.1
    omega
  have hDisjLegMktKey : spansDisjoint (legPtrAt lData 0) Leg.size (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    unfold spansDisjoint
    refine Classical.byContradiction fun hNot => ?_
    have hLeg : Leg.size.toNat = 104 := by decide
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hV0 := legSpanValid hVl (by decide : (0 : UInt64) < MAX_LEGS)
    let xN := max (legPtrAt lData 0).toNat (AccountView.keyPtr (b.slotPtr 1)).toNat
    have hxLt : xN < 2 ^ 64 := by
      have := hV0.2
      have := hMktKeySpan.2
      omega
    let x := UInt64.ofNat xN
    have hxEq : x.toNat = xN := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hxLt]
    have hInL : inSpan (legPtrAt lData 0) Leg.size x := by
      unfold inSpan
      omega
    have hInK : inSpan (AccountView.keyPtr (b.slotPtr 1)) 32 x := by
      unfold inSpan
      omega
    have hInP := leg_in_pfl hPfL (by decide) hInL
    have hInfo1 := b.slot_info (i := ⟨1, by omega⟩) (hNd' 1 (by decide))
    have hInfo7 := b.slot_info (i := ⟨7, by omega⟩) (hNd' 7 (by decide))
    dsimp only at hInfo1 hInfo7
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hA1' : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by have := hInfo1.2.1
                               omega)
    have hA7' : (b.slotPtr 7 + 88).toNat = (b.slotPtr 7).toNat + 88 :=
      u64_add_toNat_noWrap (by have := hInfo7.2.1
                               omega)
    have hFull1 : inSlotFull (b.slotPtr 1) (b.acct ⟨1, by omega⟩).data.size x := by
      unfold inSlotFull inSpanNat
      unfold inSpan at hInK
      change (b.slotPtr 1 + ABI.accKeyOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 at hInK
      omega
    have hFull7 : inSlotFull (b.slotPtr 7) (b.acct ⟨7, by omega⟩).data.size x := by
      unfold inSlotFull inSpanNat
      unfold inSpan at hInP
      change (b.slotPtr 7 + 88).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 7 + 88).toNat + PflOff.size.toNat at hInP
      omega
    exact inSlotFull_disjoint_of_ne c ms [liqTakOwnK] (liquidateIx 1 0) liqPid b.hB
      (by omega : 7 < ms.length) (by omega : 1 < ms.length) (by decide : (7 : Nat) ≠ 1)
      (b.hNonDup ⟨7, by omega⟩ (hNd' 7 (by decide)))
      (b.hNonDup ⟨1, by omega⟩ (hNd' 1 (by decide))) hFull1 hFull7
  have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hMA : mktArr.toNat = sSet.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMA, h40]
    omega
  have hFeeSpNat : sFee.stackSp.toNat = fc.toNat - 448 := by
    have h448 : (448 : UInt64).toNat = 448 := rfl
    rw [hSpFee]
    change (fc - 448).toNat = fc.toNat - 448
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h448]
  have hRoomFee : StackRoom sFee 500 := ⟨by omega, by omega⟩
  obtain ⟨sAlloc, hAlloc, hSpAlloc, _, hCtxAlloc⟩ := findOrAllocLegSlot_empty0_fwd hPfL hCtxTakFee
    hTakAllZero hMktKeySpan hDisjLegMktKey hRoomFee.2
    (by rw [hSlotKeyEq sFee hFeeMso ⟨1, by omega⟩ (hNd' 1 (by decide)) (by simp) (by simp), fk1])
  have hRoomAlloc : StackRoom sAlloc 450 := by
    unfold StackRoom
    rw [hSpAlloc]
    exact hRoomFee.mono (by decide)
  obtain ⟨sTSet, hTSet, hSyTSet⟩ := settleAndRefreshLeg_fwd hPfL (i := 0) (by decide) 2 false hCtxAlloc
    (hRoomAlloc.mono (by decide)) hFit1 (fun h => absurd rfl h) rfl
  have hCtxTSet := hSyTSet.ref.2
  have hRoomTSet : StackRoom sTSet 400 := ⟨by
    have := hSyTSet.ref.1.1
    have := hRoomAlloc.1
    omega, Nat.le_trans hSyTSet.ref.1.2 hRoomAlloc.2⟩
  have hCtxTSet' : Ctx sFee sTSet dData mData lData (legPtrAt lData 0)
      DFee liq1M0 (refHdr HT0 liq1LT1 liq1M0) liq1LT2 := hLT2Eq ▸ hCtxTSet
  have hLT2Side : liq1LT2.side = SIDE_FLAT := by decide +kernel
  have hLT2Raw : liq1LT2.rawBasis = 0 := by decide +kernel
  obtain ⟨sCr, hCr, hStepCr, hCtxCr⟩ := creditLegRaw_fromFlat_fwd hPfL hCtxTSet'
    (hRoomTSet.mono (by decide)) hLT2Side hLT2Raw
    (by have hActL' : liq1M0.activeLegs = 1 := hActL
        rw [hActL']
        decide)
    hFit2
  have hRoomCr : StackRoom sCr 350 := ⟨by
    have := hStepCr.1
    have := hRoomTSet.1
    omega, Nat.le_trans hStepCr.2 hRoomTSet.2⟩
  have hCrMso : MemStackOr b.sPre sCr
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
    have hW7 : ∀ x, Wall dData mData lData (legPtrAt lData 0) x →
        b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x := fun x hx => Or.inl (by
      rcases wall_sub hPfL (i := 0) (by decide) hx with hD | hM | hL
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
      · refine ⟨⟨7, by omega⟩, by simp, hNd' 7 (by decide), ?_⟩
        unfold inSpan at hL
        unfold inSpanNat
        change lData.toNat ≤ x.toNat ∧
          x.toNat < lData.toNat + ((b.acct ⟨7, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega)
    exact hFeeMso.trans_same (hCtxCr.w.weaken hW7)
  have hFcCellsPres : ∀ off : UInt64, off.toNat ≤ 40 →
      sCr.readU64 (fc + off) = sFee.readU64 (fc + off) := by
    intro off hoff
    have hF1 : SymFrame (Rec lData 976) sFee sAlloc := (findOrAllocLegSlot_foot hAlloc).2.1
    have hF2 : SymFrame (fun x => Rec dData 136 x ∨ NoOiM mData x ∨ NoLegSRP lData 0 x) sAlloc sTSet :=
      (settleAndRefreshLeg_noOiSR (by decide) (by have := hRoomAlloc.1
                                                  omega) hTSet).1
    have hF3 : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x)
        sTSet sCr :=
      (creditLegRaw_noOi (by decide) (by have := hRoomTSet.1
                                         omega) hCr).1
    have hAbove (u v : SvmState) (P : Ptr → Prop) (hF : SymFrame P u v)
        (hLe : u.stackSp.toNat ≤ fc.toNat)
        (hNoSt : ∀ x, P x → STACK_MEM_HI.toNat ≤ x.toNat) :
        ∀ x, fc.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → v.mem x = u.mem x :=
      fun x hxLo hxHi => hF.mem x fun hW => hW.elim (fun hLt => by omega) (fun hP => by
        have := hNoSt x hP
        omega)
    have hNoStL : ∀ x, Rec lData 976 x → STACK_MEM_HI.toNat ≤ x.toNat := fun x h => by
      have hIn := rec_inSpan hVl (by decide) h
      have := hVl.1
      unfold inSpan at hIn
      omega
    have hNoSt2 : ∀ x, (Rec dData 136 x ∨ NoOiM mData x ∨ NoLegSRP lData 0 x) →
        STACK_MEM_HI.toNat ≤ x.toNat := by
      intro x h
      rcases h with hD | hM | hL
      · have hIn := rec_inSpan hPf.vd (by decide) hD
        have := hPf.vd.1
        unfold inSpan at hIn
        omega
      · have h1 := hPf.vm.2
        have hMkt : Market.size.toNat = 464 := by decide
        simp only [NoOiM, Percolator.Verify.PromiseCoreKernelFootprints.BankruptW] at hM
        have hSub : (x - mData).toNat < 464 := hM.1.2.1
        have hxN := x.toNat_lt
        have hmN := mData.toNat_lt
        rw [UInt64.toNat_sub] at hSub
        have := hPf.vm.1
        omega
      · simp only [NoLegSRP] at hL
        exact hNoStL x hL.1
    have hNoSt3 : ∀ x, (WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x) →
        STACK_MEM_HI.toNat ≤ x.toNat := by
      intro x h
      rcases h with hA | hL
      · have hOff := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x)
          (by decide)).mp hA
        have h1 := hPf.vm.2
        have hFit : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
        have hxN := x.toNat_lt
        have hmN := mData.toNat_lt
        rw [UInt64.toNat_sub] at hOff
        have := hPf.vm.1
        omega
      · exact hNoStL x hL
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSpFeeLe : sFee.stackSp.toNat ≤ fc.toNat := by omega
    have hSpAl : sAlloc.stackSp.toNat ≤ fc.toNat := hSpAlloc ▸ hSpFeeLe
    have hSpTS : sTSet.stackSp.toNat ≤ fc.toNat := Nat.le_trans hSyTSet.ref.1.2 hSpAl
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    exact (hAbove sTSet sCr _ hF3 hSpTS hNoSt3 x (by omega) (by omega)).trans
      ((hAbove sAlloc sTSet _ hF2 hSpAl hNoSt2 x (by omega) (by omega)).trans
        (hAbove sFee sAlloc _ hF1 hSpFeeLe hNoStL x (by omega) (by omega)))
  have hTakTailCr : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 →
      (Leg.read sCr (legPtrAt lData j)).active = 0 := by
    intro j hj1 hj8
    have hVlj := legSpanValid hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
    have hEqJ : (Leg.read sCr (legPtrAt lData j)).active =
        (Leg.read sFee (legPtrAt lData j)).active :=
      hCtxCr.w (legPtrAt lData j + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have := hVlj.1
          have h0 : Leg.activeOff = 0 := rfl
          rw [h0, UInt64.add_zero] at hSt
          omega)
        (fun hWall => by
          have hInJ : inSpan (legPtrAt lData j) Leg.size (legPtrAt lData j + Leg.activeOff) := by
            have h0 : Leg.activeOff.toNat = 0 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan
            rw [UInt64.add_zero]
            omega
          have hInL := leg_in_pfl hPfL hj8 hInJ
          rcases hWall with hD | hM | hH | hL0
          · exact not_inSpan_of_spansDisjoint hDisjDL hInL (inFieldSpans_inSpan hPf.vd (by decide) hD)
          · exact not_inSpan_of_spansDisjoint hDisjML hInL (inFieldSpans_inSpan hPf.vm (by decide) hM)
          · have hVh : SpanValid lData PortfolioHeader.size := legLayout.hdrSpan_valid hVl
            have hHdr := inFieldSpans_inSpan hVh (by decide) hH
            have hLpJ := legPtrAt_toNat hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hH144 : PortfolioHeader.size.toNat = 144 := by decide
            unfold inSpan at hHdr
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hHdr
            omega
          · have hLp0 := legPtrAt_toNat hVl (by decide : (0 : UInt64) < MAX_LEGS)
            have hLpJ := legPtrAt_toNat hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hL0S := inFieldSpans_inSpan (legSpanValid hVl (by decide : (0 : UInt64) < MAX_LEGS))
              (by decide) hL0
            have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
            have hLeg : Leg.size.toNat = 104 := by decide
            have h0N : (0 : UInt64).toNat = 0 := rfl
            unfold inSpan at hL0S
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hL0S
            omega)
    exact hEqJ.trans (hTakAllZero j hj8)
  obtain ⟨hLT4Side, hLT4Raw, hLT4Entry, hLT4Bk, hLT4Slot, hLT4Mkt,
    hLT4Lock, hLT4Mm, hLT4Im, hHT2CapAdd, hHT2ImLe⟩ := hLT4
  have hVerTak := verifyLegFresh_std_fwd (p := lData) (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr)
    (fc := fc) (s := sCr) (rl := true) (rawB := 2_000_000) (expMm := 1_000_000) (expIm := 2_000_000)
    ((hFcCellsPres FreshCtx.progIdOff (by decide)).trans hFc0)
    ((hFcCellsPres FreshCtx.mktArrOff (by decide)).trans hFc1)
    ((hFcCellsPres FreshCtx.nArrOff (by decide)).trans hFc2)
    ((hFcCellsPres 40 (by decide)).trans hArr0)
    (fun e => by
      have := (b.slot_info (i := ⟨1, by omega⟩) (hNd' 1 (by decide))).1
      have : (0 : UInt64).toNat = 0 := rfl
      have : 0 < ACC_MEM_LO.toNat := by decide
      rw [e] at *
      omega)
    (by rw [hSlotKeyEq sCr hCrMso ⟨1, by omega⟩ (hNd' 1 (by decide)) (by simp) (by simp), fk1]
        change liqMktK = (Leg.read sCr (legPtrAt lData 0)).market
        rw [hCtxCr.rl]
        exact hLT4Mkt.symm)
    (by rw [hSlotOwnEq sCr hCrMso ⟨1, by omega⟩ (hNd' 1 (by decide)) (by simp) (by simp),
          hPidAgree sCr hCrMso]
        exact hF1.owned hOwn1)
    (by rw [hSlotLenEq sCr hCrMso ⟨1, by omega⟩ (hNd' 1 (by decide)) (by simp) (by simp),
          hF1.dataLen, hSz1]
        rfl)
    (by change (Market.read sCr mData).magic = MAGIC_MARKET
        rw [hCtxCr.rm]
        exact hMMag)
    (by change (Market.read sCr mData).lastOracleSlot = 1
        rw [hCtxCr.rm]
        exact hMLast)
    (by change (Market.read sCr mData).kLong = K_ZERO
        rw [hCtxCr.rm]
        exact hKL)
    (by change (Market.read sCr mData).oiLong = 2_000_000
        rw [hCtxCr.rm]
        exact hOiL)
    (by change (Market.read sCr mData).rawBasisLong = 2_000_000
        rw [hCtxCr.rm]
        exact hRawL)
    (by change (Market.read sCr mData).markPrice = 10_000_000
        rw [hCtxCr.rm]
        exact hMark)
    (by change (Market.read sCr mData).mmBps = 500
        rw [hCtxCr.rm]
        exact hMmB)
    (by change (Market.read sCr mData).imBps = 1000
        rw [hCtxCr.rm]
        exact hImB)
    (by change (Market.read sCr mData).minMm = 100
        rw [hCtxCr.rm]
        exact hMinMm)
    (by rw [hCtxCr.rl]
        exact hLT4Side)
    (by rw [hCtxCr.rl]
        exact hLT4Entry)
    (by rw [hCtxCr.rl]
        exact hLT4Bk)
    (by rw [hCtxCr.rl]
        exact hLT4Raw)
    (by rw [hCtxCr.rl]
        exact hLT4Mm)
    (by rw [hCtxCr.rl]
        exact hLT4Im)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  have hLT4Eq : Leg.read sCr (legPtrAt lData 0) =
      refLeg (refHdr HT0 liq1LT1 liq1M0) (liq1LT3 2_000_000) liq1M1 2 := hCtxCr.rl
  have hHT2Eq : PortfolioHeader.read sCr lData =
      refHdr (refHdr HT0 liq1LT1 liq1M0) (liq1LT3 2_000_000) liq1M1 := hCtxCr.rh
  have hFreshTak := freshLoop_one_fresh_fwd hFcNe
    (by rw [hLT4Eq]
        exact hLT4Slot)
    (fun _ => ⟨by rw [hLT4Eq]
                  exact hLT4Bk,
               by rw [hLT4Eq, hLT4Mm, hLT4Lock]
                  decide⟩)
    hVerTak hTakTailCr
  have hImTak : requirePortfolioIm lData fc 2 sCr = .ok () sCr :=
    requirePortfolioIm_one_fwd hFreshTak
      (by rw [hHT2Eq]
          exact hHT2CapAdd)
      (by rw [hHT2Eq]
          exact hHT2ImLe)
  have hFDataUnchCr : ∀ x, inSpan fData PflOff.size x → sCr.mem x = sFee.mem x := fun x hx =>
    hCtxCr.w x fun hW => hW.elim
      (fun hSt => by
        have := hPf.vp.1
        unfold inSpan at hx
        omega)
      (fun hWall => by
        rcases wall_sub hPfL (i := 0) (by decide) hWall with hD | hM | hL
        · exact not_inSpan_of_spansDisjoint hPf.dp hx hD
        · exact not_inSpan_of_spansDisjoint hPf.mp hx hM
        · exact not_inSpan_of_spansDisjoint hDisjPL hL hx)
  have hCtxVicCr : Ctx sCr sCr dData mData fData (legPtrAt fData 0) DFee liq1M1 HFee LFee := by
    have hHCr : PortfolioHeader.read sCr fData = HFee := by
      rw [← hPflFee]
      exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx =>
        (hFDataUnchCr x (by
          unfold inSpan at hx ⊢
          have : PortfolioHeader.size.toNat = 144 := by decide
          have : PflOff.size.toNat = 976 := by decide
          omega)).symm
    have hLCr : Leg.read sCr (legPtrAt fData 0) = LFee := by
      rw [← hLegFee]
      exact Leg.read_eq_of_mem_agree (legSpanValid hPf.vp (by decide)) fun x hx =>
        (hFDataUnchCr x (leg_in_pfl hPf (by decide) hx)).symm
    exact ⟨hCtxCr.rd, hCtxCr.rm, hHCr, hLCr, MemStackOr.refl _ _⟩
  have gTSide : Leg.get_side (legPtrAt lData 0) sAlloc = .ok SIDE_FLAT sAlloc := by
    change SvmStep.ok (Leg.read sAlloc (legPtrAt lData 0)).side sAlloc = _
    rw [hCtxAlloc.rl]
  exact ⟨sAlloc, sTSet, sCr, hNext6Fee, hNext7Fee, hNd7, hNd8, hSig8, hWr7, hNe27, hOwnMag7,
    hTDex, hTOwn, hAlloc, gTSide, hTSet, hCr, hImTak, hCtxVicCr, hRoomCr, hCrMso, hCtxCr.rh,
    by rw [hCtxCr.rl]
       exact hLT4Raw⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
