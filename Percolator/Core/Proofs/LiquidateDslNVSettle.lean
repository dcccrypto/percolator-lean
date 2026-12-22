import Percolator.Core.Proofs.LiquidateDslNVPrefix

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
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg syncLegMargins_fwd settleAndRefreshLeg_fwd
   findLegLoop_fwd clock_eq leg_in_pfl)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Shared Wall-Header Preservation, Leg-0 Freshness & Mode 1 Settle Stage -/

theorem wall_hdr_agree {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSzD : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSzM : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSzP : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hM : MemStackOr S.slots.sPre s
      (Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0)))
    (i : Fin ms.length) (hNDi : S.slots.nonDup i = true) :
    ∀ x, inSpanNat (S.slots.slotPtr i.val) 88 x → s.mem x = S.slots.sPre.mem x := by
  let b := S.slots
  have hPf := bundle_pframe b hLen hND0 hND1 hND2 hSzD hSzM hSzP
  have hWallSub (x : Ptr) (hx : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b hLen hND0 hND1 hND2 hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  intro x hx
  have hInfoI := b.slot_info (i := i) hNDi
  have hI1 : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := hInfoI.1
  have hx' : (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 := hx
  refine hM x fun hW => hW.elim
    (fun hSt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hSt' : x.toNat < STACK_MEM_HI.toNat := hSt
      omega)
    (fun hWall => by
      obtain ⟨j, _, hNdJ, hInJ⟩ := hWallSub x hWall
      have hInfoJ := b.slot_info (i := j) hNdJ
      have hJ2 : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
      have hP88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 := by
        have h88 : (88 : UInt64).toNat = 88 := rfl
        exact u64_add_toNat_noWrap (by omega)
      by_cases hEq : j = i
      · subst hEq
        have hInJ' : (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j.val + 88).toNat +
              ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) := hInJ
        omega
      · have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
            (c.acctOrEmpty (ms[i.val]'i.isLt).key).data.size x := by
          have hEqS : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b.slotPtr i.val := rfl
          have hEqSz : (c.acctOrEmpty (ms[i.val]'i.isLt).key).data.size = (b.acct i).data.size := rfl
          unfold inSlotFull inSpanNat
          rw [hEqS, hEqSz]
          omega
        have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val)
            (c.acctOrEmpty (ms[j.val]'j.isLt).key).data.size x := by
          have hEqS : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val = b.slotPtr j.val := rfl
          have hEqSz : (c.acctOrEmpty (ms[j.val]'j.isLt).key).data.size = (b.acct j).data.size := rfl
          have hD : b.dataPtr j.val = b.slotPtr j.val + 88 := rfl
          unfold inSlotFull inSpanNat
          rw [hEqS, hEqSz]
          unfold inSpanNat at hInJ
          rw [hD, hP88] at hInJ
          omega
        exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB
          j.isLt i.isLt (fun e => hEq (Fin.ext e)) (b.hNonDup j hNdJ) (b.hNonDup i hNDi)
          hInFullI hInFullJ)

theorem wall_progId_agree {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSzD : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSzM : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSzP : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hM : MemStackOr S.slots.sPre s
      (Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0))) :
    readPubkey s S.slots.progIdPtr = readPubkey S.slots.sPre S.slots.progIdPtr := by
  let b := S.slots
  have hPf := bundle_pframe b hLen hND0 hND1 hND2 hSzD hSzM hSzP
  have hWallSub (x : Ptr) (hx : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x) : b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b hLen hND0 hND1 hND2 hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  have hInfoP : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat ∧
      b.progIdPtr.toNat + 32 < 2 ^ 64 := b.disj_progId (i := ⟨0, by omega⟩) hND0
  refine readPubkey_eq_of_mem_agree (Nat.le_of_lt hInfoP.2) fun x hx =>
    hM x fun hW => hW.elim
      (fun hSt => by
        have hSep : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat :=
          Nat.le_of_lt (b.disj_stack (i := ⟨0, by omega⟩) hND0).1
        have hx' : b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 := hx
        have hSt' : x.toNat < STACK_MEM_HI.toNat := hSt
        omega)
      (fun hWall => by
        obtain ⟨j, _, hNdJ, hInJ⟩ := hWallSub x hWall
        have hDj : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat ∧
            b.progIdPtr.toNat + 32 < 2 ^ 64 := b.disj_progId hNdJ
        have hInfoJ := b.slot_info hNdJ
        have hJ2 : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hA88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 :=
          u64_add_toNat_noWrap (by omega)
        have hx' : b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 := hx
        have hInJ' : (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j.val + 88).toNat +
              ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) := hInJ
        omega)

theorem wall_slot_key_owner_len {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSzD : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSzM : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSzP : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hM : MemStackOr S.slots.sPre s
      (Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0)))
    (i : Fin ms.length) (hNDi : S.slots.nonDup i = true) :
    s.readU8 (S.slots.slotPtr i.val) = S.slots.sPre.readU8 (S.slots.slotPtr i.val) ∧
    readPubkey s (AccountView.keyPtr (S.slots.slotPtr i.val)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr i.val)) ∧
    readPubkey s (AccountView.ownerPtr (S.slots.slotPtr i.val)) =
      readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr i.val)) ∧
    s.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) := by
  let b := S.slots
  have hHdr := wall_hdr_agree S hLen hND0 hND1 hND2 hSzD hSzM hSzP hM i hNDi
  have hInfo := b.slot_info (i := i) hNDi
  have hInfo2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hHdr _ (by
      unfold inSpanNat
      omega)
  · have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hA8 : (b.slotPtr i.val + ABI.accKeyOffset).toNat = (b.slotPtr i.val).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (s1 := s) (s2 := b.sPre)
      (p := AccountView.keyPtr (b.slotPtr i.val)) (by
        change (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hHdr x (by
          have hx' : (b.slotPtr i.val + ABI.accKeyOffset).toNat ≤ x.toNat ∧
              x.toNat < (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 := hx
          change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
          omega)
  · have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hA40 : (b.slotPtr i.val + ABI.accOwnerOffset).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (s1 := s) (s2 := b.sPre)
      (p := AccountView.ownerPtr (b.slotPtr i.val)) (by
        change (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hHdr x (by
          have hx' : (b.slotPtr i.val + ABI.accOwnerOffset).toNat ≤ x.toNat ∧
              x.toNat < (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 := hx
          change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
          omega)
  · have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hA80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (s1 := s) (s2 := b.sPre)
      (p := b.slotPtr i.val + ABI.accDataLenOffset) (by omega) fun x hx => hHdr x (by
        have hx' : (b.slotPtr i.val + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr i.val + ABI.accDataLenOffset).toNat + 8 := hx
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
        omega)

theorem wall_nextCursor_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSzD : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSzM : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSzP : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hM : MemStackOr S.slots.sPre s
      (Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0)))
    (i : Fin ms.length) (hNDi : S.slots.nonDup i = true) :
    AccountView.nextCursor (S.slots.slotPtr i.val) s = .ok (S.slots.slotPtr (i.val + 1)) s := by
  let b := S.slots
  have hPre := b.validInput.nextCursor_at (k := i.val) (by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact i.isLt)
  obtain ⟨hA8, _, _, hA64⟩ :=
    wall_slot_key_owner_len S hLen hND0 hND1 hND2 hSzD hSzM hSzP hM i hNDi
  have h1 := (nextCursor_ok_iff (b.slotPtr i.val) (b.slotPtr (i.val + 1)) b.sPre b.sPre).mp hPre
  refine (nextCursor_ok_iff (b.slotPtr i.val) (b.slotPtr (i.val + 1)) s s).mpr ⟨rfl, ?_⟩
  rw [hA8, hA64]
  exact h1.2

theorem liq_verify_leg0_fresh {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {raw0 mm0 im0 : UInt64}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hMOwn : (S.slots.acct ⟨1, by omega⟩).owner = pid)
    (hSzD : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSzM : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSzP : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    {sFc : SvmState} {fc : Ptr} {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader} {L1 : Leg}
    (hCtx : Ctx S.slots.sPre sFc (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D1 M1 H1 L1)
    (hPid : sFc.readU64 (fc + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hArr : sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40)
    (hNArr : sFc.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hArr0 : sFc.readU64 (fc + 40) = S.slots.slotPtr 1)
    (hMMag : M1.magic = MAGIC_MARKET) (hMPrice : M1.markPrice = 10_000_000)
    (hMLast : M1.lastOracleSlot = 1) (hMImB : M1.imBps = 1000) (hMMmB : M1.mmBps = 500)
    (hMMinMm : M1.minMm = 100) (hMOiL : M1.oiLong = 2_000_000)
    (hMRawL : M1.rawBasisLong = 2_000_000) (hMKL : M1.kLong = K_ZERO)
    (hLSide : L1.side = SIDE_LONG) (hLMkt : L1.market = liqMktK)
    (hLRaw : L1.rawBasis = raw0) (hLEk : L1.entryK = K_ZERO) (hLBk : L1.bankruptMark = 0)
    (hLCMm : L1.cachedMm = mm0) (hLCIm : L1.cachedIm = im0)
    (hVals : (raw0 = 2_000_000 ∧ mm0 = 1_000_000 ∧ im0 = 2_000_000) ∨
      (raw0 = 500_000 ∧ mm0 = 250_000 ∧ im0 = 500_000)) :
    verifyLegMktFresh (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0) fc 2 false sFc =
      .ok () sFc := by
  let b := S.slots
  have f1 := S.facts 1 (by omega)
  obtain ⟨_, hK1Eq, hO1Eq, hLen1Eq⟩ :=
    wall_slot_key_owner_len S (by omega) hND0 hND1 hND2 hSzD hSzM hSzP hCtx.w ⟨1, by omega⟩ hND1
  have hPidEq := wall_progId_agree S (by omega) hND0 hND1 hND2 hSzD hSzM hSzP hCtx.w
  have hInfo1 := b.slot_info (i := ⟨1, by omega⟩) hND1
  have hMktNe0 : b.slotPtr 1 ≠ 0 := by
    intro e
    have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
    have h2 : (b.slotPtr 1).toNat = 0 := by
      rw [e]
      rfl
    have h3 : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hLen1 : sFc.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    rw [hLen1Eq, f1.dataLen, hSzM]
    rfl
  exact verifyLegFresh_std_fwd (p := b.dataPtr 2) (mkt := b.slotPtr 1)
    (pidPtr := b.progIdPtr) (fc := fc) (s := sFc) (rl := false)
    hPid hArr hNArr hArr0 hMktNe0
    (by
      have hL : (Leg.read sFc (legPtrAt (b.dataPtr 2) 0)).market = liqMktK := by
        rw [hCtx.rl]
        exact hLMkt
      have fk1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = liqMktK :=
        f1.key.trans hK1
      rw [hK1Eq, fk1]
      simpa [Leg.read] using hL.symm)
    (by
      rw [hO1Eq, hPidEq]
      exact f1.owned hMOwn)
    hLen1
    (by
      change (Market.read sFc (b.dataPtr 1)).magic = MAGIC_MARKET
      rw [hCtx.rm]
      exact hMMag)
    (by
      change (Market.read sFc (b.dataPtr 1)).lastOracleSlot = 1
      rw [hCtx.rm]
      exact hMLast)
    (by
      change (Market.read sFc (b.dataPtr 1)).kLong = K_ZERO
      rw [hCtx.rm]
      exact hMKL)
    (by
      change (Market.read sFc (b.dataPtr 1)).oiLong = 2_000_000
      rw [hCtx.rm]
      exact hMOiL)
    (by
      change (Market.read sFc (b.dataPtr 1)).rawBasisLong = 2_000_000
      rw [hCtx.rm]
      exact hMRawL)
    (by
      change (Market.read sFc (b.dataPtr 1)).markPrice = 10_000_000
      rw [hCtx.rm]
      exact hMPrice)
    (by
      change (Market.read sFc (b.dataPtr 1)).mmBps = 500
      rw [hCtx.rm]
      exact hMMmB)
    (by
      change (Market.read sFc (b.dataPtr 1)).imBps = 1000
      rw [hCtx.rm]
      exact hMImB)
    (by
      change (Market.read sFc (b.dataPtr 1)).minMm = 100
      rw [hCtx.rm]
      exact hMMinMm)
    (by
      rw [hCtx.rl]
      exact hLSide)
    (by
      rw [hCtx.rl]
      exact hLEk)
    (by
      rw [hCtx.rl]
      exact hLBk)
    (by
      rw [hCtx.rl]
      exact hLRaw)
    (by
      rw [hCtx.rl]
      exact hLCMm)
    (by
      rw [hCtx.rl]
      exact hLCIm)
    hVals

theorem liq1_to_settle_stage_gen {c : Chain} {ms : List TxAccMeta} {dAcct pAcct : ChainAcct}
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hK2 : (ms[2]'(by omega)).key = liqPflK)
    (hK3 : (ms[3]'(by omega)).key = liqDestK)
    (hK4 : (ms[4]'(by omega)).key = liqMintK)
    (hK5 : (ms[5]'(by omega)).key = liqVaultK)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW0 : (ms[0]'(by omega)).isWritable = true)
    (hW1 : (ms[1]'(by omega)).isWritable = true)
    (hW2 : (ms[2]'(by omega)).isWritable = true)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSpecsLen : S.slots.specs.length = ms.length)
    (hSlot : c.slot = 2)
    (hD0 : c.acctOrEmpty liqDexK = dAcct)
    (hDOwn : dAcct.owner = liqPid)
    (hSzD : dAcct.data.size = Dex.size.toNat)
    (hDMag : (Dex.readBytes dAcct.data).magic = MAGIC_DEX)
    (hDMint : (Dex.readBytes dAcct.data).quoteMint = liqMintK)
    (hDVault : (Dex.readBytes dAcct.data).vaultPda = liqVaultK)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hPOwn : pAcct.owner = liqPid)
    (hMintOwn : (c.acctOrEmpty liqMintK).owner = splTokenProgId)
    (hVaultOwn : (c.acctOrEmpty liqVaultK).owner = splTokenProgId)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hAct0 : (legAt pAcct.data 0).active = 1)
    (hSide0 : (legAt pAcct.data 0).side = SIDE_LONG)
    (hMid0 : (legAt pAcct.data 0).marketId = 0)
    (hMkt0 : (legAt pAcct.data 0).market = liqMktK)
    (hEk0 : (legAt pAcct.data 0).entryK = K_ZERO)
    (hPnl0 : (legAt pAcct.data 0).posPnl = 0)
    (hFit : SyncFits (legAt pAcct.data 0) liq1M0 (PortfolioHeader.readBytes pAcct.data)) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let D0 := Dex.readBytes dAcct.data
    let H0 := PortfolioHeader.readBytes pAcct.data
    let L0 := legAt pAcct.data 0
    ∃ sClk sSet,
      unpackLiq7Flat ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
          b.slotPtr 6, TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre ∧
      Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat ms.length) b.sPre ∧
      loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre = .ok 1 b.sPre ∧
      loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre = .ok 0 b.sPre ∧
      checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre ∧
      checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        b.sPre = .ok () b.sPre ∧
      Kernels.getClockSlot b.sPre = .ok 2 sClk ∧
      checkOracleFresh mData 2 sClk = .ok () sClk ∧
      findLegLoop fData 0 0 sClk = .ok 0 sClk ∧
      Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch sClk = .ok () sClk ∧
      settleAndRefreshLeg dData mData fData 0 2 false sClk = .ok 0 sSet ∧
      Ctx b.sPre sClk dData mData fData (legPtrAt fData 0) D0 liq1M0 H0 L0 ∧
      Ctx b.sPre sSet dData mData fData (legPtrAt fData 0) D0 liq1M0
        (refHdr H0 L0 liq1M0) (refLeg H0 L0 liq1M0 2) ∧
      (sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (∀ j : Nat, 1 ≤ j → j < 8 →
        Leg.read sSet (legPtrAt fData (UInt64.ofNat j)) = legAt pAcct.data j) := by
  let b := S.slots
  obtain ⟨hSzM, hMMag, hMDex, hMStat, hMId, _, hMLast, hMStale,
    _, _, _, _, _, hMKL, _, _⟩ := liq1_mkt_props
  have hAc0 : b.acct ⟨0, by omega⟩ = dAcct := by
    have h0 : b.acct ⟨0, by omega⟩ = c.acctOrEmpty (ms[0]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h0, hK0]
    exact hD0
  have hAc1 : b.acct ⟨1, by omega⟩ = mkLiq1MktAcct := by
    have h1 : b.acct ⟨1, by omega⟩ = c.acctOrEmpty (ms[1]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h1, hK1]
    exact hM0
  have hAc2 : b.acct ⟨2, by omega⟩ = pAcct := by
    have h2 : b.acct ⟨2, by omega⟩ = c.acctOrEmpty (ms[2]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h2, hK2]
    exact hP0
  obtain ⟨hUnp, hNum, hMode, hReq, hStDsl, hCust⟩ :=
    liq_common_prefix_gen S (by omega) hK0 hK1 hK2 hK3 hK4 hK5 hK6 hW0 hW1 hW2 hND0 hND1 hND2
      hD0 hM0 hP0 hDOwn rfl hPOwn hMintOwn hVaultOwn hSzD hSzM hSzP hDMag hDMint hDVault
      hMMag hMDex hMStat hMId hPMag hPDex (by decide) (by decide) (by decide) hSpecsLen
  have hSzD0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := by
    rw [hAc0]
    exact hSzD
  have hSzM1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat := by
    rw [hAc1]
    exact hSzM
  have hSzP2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := by
    rw [hAc2]
    exact hSzP
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by omega) hND0 hND1 hND2 hSzD0 hSzM1 hSzP2
  have hRdD0 : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes dAcct.data := by
    have h := (Dex.readBytes_eq_read_pre b hND0 (by
      rw [hSzD0]
      decide)).symm
    rw [hAc0] at h
    exact h
  have hRdM0 : Market.read b.sPre (b.dataPtr 1) = liq1M0 := by
    have h := (Market.readBytes_eq_read_pre b hND1 (by
      rw [hSzM1]
      decide)).symm
    rw [hAc1] at h
    exact h
  have hRdH0 : PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes pAcct.data := by
    have h := (PortfolioHeader.readBytes_eq_read_pre b hND2 (by
      rw [hSzP2]
      decide)).symm
    rw [hAc2] at h
    exact h
  have hRdL0 : ∀ j : Nat, j < 8 →
      Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j := by
    intro j hj
    have h := (legAt_eq_read_pre_gen b hND2 hPf.vp hSzP2 hj).symm
    rw [hAc2] at h
    exact h
  have hCtx0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) (Dex.readBytes dAcct.data) liq1M0
      (PortfolioHeader.readBytes pAcct.data)
      (legAt pAcct.data 0) := ⟨hRdD0, hRdM0, hRdH0, hRdL0 0 (by decide), MemStackOr.refl _ _⟩
  have hRoomPre : StackRoom b.sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat
                                              decide, Nat.le_refl _⟩
  obtain ⟨slotV, sClk, hClkCert, hSlotEq, hSpClk⟩ :=
    TxForward.fwd_getClockSlot b.sPre (hRoomPre.mono (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot2 : slotV = 2 := hSlotEq.trans hSlot
  subst hSlot2
  have hClk : Kernels.getClockSlot b.sPre = .ok 2 sClk := clock_eq hClkCert.run
  have hCtxClk := hCtx0.stackOnly (hPf.leg (i := 0) (by decide)) hClkCert.mem
  have hOrac : checkOracleFresh (b.dataPtr 1) 2 sClk = .ok () sClk := by
    unfold checkOracleFresh
    have g1 : Market.get_lastOracleSlot (b.dataPtr 1) sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk (b.dataPtr 1)).lastOracleSlot sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMLast
    have g2 : Market.get_maxStaleness (b.dataPtr 1) sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk (b.dataPtr 1)).maxStaleness sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMStale
    rw [bind_ok g1, bind_ok g2, ite_eq_left (by decide), require_succeeds _ _ sClk (by decide)]
  have hFind0 : findLegLoop (b.dataPtr 2) 0 0 sClk = .ok 0 sClk :=
    findLegLoop_fwd (b.dataPtr 2) 0 0 sClk (by decide) ⟨by
      rw [hCtxClk.rl, hAct0]
      decide, by
      rw [hCtxClk.rl]
      exact hMid0⟩ (by
        intro j _ hj0
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
  have hReqMkt : Leg.require_market (legPtrAt (b.dataPtr 2) 0)
      (AccountView.keyPtr (b.slotPtr 1)) PErr.marketMismatch sClk = .ok () sClk := by
    obtain ⟨_, hKeyClk, _, _⟩ := wall_slot_key_owner_len S (by omega) hND0 hND1 hND2
      hSzD0 hSzM1 hSzP2 hCtxClk.w ⟨1, by omega⟩ hND1
    unfold Leg.require_market requireKeyEq
    have hEq : pubkeyEq (legPtrAt (b.dataPtr 2) 0 + Leg.marketOff)
        (AccountView.keyPtr (b.slotPtr 1)) sClk = .ok true sClk :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        have hLM : (Leg.read sClk (legPtrAt (b.dataPtr 2) 0)).market = liqMktK := by
          rw [hCtxClk.rl]
          exact hMkt0
        have fk1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = liqMktK :=
          (S.facts 1 (by omega)).key.trans hK1
        rw [hKeyClk, fk1]
        simpa [Leg.read] using hLM, rfl⟩
    rw [bind_ok hEq]
    rfl
  have hRoomClk : StackRoom sClk 40 := by
    refine ⟨?_, ?_⟩
    · rw [hSpClk]
      change 40 ≤ (STACK_MEM_HI - 40).toNat
      decide
    · rw [hSpClk]
      change (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
      decide
  obtain ⟨sSet, hSettle, hSySet⟩ :=
    settleAndRefreshLeg_fwd hPf (i := 0) (by decide) 2 false hCtxClk hRoomClk hFit
      (fun _ _ => by
        rw [hEk0]
        change K_ZERO = if ((legAt pAcct.data 0).side == SIDE_LONG) = true then liq1M0.kLong else liq1M0.kShort
        rw [hSide0, ite_eq_left (by decide)]
        exact hMKL.symm)
      hPnl0
  have hCtxSet := hSySet.ref.2
  have hSpSet : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hLo := hSySet.ref.1.1
    have hHi := hSySet.ref.1.2
    rw [hSpClk] at hLo hHi
    have h1 : 640 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have h2 : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
    change (STACK_MEM_HI - 40).toNat - 40 ≤ sSet.stackSp.toNat at hLo
    change sSet.stackSp.toNat ≤ (STACK_MEM_HI - 40).toNat at hHi
    omega
  have hOtherLegs : ∀ j : Nat, 1 ≤ j → j < 8 →
      Leg.read sSet (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j := by
    intro j hj1 hj8
    have hjLt : (UInt64.ofNat j).toNat < 8 := by
      rw [u64_ofNat_small j (by omega)]
      exact hj8
    have hVj := (hPf.leg (i := UInt64.ofNat j) hjLt).vl
    have hDisjLeg : ∀ x, inSpan (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) Leg.size x →
        ¬ Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      intro x hx hW
      have hInP := leg_in_pfl hPf hjLt hx
      rcases hW with hD | hM | hP
      · have hD' := inFieldSpans_inSpan hPf.vd (by decide) hD
        have := hPf.dp
        unfold spansDisjoint at this
        unfold inSpan at hD' hInP
        omega
      · have hM' := inFieldSpans_inSpan hPf.vm (by decide) hM
        have := hPf.mp
        unfold spansDisjoint at this
        unfold inSpan at hM' hInP
        omega
      · have hPtrJ : (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)).toNat =
            (b.dataPtr 2).toNat + 144 + j * 104 := by
          have hP2 : (b.dataPtr 2).toNat + PflOff.size.toNat < 2 ^ 64 := hPf.vp.2
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hjN : (UInt64.ofNat j).toNat = j := u64_ofNat_small j (by omega)
          have h104 : (104 : UInt64).toNat = 104 := rfl
          have h144 : (144 : UInt64).toNat = 144 := rfl
          have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
            rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by
              change j * 104 < 2 ^ 64
              omega)]
          have hA1 : (b.dataPtr 2 + 144).toNat = (b.dataPtr 2).toNat + 144 :=
            u64_add_toNat_noWrap (by omega)
          change (b.dataPtr 2 + 144 + UInt64.ofNat j * 104).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [hA1, hMul]
            omega), hA1, hMul]
        rcases hP with hHdr | hL0
        · have hVh : SpanValid (b.dataPtr 2) PortfolioHeader.size := legLayout.hdrSpan_valid hPf.vp
          have hH' := inFieldSpans_inSpan hVh (by decide) hHdr
          have hHSz : PortfolioHeader.size.toNat = 144 := rfl
          unfold inSpan at hH' hx
          omega
        · have hL0' := inFieldSpans_inSpan (hPf.leg (i := 0) (by decide)).vl (by decide) hL0
          have hP2 : (b.dataPtr 2).toNat + PflOff.size.toNat < 2 ^ 64 := hPf.vp.2
          have hPfl : PflOff.size.toNat = 976 := by decide
          have hPtr0 : (legPtrAt (b.dataPtr 2) 0).toNat = (b.dataPtr 2).toNat + 144 := by
            have h144 : (144 : UInt64).toNat = 144 := rfl
            change (b.dataPtr 2 + 144 + 0 * 104).toNat = _
            have hZ : (0 : UInt64) * 104 = 0 := rfl
            rw [hZ, UInt64.add_zero]
            exact u64_add_toNat_noWrap (by omega)
          have hLSz : Leg.size.toNat = 104 := rfl
          unfold inSpan at hL0' hx
          omega
    exact (Leg.read_eq_of_memStackOr hVj hCtxSet.w hDisjLeg).trans (hRdL0 j hj8)
  exact ⟨sClk, sSet, hUnp, hNum, hMode, hReq, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt,
    hSettle, hCtxClk, hCtxSet, hSpSet, hOtherLegs⟩

theorem liq1_to_settle_stage {c : Chain} {ms : List TxAccMeta} {pAcct : ChainAcct}
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hK2 : (ms[2]'(by omega)).key = liqPflK)
    (hK3 : (ms[3]'(by omega)).key = liqDestK)
    (hK4 : (ms[4]'(by omega)).key = liqMintK)
    (hK5 : (ms[5]'(by omega)).key = liqVaultK)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW0 : (ms[0]'(by omega)).isWritable = true)
    (hW1 : (ms[1]'(by omega)).isWritable = true)
    (hW2 : (ms[2]'(by omega)).isWritable = true)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hSpecsLen : S.slots.specs.length = ms.length)
    (hSlot : c.slot = 2)
    (hD0 : c.acctOrEmpty liqDexK = liq1DexAcct)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hPOwn : pAcct.owner = liqPid)
    (hMintOwn : (c.acctOrEmpty liqMintK).owner = splTokenProgId)
    (hVaultOwn : (c.acctOrEmpty liqVaultK).owner = splTokenProgId)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hAct0 : (legAt pAcct.data 0).active = 1)
    (hSide0 : (legAt pAcct.data 0).side = SIDE_LONG)
    (hMid0 : (legAt pAcct.data 0).marketId = 0)
    (hMkt0 : (legAt pAcct.data 0).market = liqMktK)
    (hEk0 : (legAt pAcct.data 0).entryK = K_ZERO)
    (hPnl0 : (legAt pAcct.data 0).posPnl = 0)
    (hFit : SyncFits (legAt pAcct.data 0) liq1M0 (PortfolioHeader.readBytes pAcct.data)) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let H0 := PortfolioHeader.readBytes pAcct.data
    let L0 := legAt pAcct.data 0
    ∃ sClk sSet,
      unpackLiq7Flat ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
          b.slotPtr 6, TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre ∧
      Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat ms.length) b.sPre ∧
      loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre = .ok 1 b.sPre ∧
      loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre = .ok 0 b.sPre ∧
      checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre ∧
      checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        b.sPre = .ok () b.sPre ∧
      Kernels.getClockSlot b.sPre = .ok 2 sClk ∧
      checkOracleFresh mData 2 sClk = .ok () sClk ∧
      findLegLoop fData 0 0 sClk = .ok 0 sClk ∧
      Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch sClk = .ok () sClk ∧
      settleAndRefreshLeg dData mData fData 0 2 false sClk = .ok 0 sSet ∧
      Ctx b.sPre sClk dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H0 L0 ∧
      Ctx b.sPre sSet dData mData fData (legPtrAt fData 0) liq1D0 liq1M0
        (refHdr H0 L0 liq1M0) (refLeg H0 L0 liq1M0 2) ∧
      (sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (∀ j : Nat, 1 ≤ j → j < 8 →
        Leg.read sSet (legPtrAt fData (UInt64.ofNat j)) = legAt pAcct.data j) :=
  let ⟨hSzD, _, _, _, hDMag, hDMint, hDVault, _⟩ := liq1_data_props
  liq1_to_settle_stage_gen S hLen hK0 hK1 hK2 hK3 hK4 hK5 hK6 hW0 hW1 hW2 hND0 hND1 hND2
    hSpecsLen hSlot hD0 rfl hSzD hDMag hDMint hDVault hM0 hP0 hPOwn hMintOwn hVaultOwn
    hSzP hPMag hPDex hAct0 hSide0 hMid0 hMkt0 hEk0 hPnl0 hFit

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
