import Percolator.Verify.TypedAuthenticPoolWitnessMod

/-!
Symbolic forward execution of the pure pre-CPI stages of `InsuranceModule.handleDepositK 0` on
`witFlatInit`: `depPreInit`, `depInitReceipt`, and `getClockSlot_gen`.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessPre

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticModuleDepositStage
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open ConstructiveAuto TxForward SymExec FrameAuto

def witAccs : Percolator.Verify.TypedModuleMathAndIns.InsLiquidityAccounts :=
  ⟨10, witA 0, witA 1, witA 2, witA 3, witA 4, witA 5, witA 6, witA 7, witA 8, witA 9,
   { ptr := witIxPtr, len := 9 }, witProgPtr⟩

def witPreWrite (x : Ptr) : Prop :=
  inSpan (dataPtr (witA 0) + 16) 8 x ∨ inSpan (dataPtr (witA 1)) 136 x

theorem flat_pkEq {p1 p2 : Ptr} {pk : Pubkey}
    (h1 : readPubkey witFlatInit p1 = pk) (h2 : readPubkey witFlatInit p2 = pk) :
    pubkeyEq p1 p2 witFlatInit = .ok true witFlatInit :=
  (pubkeyEq_ok_iff p1 p2 true witFlatInit witFlatInit).mpr ⟨by simp [h1, h2], rfl⟩

theorem flat_rdU8 (p : Ptr) (v : UInt8) (h : witModMem p = v) :
    witFlatInit.readU8 p = v := h

theorem flat_rdU16 (p : Ptr) (v : UInt16)
    (h : ((witModMem p).toUInt16 ||| ((witModMem (p + 1)).toUInt16 <<< 8)) = v) :
    witFlatInit.readU16 p = v := h

theorem flat_rdU32 (p : Ptr) (v : UInt32)
    (h : ((witModMem p).toUInt32 ||| ((witModMem (p + 1)).toUInt32 <<< 8) |||
          ((witModMem (p + 2)).toUInt32 <<< 16) ||| ((witModMem (p + 3)).toUInt32 <<< 24)) = v) :
    witFlatInit.readU32 p = v := h

theorem flat_rdU64 (p : Ptr) (v : UInt64) (h : memReadU64 witModMem p = v) :
    witFlatInit.readU64 p = v := by
  rw [← memReadU64_eq_readU64]
  exact h

theorem flat_rdPk (p : Ptr) (pk : Pubkey)
    (h : (⟨memReadU64 witModMem p, memReadU64 witModMem (p + 8),
           memReadU64 witModMem (p + 16), memReadU64 witModMem (p + 24)⟩ : Pubkey) = pk) :
    readPubkey witFlatInit p = pk := by
  unfold readPubkey
  simp only [← memReadU64_eq_readU64]
  exact h

private theorem flat_nd (k : Nat) (h : witModMem (witA k) = ABI.nonDupMarker) :
    InsuranceModule.requireNonDup (witA k) witFlatInit = .ok () witFlatInit := by
  unfold InsuranceModule.requireNonDup AccountView.requireNonDup
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, flat_rdU8 _ _ h, beq_self_eq_true,
    SolanaM.require, ↓reduceIte, SolanaM.pure]

private theorem flat_isW (k : Nat) (h : witModMem (witA k + ABI.accIsWritableOffset) = 1) :
    AccountView.isWritable (witA k) witFlatInit = .ok true witFlatInit := by
  unfold AccountView.isWritable
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, flat_rdU8 _ _ h, Pure.pure, SolanaM.pure]
  rfl

private theorem flat_isS (k : Nat) (h : witModMem (witA k + ABI.accIsSignerOffset) = 1) :
    AccountView.isSigner (witA k) witFlatInit = .ok true witFlatInit := by
  unfold AccountView.isSigner
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, flat_rdU8 _ _ h, Pure.pure, SolanaM.pure]
  rfl

theorem wit_checkedAdd {s : SvmState} (a b : UInt64) (h : decide (a + b ≥ a) = true) :
    checkedAdd64 a b s = .ok (a + b) s := by
  unfold checkedAdd64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, h, ↓reduceIte, Pure.pure, SolanaM.pure]

private theorem wit_mulDiv_fast {s : SvmState} (a b d : UInt64) (h1 : (d != 0) = true)
    (h2 : (a == 0 || b == 0) = false) (h3 : a ||| b ≤ 0xFFFFFFFF) :
    Math.mulDiv64 a b d s = .ok ((a * b) / d) s := by
  unfold Math.mulDiv64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, h1, h2, h3, ↓reduceIte,
    Bool.false_eq_true, Pure.pure, SolanaM.pure]

private theorem depPreInit_ok_gen {s : SvmState} {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : AccountView}
    {ixP prP : Ptr}
    (hP0 : parseIxOnly ACC_MEM_LO s = .ok (10, p0, { ptr := ixP, len := 9 }, prP) s)
    (hC0 : nextCursor p0 s = .ok p1 s) (hC1 : nextCursor p1 s = .ok p2 s)
    (hC2 : nextCursor p2 s = .ok p3 s) (hC3 : nextCursor p3 s = .ok p4 s)
    (hC4 : nextCursor p4 s = .ok p5 s) (hC5 : nextCursor p5 s = .ok p6 s)
    (hC6 : nextCursor p6 s = .ok p7 s) (hC7 : nextCursor p7 s = .ok p8 s)
    (hC8 : nextCursor p8 s = .ok p9 s)
    (hN0 : InsuranceModule.requireNonDup p0 s = .ok () s)
    (hN1 : InsuranceModule.requireNonDup p1 s = .ok () s)
    (hN2 : InsuranceModule.requireNonDup p2 s = .ok () s)
    (hN3 : InsuranceModule.requireNonDup p3 s = .ok () s)
    (hN4 : InsuranceModule.requireNonDup p4 s = .ok () s)
    (hN5 : InsuranceModule.requireNonDup p5 s = .ok () s)
    (hN6 : InsuranceModule.requireNonDup p6 s = .ok () s)
    (hN7 : InsuranceModule.requireNonDup p7 s = .ok () s)
    (hN8 : InsuranceModule.requireNonDup p8 s = .ok () s)
    (hN9 : InsuranceModule.requireNonDup p9 s = .ok () s)
    (hW0 : AccountView.isWritable p0 s = .ok true s)
    (hW1 : AccountView.isWritable p1 s = .ok true s)
    (hS2 : AccountView.isSigner p2 s = .ok true s)
    (hW3 : AccountView.isWritable p3 s = .ok true s)
    (hW4 : AccountView.isWritable p4 s = .ok true s)
    (hW5 : AccountView.isWritable p5 s = .ok true s)
    (hW7 : AccountView.isWritable p7 s = .ok true s)
    (hPool : checkInsPool p0 prP s = .ok () s)
    (hTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr p8 PErr.invalidTokenProg s = .ok () s)
    (hAmt : s.readU64 (ixP + 1) = 100)
    (hPkC : pubkeyEq (keyPtr p9) (dataPtr p0 + InsPoolOff.percolatorProg) s = .ok true s)
    (hPkD : pubkeyEq (keyPtr p3) (dataPtr p0 + InsPoolOff.dex) s = .ok true s)
    (hPkM : pubkeyEq (keyPtr p4) (dataPtr p0 + InsPoolOff.market) s = .ok true s)
    (hPkQ : pubkeyEq (keyPtr p6) (dataPtr p0 + InsPoolOff.quoteMint) s = .ok true s)
    (hPkMO : pubkeyEq (ownerPtr p4) (keyPtr p9) s = .ok true s)
    (hMDl : s.readU64 (p4 + ABI.accDataLenOffset) = 464)
    (hMMg : s.readU32 (dataPtr p4 + MktOff.magic) = MAGIC_MARKET)
    (hMId : requireMarketId (dataPtr p0) (dataPtr p4) s = .ok () s)
    (hMSt : s.readU8 (dataPtr p4 + MktOff.status) = STATUS_ACTIVE)
    (hNav : depositNav 0 (dataPtr p4) s = .ok 500 s)
    (hPkRO : pubkeyEq (ownerPtr p1) prP s = .ok true s)
    (hRDl : s.readU64 (p1 + ABI.accDataLenOffset) = 136)
    (hRLm : s.readU64 (p1 + ABI.accLamportsOffset) = 1000)
    (hTot : s.readU64 (dataPtr p0 + InsPoolOff.totalShares) = 500) :
    depPreInit 0 ACC_MEM_LO s =
      .ok (⟨10, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, { ptr := ixP, len := 9 }, prP⟩,
           100, 100, 600, 500) s := by
  have hMd : Math.mulDiv64 100 500 500 s = .ok 100 s := wit_mulDiv_fast 100 500 500 rfl rfl (by decide)
  have hAdd : checkedAdd64 500 100 s = .ok 600 s := wit_checkedAdd 500 100 rfl
  unfold depPreInit
  simp only [Bind.bind, SolanaM.bind, hP0, SolanaM.require,
    show decide ((10 : UInt64) ≥ 10) = true from rfl, beq_self_eq_true, Bool.true_or, Bool.and_self,
    show decide ((100 : UInt64) > 0) = true from rfl, show ¬ ((9 : UInt64) ≥ 17) by decide,
    show decide ((464 : UInt64) ≥ MktOff.size) = true from rfl,
    show ((136 : UInt64) == InsRecOff.size) = true from rfl,
    show ((500 : UInt64) == 0) = false from rfl, show decide ((500 : UInt64) > 0) = true from rfl,
    show decide ((100 : UInt64) ≥ 0) = true from rfl, ↓reduceIte, Bool.false_eq_true,
    hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8,
    hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8, hN9,
    hW0, hW1, hS2, hW3, hW4, hW5, hW7, hPool, hTok,
    loadU64, rawLoadU64, hAmt, hPkC, hPkD, hPkM, hPkQ, hPkMO,
    AccountView.dataLen, AccountView.lamports, hRLm, show ((1000 : UInt64) != 0) = true from rfl, hMDl, loadU32, rawLoadU32, hMMg, hMId,
    loadU8, rawLoadU8, hMSt, hNav, hPkRO, hRDl, hTot, hMd, hAdd, Pure.pure, SolanaM.pure]

theorem wit_depPreInit_ok :
    depPreInit 0 ACC_MEM_LO witFlatInit = .ok (witAccs, 100, 100, 600, 500) witFlatInit := by
  have hNc (k : Nat) (hk : k < 9) :
      AccountView.nextCursor (witA k) witFlatInit = .ok (witA (k + 1)) witFlatInit := by
    have h := witFlat_validInput.nextCursor_at (k := k) (by
      have : witSpecs.length = 10 := rfl
      omega)
    simpa only [witA] using h
  have hNd : ∀ k : Fin 10, InsuranceModule.requireNonDup (witA k.val) witFlatInit = .ok () witFlatInit := by
    intro k
    refine flat_nd k.val ?_
    have : ∀ j : Fin 10, witModMem (witA j.val) = ABI.nonDupMarker := by decide
    exact this k
  have hChkPool : checkInsPool (witA 0) witProgPtr witFlatInit = .ok () witFlatInit := by
    unfold checkInsPool
    have hEq := flat_pkEq (flat_rdPk (ownerPtr (witA 0)) witModId (by decide))
      (flat_rdPk witProgPtr witModId (by decide))
    have hDl := flat_rdU64 (witA 0 + ABI.accDataLenOffset) 168 (by decide)
    have hMg := flat_rdU32 (dataPtr (witA 0) + InsPoolOff.magic) MAGIC_INS_POOL (by decide)
    simp only [Bind.bind, SolanaM.bind, hEq, AccountView.dataLen, rawLoadU64, hDl, loadU32,
      rawLoadU32, hMg, SolanaM.require, show decide ((168 : UInt64) ≥ InsPoolOff.size) = true from rfl,
      beq_self_eq_true, ↓reduceIte, SolanaM.pure]
  have hChkTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr (witA 8) PErr.invalidTokenProg witFlatInit =
      .ok () witFlatInit :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff (witA 8) PErr.invalidTokenProg
      witFlatInit witFlatInit).mpr ⟨rfl, Or.inl (flat_rdPk (keyPtr (witA 8)) splTokenProgId (by decide))⟩
  have hReqId : requireMarketId (dataPtr (witA 0)) (dataPtr (witA 4)) witFlatInit = .ok () witFlatInit := by
    unfold requireMarketId
    have hp := flat_rdU64 (dataPtr (witA 0) + InsPoolOff.marketId) 1 (by decide)
    have hm := flat_rdU64 (dataPtr (witA 4) + MktOff.marketId) 1 (by decide)
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hp, hm, SolanaM.require,
      beq_self_eq_true, ↓reduceIte, SolanaM.pure]
  have hNav : depositNav 0 (dataPtr (witA 4)) witFlatInit = .ok 500 witFlatInit := by
    unfold depositNav
    have hIns := flat_rdU64 (dataPtr (witA 4) + MktOff.insurance) 500 (by decide)
    have hFr := flat_rdU64 (dataPtr (witA 4) + MktOff.insFronted) 0 (by decide)
    have hBps := flat_rdU16 (dataPtr (witA 4) + MktOff.maxFrontBps) 5000 (by decide)
    have hAdd5 : checkedAdd64 500 0 witFlatInit = .ok 500 witFlatInit := wit_checkedAdd 500 0 rfl
    have hMdF : Math.mulDiv64 500 (5000 : UInt16).toUInt64 BPS_DEN witFlatInit = .ok 250 witFlatInit :=
      wit_mulDiv_fast 500 (5000 : UInt16).toUInt64 BPS_DEN rfl rfl (by decide)
    simp only [Bind.bind, SolanaM.bind, beq_self_eq_true, ↓reduceIte, loadU64, rawLoadU64,
      hIns, hFr, hAdd5, loadU16, rawLoadU16, hBps, hMdF, SolanaM.require,
      show decide ((0 : UInt64) ≤ 250) = true from rfl, Pure.pure, SolanaM.pure]
  exact depPreInit_ok_gen witFlat_validInput.parseIxOnly_valid
    (hNc 0 (by decide)) (hNc 1 (by decide)) (hNc 2 (by decide)) (hNc 3 (by decide))
    (hNc 4 (by decide)) (hNc 5 (by decide)) (hNc 6 (by decide)) (hNc 7 (by decide)) (hNc 8 (by decide))
    (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) (hNd ⟨2, by decide⟩) (hNd ⟨3, by decide⟩)
    (hNd ⟨4, by decide⟩) (hNd ⟨5, by decide⟩) (hNd ⟨6, by decide⟩) (hNd ⟨7, by decide⟩)
    (hNd ⟨8, by decide⟩) (hNd ⟨9, by decide⟩)
    (flat_isW 0 (by decide)) (flat_isW 1 (by decide)) (flat_isS 2 (by decide))
    (flat_isW 3 (by decide)) (flat_isW 4 (by decide)) (flat_isW 5 (by decide)) (flat_isW 7 (by decide))
    hChkPool hChkTok (flat_rdU64 (witIxPtr + 1) 100 (by decide))
    (flat_pkEq (flat_rdPk (keyPtr (witA 9)) concreteTypedWorld.progId (by decide))
      (flat_rdPk (dataPtr (witA 0) + InsPoolOff.percolatorProg) concreteTypedWorld.progId (by decide)))
    (flat_pkEq (flat_rdPk (keyPtr (witA 3)) concreteTypedWorld.dexKey (by decide))
      (flat_rdPk (dataPtr (witA 0) + InsPoolOff.dex) concreteTypedWorld.dexKey (by decide)))
    (flat_pkEq (flat_rdPk (keyPtr (witA 4)) witMktKey (by decide))
      (flat_rdPk (dataPtr (witA 0) + InsPoolOff.market) witMktKey (by decide)))
    (flat_pkEq (flat_rdPk (keyPtr (witA 6)) witMintKey (by decide))
      (flat_rdPk (dataPtr (witA 0) + InsPoolOff.quoteMint) witMintKey (by decide)))
    (flat_pkEq (flat_rdPk (ownerPtr (witA 4)) concreteTypedWorld.progId (by decide))
      (flat_rdPk (keyPtr (witA 9)) concreteTypedWorld.progId (by decide)))
    (flat_rdU64 (witA 4 + ABI.accDataLenOffset) 464 (by decide))
    (flat_rdU32 (dataPtr (witA 4) + MktOff.magic) MAGIC_MARKET (by decide))
    hReqId (flat_rdU8 (dataPtr (witA 4) + MktOff.status) STATUS_ACTIVE (by decide))
    hNav (flat_pkEq (flat_rdPk (ownerPtr (witA 1)) witModId (by decide))
      (flat_rdPk witProgPtr witModId (by decide)))
    (flat_rdU64 (witA 1 + ABI.accDataLenOffset) 136 (by decide))
    (flat_rdU64 (witA 1 + ABI.accLamportsOffset) 1000 (by decide))
    (flat_rdU64 (dataPtr (witA 0) + InsPoolOff.totalShares) 500 (by decide))

theorem wit_depInitReceipt_ok :
    depInitReceipt (witA 1) (witA 0) (witA 2) witFlatInit = .ok () witFlatInit := by
  unfold depInitReceipt
  have hMg := flat_rdU32 (dataPtr (witA 1) + InsRecOff.magic) MAGIC_INS_RECPT (by decide)
  have hPkP := flat_pkEq (flat_rdPk (dataPtr (witA 1) + InsRecOff.pool) witInsPool (by decide))
    (flat_rdPk (keyPtr (witA 0)) witInsPool (by decide))
  have hPkO := flat_pkEq (flat_rdPk (dataPtr (witA 1) + InsRecOff.owner) witUserKey (by decide))
    (flat_rdPk (keyPtr (witA 2)) witUserKey (by decide))
  have hNe0 : (MAGIC_INS_RECPT == 0) = false := rfl
  simp only [Bind.bind, SolanaM.bind, loadU32, rawLoadU32, hMg, hNe0, Bool.false_eq_true, ↓reduceIte,
    hPkP, hPkO, SolanaM.require, beq_self_eq_true, SolanaM.pure]

theorem getClockSlot_gen {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    InsuranceModule.getClockSlot s =
      .ok s.slot (((((({ s with stackSp := STACK_MEM_HI - 40 }).writeU64 (STACK_MEM_HI - 40) s.slot).writeU64
        (STACK_MEM_HI - 40 + 8) s.epochStartTimestamp).writeU64
        (STACK_MEM_HI - 40 + 16) s.epoch).writeU64
        (STACK_MEM_HI - 40 + 24) s.leaderScheduleEpoch).writeU64
        (STACK_MEM_HI - 40 + 32) s.unixTimestamp) := by
  unfold InsuranceModule.getClockSlot stackAlloc rawStackAlloc sysGetClock loadU64 rawLoadU64
  have hAl : (((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 40 := rfl
  have hZ : (STACK_MEM_HI - 40 == 0) = false := by decide
  have hA : (decide ((STACK_MEM_HI - 40).toNat ≥ ACC_MEM_LO.toNat) ||
      ((STACK_MEM_HI - 40).toNat % 8 != 0)) = false := by decide
  simp only [Bind.bind, SolanaM.bind, hSp, hAl, hZ, hA, Bool.false_eq_true, ↓reduceIte,
    SolanaM.require, beq_self_eq_true, SolanaM.pure]
  rw [show (STACK_MEM_HI - 40 + 0 : Ptr) = STACK_MEM_HI - 40 by decide,
    SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    SvmState.readU64_writeU64_same]

end Percolator.Verify.TypedAuthenticPoolWitnessPre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessPre."
