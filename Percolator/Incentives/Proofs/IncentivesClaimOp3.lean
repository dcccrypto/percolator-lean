import Percolator.Incentives.Proofs.IncentivesCpiFwdHelpers

/-!
# Percolator.Incentives.Proofs.IncentivesClaimOp3

Kernel-pure proof of `Op3ClaimEpoch` over real `Percolator.IncentivesModule.dispatch`:
- Pro-rata epoch payout within cap
- Exact SPL Token v1 `MintTo` supply + destination custody under `defaultCpiHandler`
- Unconditional non-target frame (`k ∉ {pool, chk, mint, destTok}`)
- Pre-CPI reject for arbitrary `cpiH : VerifyCpiHandler`
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.TokenCpiBridge
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

private theorem op3_mid_header_mem {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix pid)
    (hMidWrites : WritesOnly (serializeTx c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 2),
        ReceiptCheckpoint.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 1),
        EpochPool.size)])
    {j : Nat} (hj : j < (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest).length)
    (x : Ptr)
    (hx1 : (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) j).toNat ≤ x.toNat)
    (hx2 : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) j).toNat + 88) :
    mid.mem x = (serializeTx c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid).mem x := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat at hx1
  change x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 at hx2
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have h1 := hI.1
  have h2 := hI.2.1
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSpS := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
  refine hMidWrites x (by omega) (fun w hw hwx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hw with rfl | rfl
  · have hI2 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp))
    have hdp2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp)
      (nonDup_of_local S (j := 2) (by simp))
    have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
    dsimp only [inSpan] at hwx
    obtain ⟨ha, hb⟩ := hwx
    by_cases hEq2 : j = 2
    · subst hEq2
      dsimp only [ms] at hx1 hx2
      omega
    · have h1' := hI2.1
      have h2' := hI2.2.1
      dsimp only [ms] at h1' h2' h1 h2 hx1 hx2
      exact inSlotFull_disjoint_of_ne c _ sg ix pid S.bounds (i := 2) (by simp) hj
        (Ne.symm hEq2) (nonDup_of_local S (j := 2) (by simp)) (nonDup_of_local S hj)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp))
    have hdp1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp)
      (nonDup_of_local S (j := 1) (by simp))
    have h104 : EpochPool.size.toNat = 104 := rfl
    dsimp only [inSpan] at hwx
    obtain ⟨ha, hb⟩ := hwx
    by_cases hEq1 : j = 1
    · subst hEq1
      dsimp only [ms] at hx1 hx2
      omega
    · have h1' := hI1.1
      have h2' := hI1.2.1
      dsimp only [ms] at h1' h2' h1 h2 hx1 hx2
      exact inSlotFull_disjoint_of_ne c _ sg ix pid S.bounds (i := 1) (by simp) hj
        (Ne.symm hEq1) (nonDup_of_local S (j := 1) (by simp)) (nonDup_of_local S hj)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem op3_mint_cpi_effect {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid post : SvmState} {payout : UInt64} {bump : UInt8}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix pid)
    (hMidRoom : StackRoom mid 369)
    (hMidCpi : mid.cpiHandler = (serializeTx c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid).cpiHandler)
    (hMidPriv : mid.callerSlotPrivileges = (serializeTx c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid).callerSlotPrivileges)
    (hMidProgId : mid.callerProgramId = pubkeyToBytes pid)
    (hTokKey : accKey (serializeTx c
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid)
      (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 7) = splTokenProgId)
    (hMidWrites : WritesOnly (serializeTx c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg ix pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 2),
        ReceiptCheckpoint.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 1),
        EpochPool.size)])
    (hMint : tokenMintToSigned
      (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 7)
      (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 4)
      (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 6)
      payout TAG_INC_MINT
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
        (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 0))
      bump mid = .ok () post) :
    let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
    (c.acctOrEmpty mint.key).data.size = 82 ∧
    (c.acctOrEmpty destTok.key).data.size = 165 ∧
    metaIsWritable ms mint.key = true ∧
    metaIsWritable ms destTok.key = true ∧
    splMintAuthOpt (c.acctOrEmpty mint.key) = 1 ∧
    splMintAuth (c.acctOrEmpty mint.key) = incAuth.key ∧
    (incAuth.key ∉ sg →
      pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key bump) (pubkeyToBytes pid) =
        pubkeyToBytes incAuth.key ∧
      Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true) ∧
    (splMintSupply (c.acctOrEmpty mint.key)).toNat + payout.toNat < 2 ^ 64 ∧
    (c.acctOrEmpty destTok.key).splAmount.toNat + payout.toNat < 2 ^ 64 ∧
    post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36) =
      splMintSupply (c.acctOrEmpty mint.key) + payout ∧
    post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64) =
      (c.acctOrEmpty destTok.key).splAmount + payout ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64) 8 x →
      post.mem x = mid.mem x) := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  let q : SignedMint.Request :=
    ⟨accPtr ACC_MEM_LO (txAccSpecs c ms sg) 7, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4,
     accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6,
     payout, TAG_INC_MINT, AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0), bump⟩
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hInAcc : ∀ j (hj : j < ms.length),
      WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) 88 := by
    intro j hj
    have hBnd := (CpiSlotEffect.slot_bounds hv (txAccSpecs_length c ms sg ▸ hj)
      (nonDup_of_local S hj)).1
    have hBnd2 := hBnd.2
    exact ⟨hBnd.1, by omega⟩
  have hViewsMem : ∀ a ∈ SignedMint.views q, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [SignedMint.views, q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hInAcc 4 (by simp [ms])
    · exact hInAcc 5 (by simp [ms])
    · exact hInAcc 6 (by simp [ms])
  let b := mid.stackSp - 96
  let L := SignedMint.layout q b
  obtain ⟨u, wire, _, _, _, _, hUProgId, hPdaBuf, _, _, hBytes, hStageEq⟩ :=
    stage_mint_full (q := q) mid hMidRoom hViewsMem
  have hInvOk : SignedMint.invoke L.call u = .ok () post := by
    dsimp only [SignedMint.run, q] at hStageEq
    exact hStageEq.symm.trans hMint
  unfold SignedMint.invoke at hInvOk
  obtain ⟨rc, u1, hSys, hReq0⟩ := (bind_ok_iff ..).mp hInvOk
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq0
    split at hReq0
    · exact beq_iff_eq.mp (by assumption)
    · cases hReq0
  subst hRc0
  have hU1Eq : u1 = post := by
    unfold SolanaM.require at hReq0
    simp only [beq_self_eq_true, ↓reduceIte] at hReq0
    exact (SvmStep.ok.inj hReq0).2
  subst u1
  have hSigned := signedCall_of_run hSys
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hMidLo := hMidRoom.1
  have hMidHi := hMidRoom.2
  have hbNat : b.toNat = mid.stackSp.toNat - 96 := u64_sub_toNat_noWrap (by omega)
  have hPrepFit : b.toNat + 96 ≤ 2 ^ 64 := by
    have := mid.stackSp.toNat_lt
    omega
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPrepSH := prepared_sp_and_handler q mid b hPrepFit
  have hPrepSpHi : (SignedMint.prepared q mid b).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hPrepSH.1, hbNat]
    omega
  have hPrepAbove : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      (SignedMint.prepared q mid b).mem x = mid.mem x := fun x hx =>
    prepared_mem_above q mid b hPrepFit rfl (by omega) x (by omega)
  have hUMemAbove : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x hx =>
    (wire.above x (Nat.le_trans hPrepSpHi (by omega))).trans (hPrepAbove x hx)
  have hUHandler : u.cpiHandler = defaultCpiHandler := by
    rw [wire.handler, hPrepSH.2.1, hMidCpi]
    rfl
  have hUPriv : u.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges :=
    wire.privileges.trans (hPrepSH.2.2.trans hMidPriv)
  have hMidMem := mem_eq_of_data_writesOnly S hMidWrites
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨2, by simp, Or.inr rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide)
      · refine ⟨1, by simp, Or.inl rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide))
  have hMidSlotHdr : ∀ j (hj : j < ms.length),
      (SignedMint.prepared q mid b).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) := by
    intro j hj
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
    have h1 := hI.1
    have h2 := hI.2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 := by
      rw [MathAuto.toNat_add_eq (by omega), h80]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hPrepAbove x (by omega)).trans (hMidMem.2 j hj).2
  have hPrepKeyEq : ∀ j (hj : j < ms.length),
      accKey (SignedMint.prepared q mid b) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) =
        (ms[j]'hj).key := by
    intro j hj
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
    have h1 := hI.1
    have h2 := hI.2.1
    dsimp only [ms] at h1 h2
    have hkp := keyPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (by
      rw [hkp]
      omega) fun x hx => ?_).trans hI.2.2.2.1
    unfold inSpan at hx
    rw [hkp] at hx
    exact (hPrepAbove x (by omega)).trans (op3_mid_header_mem S hMidWrites hj x (by omega) (by omega))
  have hViewsUnique : (SignedMint.views q |>.map (accKey (SignedMint.prepared q mid b))).Nodup := by
    simp only [SignedMint.views, q, List.map_cons, List.map_nil,
      hPrepKeyEq 4 (by simp [ms]), hPrepKeyEq 5 (by simp [ms]), hPrepKeyEq 6 (by simp [ms])]
    have hNd := S.keys
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hNd.2.2.2.2.1.1, hNd.2.2.2.2.1.2.1⟩, hNd.2.2.2.2.2.1.1⟩
  have hOrd := CpiSlotEffect.ordered wire hPrepSpHi hViewsMem rfl hViewsUnique
  have hGeom : CpiSlotsGeom (expectedCpiInfosList (SignedMint.prepared q mid b) L.call.infosPtr
      (SignedMint.views q)) (SignedMint.views q) :=
    CpiSlotEffect.serialized_geometry hv
      (fun a ha => by
        simp only [SignedMint.views, q, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨4, by
            rw [txAccSpecs_length]
            simp [ms], nonDup_of_local S (j := 4) (by simp), rfl⟩
        · exact ⟨5, by
            rw [txAccSpecs_length]
            simp [ms], nonDup_of_local S (j := 5) (by simp), rfl⟩
        · exact ⟨6, by
            rw [txAccSpecs_length]
            simp [ms], nonDup_of_local S (j := 6) (by simp), rfl⟩)
      (fun a ha => by
        simp only [SignedMint.views, q, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hMidSlotHdr 4 (by simp [ms])
        · exact hMidSlotHdr 5 (by simp [ms])
        · exact hMidSlotHdr 6 (by simp [ms]))
      hViewsUnique wire.infosEnd
  let mInfo := expectedCpiInfo (SignedMint.prepared q mid b) L.call.infosPtr
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
  let dInfo := expectedCpiInfo (SignedMint.prepared q mid b) (L.call.infosPtr + 56)
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)
  let aInfo := expectedCpiInfo (SignedMint.prepared q mid b) (L.call.infosPtr + 56 + 56)
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6)
  have hInfosEq : expectedCpiInfosList (SignedMint.prepared q mid b) L.call.infosPtr
      (SignedMint.views q) = [mInfo, dInfo, aInfo] := rfl
  have hResCpi : resolveCpiInfos u.mem (L.call.inv u) = some [mInfo, dInfo, aInfo] :=
    hInfosEq ▸ hOrd.1
  have hSplInv : isSplTokenV1Inv u.mem (L.call.inv u) := by
    rw [isSplTokenV1Inv_iff_readPubkey, wire.programPtr]
    have hI7 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 7) (by simp [ms])
      (nonDup_of_local S (j := 7) (by simp))
    have h1 := hI7.1
    have h2 := hI7.2.1
    dsimp only [ms] at h1 h2
    have hkp7 := keyPtr_toNat_eq pid S.bounds (j := 7) (by simp)
      (nonDup_of_local S (j := 7) (by simp))
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (by
      rw [hkp7]
      omega) fun x hx => ?_).trans hTokKey
    unfold inSpan at hx
    rw [hkp7] at hx
    exact (hUMemAbove x (by omega)).trans (op3_mid_header_mem S hMidWrites (j := 7) (by simp)
      x (by omega) (by omega))
  have hDataLen9 : (L.call.inv u).dataLen = 9 := wire.dataLen
  have hBytes' : u.mem (L.call.inv u).dataPtr ::
      memReadBytes u.mem ((L.call.inv u).dataPtr + 1) 8 = 7 :: u64ToLeBytes payout := hBytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at hBytes'
  obtain ⟨hOp7, hAmtBytes⟩ := List.cons.inj hBytes'
  have hAmtEq : memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = payout :=
    u64ToLeBytes_injective hAmtBytes
  have hDefOk : defaultCpiHandler u.mem (L.call.inv u) = (0, proposal L.call u) := by
    have h := hSigned.success
    rwa [hUHandler] at h
  have hResDef : resolveDefaultCpiInfos u.mem (L.call.inv u) = some [mInfo, dInfo, aInfo] := by
    cases hCond : ((L.call.inv u).metasLen != 0 && (L.call.inv u).metasPtr == 0 ||
        decide ((L.call.inv u).metasLen > 255)) with
    | false =>
      rw [← resolveCpiInfos_eq_resolveDefaultCpiInfos _ _ hCond]
      exact hResCpi
    | true =>
      have hNone : resolveDefaultCpiInfos u.mem (L.call.inv u) = none := by
        unfold resolveDefaultCpiInfos
        simp [hCond]
      unfold defaultCpiHandler at hDefOk
      simp only [hNone] at hDefOk
      cases hDefOk
  have hChecks := splV1_mintTo_checks hSplInv (hDataLen9.symm ▸ UInt64.le_refl 9) hOp7 hResDef hDefOk
  have hAuthChecks := splV1_mintTo_auth_checks hSplInv (hDataLen9.symm ▸ UInt64.le_refl 9) hOp7 hResDef hDefOk
  have hIMint := serializeTx_slot_info c ms sg ix pid S.bounds (j := 4) (by simp [ms])
    (nonDup_of_local S (j := 4) (by simp))
  have hIDest := serializeTx_slot_info c ms sg ix pid S.bounds (j := 5) (by simp [ms])
    (nonDup_of_local S (j := 5) (by simp))
  have hdpMint := dataPtr_toNat_eq pid S.bounds (j := 4) (by simp)
    (nonDup_of_local S (j := 4) (by simp))
  have hdpDest := dataPtr_toNat_eq pid S.bounds (j := 5) (by simp)
    (nonDup_of_local S (j := 5) (by simp))
  have hMDataPtr : mInfo.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) := rfl
  have hDDataPtr : dInfo.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) := rfl
  have h36N : (36 : UInt64).toNat = 36 := rfl
  have h64N : (64 : UInt64).toNat = 64 := rfl
  have hPadN : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h1M := hIMint.1
  have h2M := hIMint.2.1
  have h1D := hIDest.1
  have h2D := hIDest.2.1
  dsimp only [ms] at h1M h2M h1D h2D hdpMint hdpDest
  have h36 : (mInfo.dataPtr + 36).toNat = mInfo.dataPtr.toNat + 36 :=
    MathAuto.toNat_add_eq (by
      rw [hMDataPtr]
      dsimp only [ms]
      omega)
  have h64 : (dInfo.dataPtr + 64).toNat = dInfo.dataPtr.toNat + 64 :=
    MathAuto.toNat_add_eq (by
      rw [hDDataPtr]
      dsimp only [ms]
      omega)
  have hMNW : (mInfo.dataPtr + 36).toNat + 8 ≤ 2 ^ 64 := by
    rw [h36, hMDataPtr]
    dsimp only [ms]
    omega
  have hDNW : (dInfo.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
    rw [h64, hDDataPtr]
    dsimp only [ms]
    omega
  have hDisjDM : spansDisjoint (dInfo.dataPtr + 64) 8 (mInfo.dataPtr + 36) 8 := by
    unfold spansDisjoint
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases slot_disjoint_ne S (i := 4) (j := 5) (by simp) (by simp) (by decide) with hlt | hgt
    · exact Or.inr (by
        rw [h36, h64, hMDataPtr, hDDataPtr]
        dsimp only [ms]
        omega)
    · exact Or.inl (by
        rw [h36, h64, hMDataPtr, hDDataPtr]
        dsimp only [ms]
        omega)
  obtain ⟨_, _, hSupNoOv, hBalNoOv, hSupProp, hBalProp, hPropFrame⟩ :=
    splV1_mintTo_handler_effect hSplInv (hDataLen9.symm ▸ UInt64.le_refl 9) hOp7 hResDef
      hMNW hDNW hDisjDM hDefOk
  rw [hAmtEq] at hSupNoOv hBalNoOv hSupProp hBalProp
  -- OwnedSlot readbacks on `mint` and `destTok`
  have hWireInfos : (L.call.inv u).infos = [mInfo, dInfo, aInfo] := wire.infos
  have hPassM : mInfo ∈ (L.call.inv u).infos := by
    rw [hWireInfos]
    exact List.mem_cons_self
  have hPassD : dInfo ∈ (L.call.inv u).infos := by
    rw [hWireInfos]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hOwnM := CpiSlotEffect.ownedSlot hSigned hResCpi (hInfosEq ▸ hGeom) (i := 0) (by simp)
    hPassM (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ hChecks.1) hChecks.2.2.1
  have hOwnD := CpiSlotEffect.ownedSlot hSigned hResCpi (hInfosEq ▸ hGeom) (i := 1) (by simp)
    hPassD (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ hChecks.2.1) hChecks.2.2.2.1
  have hPostSup := (hOwnM.word 36 (by
    simp only [List.getElem_cons_zero]
    have h82 : mInfo.dataLen = 82 := hChecks.2.2.2.2.1
    rw [h82]
    decide)).trans hSupProp
  have hPostBal := (hOwnD.word 64 (by
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    have h165 : dInfo.dataLen = 165 := hChecks.2.2.2.2.2
    rw [h165]
    decide)).trans hBalProp
  have hMintSz : (c.acctOrEmpty mint.key).data.size = 82 := by
    have h := slot_dataLen_toNat S (j := 4) (by simp)
    have hEq : mInfo.dataLen =
        (SignedMint.prepared q mid b).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4 + ABI.accDataLenOffset) := rfl
    rw [hMidSlotHdr 4 (by simp [ms])] at hEq
    rw [← hEq, hChecks.2.2.2.2.1] at h
    exact h.symm
  have hDestSz : (c.acctOrEmpty destTok.key).data.size = 165 := by
    have h := slot_dataLen_toNat S (j := 5) (by simp)
    have hEq : dInfo.dataLen =
        (SignedMint.prepared q mid b).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5 + ABI.accDataLenOffset) := rfl
    rw [hMidSlotHdr 5 (by simp [ms])] at hEq
    rw [← hEq, hChecks.2.2.2.2.2] at h
    exact h.symm
  -- Writability of `mint` and `destTok` via `accCallerWritable_iff_metaIsWritable`
  have hWrFromCpi : ∀ (j : Nat) (hj : j < ms.length) (k : Nat) (info : CpiAccountInfo),
      info.lamportsPtr = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset →
      info.keyPtr = AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) →
      cpiCalleeIsWritable u.mem (L.call.inv u) k info = true →
      metaIsWritable ms (ms[j]'hj).key = true := by
    intro j hj k info hLamP hKeyP hCW
    have hCallerWr : (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).2 = true := by
      unfold cpiCalleeIsWritable at hCW
      cases hW : (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).2 with
      | true => rfl
      | false =>
        change (if (!(cpiCallerPrivileges u.callerSlotPrivileges u.mem info).2 || _ || _) = true
          then false else _) = true at hCW
        simp [hW] at hCW
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
    have h1 := hI.1
    have h2 := hI.2.1
    have hEqPriv := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := u) (sPrep := u)
      hLamP hKeyP (by omega) (by omega) (fun _ _ => rfl)
    rw [hEqPriv] at hCallerWr
    exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hUPriv
      hj (nonDup_of_local S hj)).mp hCallerWr
  have hMintWrM := hWrFromCpi 4 (by simp [ms]) 0 mInfo rfl rfl hChecks.1
  have hDestWrM := hWrFromCpi 5 (by simp [ms]) 1 dInfo rfl rfl hChecks.2.1
  -- Pre-CPI `u.readU64` equals pre-chain `splMintSupply` / `splAmount`
  have hUSupPre : memReadU64 u.mem (mInfo.dataPtr + 36) = splMintSupply (c.acctOrEmpty mint.key) := by
    have h1 : memReadU64 u.mem (mInfo.dataPtr + 36) =
        (serializeTx c ms sg ix pid).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36) :=
      readU64_eq_of_memEqRange hMNW fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [h36, hMDataPtr] at hx
        dsimp only [ms] at hx
        exact (hUMemAbove x (by omega)).trans (hMidMem.1 x (by omega) (fun i hi hndi hDi hIn => by
          have hNe : i ≠ 4 := by
            intro hEq
            subst hEq
            have hNd := S.keys
            simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
            rcases hDi with hEqP | hEqK
            · exact hNd.2.1.2.2.1 hEqP.symm
            · exact hNd.2.2.1.2.1 hEqK.symm
          exact inSlotFull_disjoint_of_ne c _ sg ix pid S.bounds (i := 4) (by simp) hi hNe.symm
            (nonDup_of_local S (j := 4) (by simp)) hndi hIn ⟨by omega, by omega⟩))
    have h2 := slot_readU64_eq S (j := 4) (by simp) (off := 36) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    exact h1.trans h2
  have hUBalPre : memReadU64 u.mem (dInfo.dataPtr + 64) = (c.acctOrEmpty destTok.key).splAmount := by
    have h1 : memReadU64 u.mem (dInfo.dataPtr + 64) =
        (serializeTx c ms sg ix pid).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64) :=
      readU64_eq_of_memEqRange hDNW fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [h64, hDDataPtr] at hx
        dsimp only [ms] at hx
        exact (hUMemAbove x (by omega)).trans (hMidMem.1 x (by omega) (fun i hi hndi hDi hIn => by
          have hNe : i ≠ 5 := by
            intro hEq
            subst hEq
            have hNd := S.keys
            simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
            rcases hDi with hEqP | hEqK
            · exact hNd.2.1.2.2.2.1 hEqP.symm
            · exact hNd.2.2.1.2.2.1 hEqK.symm
          exact inSlotFull_disjoint_of_ne c _ sg ix pid S.bounds (i := 5) (by simp) hi hNe.symm
            (nonDup_of_local S (j := 5) (by simp)) hndi hIn ⟨by omega, by omega⟩))
    have h2 := slot_readU64_eq S (j := 5) (by simp) (off := 64) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    exact h1.trans h2
  rw [hUSupPre] at hSupNoOv hPostSup
  rw [hUBalPre] at hBalNoOv hPostBal
  have hMintDataKept : ∀ x : Ptr,
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)).toNat + 82 →
      u.mem x = (serializeTx c ms sg ix pid).mem x := fun x hx1 hx2 => by
    dsimp only [ms] at hx1 hx2
    exact (hUMemAbove x (by omega)).trans (hMidMem.1 x (by omega) (fun i hi hndi hDi hIn => by
      have hNe : i ≠ 4 := by
        intro hEq
        subst hEq
        have hNd := S.keys
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
        rcases hDi with hEqP | hEqK
        · exact hNd.2.1.2.2.1 hEqP.symm
        · exact hNd.2.2.1.2.1 hEqK.symm
      exact inSlotFull_disjoint_of_ne c _ sg ix pid S.bounds (i := 4) (by simp) hi hNe.symm
        (nonDup_of_local S (j := 4) (by simp)) hndi hIn ⟨by omega, by omega⟩))
  have hAuthOpt1 : splMintAuthOpt (c.acctOrEmpty mint.key) = 1 := by
    have h0 : memReadU32 u.mem mInfo.dataPtr =
        (serializeTx c ms sg ix pid).readU32
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 0) := by
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [u64_add_0]
      change u.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) = _
      refine readU32_eq_of_mem_eq_outside (W := fun y =>
          ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)) 4 y)
        (by
          dsimp only [ms]
          omega)
        (fun y hy => hMintDataKept y (by
          have := Classical.not_not.mp hy
          exact this.1) (by
          have := Classical.not_not.mp hy
          have := this.2
          omega))
        (fun y hin hnot => hnot hin)
    have h1 : (serializeTx c ms sg ix pid).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 0) =
        splMintAuthOpt (c.acctOrEmpty mint.key) := by
      have h := slot_readU32_eq S (j := 4) (by simp) (off := 0) (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    exact h1.symm.trans (h0.symm.trans hAuthChecks.2.1)
  have hIAuth := serializeTx_slot_info c ms sg ix pid S.bounds (j := 6) (by simp [ms])
    (nonDup_of_local S (j := 6) (by simp))
  have hkp6 := keyPtr_toNat_eq pid S.bounds (j := 6) (by simp)
    (nonDup_of_local S (j := 6) (by simp))
  have hAuthKeyU : readPubkey u aInfo.keyPtr = incAuth.key := by
    have h1 := hIAuth.1
    have h2 := hIAuth.2.1
    dsimp only [ms] at h1 h2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (by
      change (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6)).toNat + 32 ≤ 2 ^ 64
      rw [hkp6]
      omega) fun x hx => ?_).trans hIAuth.2.2.2.1
    unfold inSpan at hx
    change (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6)).toNat ≤ x.toNat ∧
      x.toNat < (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6)).toNat + 32 at hx
    rw [hkp6] at hx
    exact (hUMemAbove x (by omega)).trans (op3_mid_header_mem S hMidWrites (j := 6) (by simp)
      x (by omega) (by omega))
  have hMintAuthEq : splMintAuth (c.acctOrEmpty mint.key) = incAuth.key := by
    have hEqU : readPubkey u (mInfo.dataPtr + 4) = readPubkey u aInfo.keyPtr :=
      (memEq32_iff_readPubkey u (mInfo.dataPtr + 4) aInfo.keyPtr).mp hAuthChecks.2.2
    have h4N : (4 : UInt64).toNat = 4 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hM4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 4).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)).toNat + 4 :=
      MathAuto.toNat_add_eq (by
        dsimp only [ms]
        omega)
    have hPreEq : readPubkey u (mInfo.dataPtr + 4) =
        readPubkey (serializeTx c ms sg ix pid)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 4) :=
      readPubkey_eq_of_memEqRange (by
        rw [hMDataPtr, hM4]
        dsimp only [ms]
        omega) fun x hx => by
        unfold inSpan at hx
        rw [hMDataPtr, hM4] at hx
        dsimp only [ms] at hx
        exact hMintDataKept x (by
          dsimp only [ms]
          omega) (by
          dsimp only [ms]
          omega)
    have hSlot := slot_readPubkey_eq S (j := 4) (by simp) (off := 4) (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSlot
    exact hSlot.symm.trans (hPreEq.symm.trans (hEqU.trans hAuthKeyU))
  have hAuthPda : incAuth.key ∉ sg →
      pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key bump) (pubkeyToBytes pid) =
        pubkeyToBytes incAuth.key ∧
      Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true := by
    intro hNotSg
    have hCallerF : (cpiCallerPrivileges u.callerSlotPrivileges u.mem aInfo).1 = false := by
      have h1 := hIAuth.1
      have h2 := hIAuth.2.1
      dsimp only [ms] at h1 h2
      have hEqPriv := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := u) (sPrep := u)
        (info := aInfo) (acc := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6) rfl rfl (by omega) (by omega)
        (fun _ _ => rfl)
      rw [hEqPriv]
      cases hC : SplTokenSpecs.accCallerSigner u
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6) with
      | false => rfl
      | true =>
        have hIn := (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.bounds hUPriv
          (j := 6) (by simp [ms]) (nonDup_of_local S (j := 6) (by simp))).mp hC
        exact absurd hIn hNotSg
    have hSeedsTrue : cpiSignedBySeeds u.mem u.callerProgramId aInfo.keyPtr
        (L.call.inv u).seedsPtr (L.call.inv u).seedsLen = true := by
      have hCal := hAuthChecks.1
      unfold cpiCalleeIsSigner at hCal
      split at hCal
      · cases hCal
      · dsimp only at hCal
        split at hCal
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hCal
          rcases hCal.1.2 with hC | hS
          · change (cpiCallerPrivileges u.callerSlotPrivileges u.mem aInfo).1 = true at hC
            rw [hCallerF] at hC
            cases hC
          · exact hS
        · cases hCal
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp))
    have hkp0 := keyPtr_toNat_eq pid S.bounds (j := 0) (by simp)
      (nonDup_of_local S (j := 0) (by simp))
    have hCfgKeyU : readPubkey u (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) =
        cfg.key := by
      have h1 := hICfg.1
      have h2 := hICfg.2.1
      dsimp only [ms] at h1 h2
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine (readPubkey_eq_of_memEqRange (by
        rw [hkp0]
        omega) fun x hx => ?_).trans hICfg.2.2.2.1
      unfold inSpan at hx
      rw [hkp0] at hx
      exact (hUMemAbove x (by omega)).trans (op3_mid_header_mem S hMidWrites (j := 0) (by simp)
        x (by omega) (by omega))
    have hSeedNe : AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) ≠ 0 := fun h => by
      have h1 := hICfg.1
      have h0 := congrArg UInt64.toNat h
      rw [hkp0] at h0
      have hAccPos : 0 < ACC_MEM_LO.toNat := by decide
      dsimp only [ms] at h1
      change _ = 0 at h0
      omega
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have hb24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
    have hDec := pda3_decode_seedGroup (u := u) (sbuf := b + 24)
      (keySeedPtr := AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
      (tag := TAG_INC_MINT) (bump := bump) (by omega) (by omega) hSeedNe hPdaBuf
    have hSeedsPtrEq : (L.call.inv u).seedsPtr = b + 24 + 56 := by
      change b + 80 = b + 24 + 56
      rw [u64_add_assoc]
      rfl
    have hSeedsLenEq : (L.call.inv u).seedsLen = 1 := rfl
    rw [hSeedsPtrEq, hSeedsLenEq, hUProgId, hMidProgId] at hSeedsTrue
    have hSpec := cpiSignedBySeeds_len1_spec hDec.1 hDec.2 hSeedsTrue
    rw [hCfgKeyU, memReadBytes_32_eq_pubkeyToBytes, hAuthKeyU] at hSpec
    exact hSpec
  refine ⟨hMintSz, hDestSz, hMintWrM, hDestWrM, hAuthOpt1, hMintAuthEq, hAuthPda,
    hSupNoOv, hBalNoOv, hPostSup, hPostBal, ?_⟩
  intro x hxLo hNM hND
  rw [hSigned.writeback x, hPropFrame x hNM hND, ite_self]
  exact hUMemAbove x hxLo

theorem op3_claimEpoch_proved : Op3ClaimEpoch := by
  refine ⟨?_, ?_⟩
  · intro c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix ms S hLive hLen hTag hOk
    obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
    have hRun : handleClaimEpoch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 3) (opcodeInput_of_bounds S.bounds 3 (by omega) hTag)).symm.trans hDisp
    obtain ⟨args, mid, hPre, hMint⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, _, _, _, _, _, _, _, _, hpClm, hc1Clm, hc2Clm, hc3Clm, hPreClm, hClaimed⟩ :=
      incentives_claimEpoch_strictly_bounded ACC_MEM_LO (serializeTx c ms sg ix pid) post
        (sp_ge 49 (by decide)) sp_le hRun
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, payout, hpEx, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
      hArgsEq, hCfgLen, hPoolLen, hChkLen, hPoolWr, hChkWr, hTokKey, hCfgMint,
      hScorePos, hTotPos, hMidCpi, hMidPriv, hMidSpHi, hMidSpLo, hMidWO⟩ :=
      claimPrefix_extra (sp_ge 49 (by decide)) sp_le hPre
    obtain ⟨_, _, _, _, _, _, hpOwn, hc1Own, hc2Own, hCfgOwn0, hPoolOwn0, hChkOwn0⟩ :=
      claimPrefix_owners (sp_ge 49 (by decide)) sp_le hPre
    obtain ⟨_, hMidProgId0, _, _, _, _⟩ := claimPrefix_cfg (sp_ge 49 (by decide)) sp_le hPre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hpEx
    have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1
    have hK := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hP ▸ hc2)
    have hO := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hK ▸ hc3)
    have hM := nextCursor_eq_of_bounds S.bounds (j := 3) (by simp [ms]) (hO ▸ hc4)
    have hD := nextCursor_eq_of_bounds S.bounds (j := 4) (by simp [ms]) (hM ▸ hc5)
    have hA := nextCursor_eq_of_bounds S.bounds (j := 5) (by simp [ms]) (hD ▸ hc6)
    have hT := nextCursor_eq_of_bounds S.bounds (j := 6) (by simp [ms]) (hA ▸ hc7)
    subst hP
    subst hK
    subst hO
    subst hM
    subst hD
    subst hA
    subst hT
    obtain ⟨_, hCfgClm, _, _⟩ := parse_eq_of_bounds S.bounds hpClm
    subst hCfgClm
    have hP1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Clm
    have hK1 := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hP1 ▸ hc2Clm)
    have hO1 := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms]) (hK1 ▸ hc3Clm)
    subst hP1
    subst hK1
    subst hO1
    obtain ⟨_, hCfgOwn, _, hPidOwn⟩ := parse_eq_of_bounds S.bounds hpOwn
    subst hCfgOwn
    subst hPidOwn
    have hPOwn := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms]) hc1Own
    have hKOwn := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms]) (hPOwn ▸ hc2Own)
    subst hPOwn
    subst hKOwn
    have hClmEq := hPre.symm.trans hPreClm
    obtain ⟨hArgsClm, hMidClm⟩ := SvmStep.ok.inj hClmEq
    subst hMidClm
    rw [← hArgsClm, hArgsEq] at hClaimed
    dsimp only at hClaimed
    rw [hArgsEq] at hMint
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPoolLen] at h
      exact h.symm
    have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hChkLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPoolPre : EpochPool.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = poolOf c pool.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).pool hPoolSz).symm
    have hChkPre : ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = chkOf c chk.key :=
      ((bytesMatch_pre S (j := 2) (by simp [ms])).chk hChkSz).symm
    have hSpanPool := slot_spanValid S (j := 1) (by simp [ms]) (sz := EpochPool.size)
      (le_size_add_pad (by decide))
    have hSpanChk := slot_spanValid S (j := 2) (by simp [ms]) (sz := ReceiptCheckpoint.size)
      (le_size_add_pad (by decide))
    have hDisjKP := slot_data_disjoint S (i := 2) (j := 1) (by simp [ms]) (by simp [ms])
      (by decide) (sz1 := ReceiptCheckpoint.size) (sz2 := EpochPool.size)
      (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
    have hMidWrites := hMidWO hSpanChk hSpanPool
    have hMidPost := hClaimed.2.2.2.2.2.2.2.2.2.2.2.2 hSpanPool hSpanChk hDisjKP
    have hSpGe417 : 417 ≤ (serializeTx c ms sg ix pid).stackSp.toNat := sp_ge 417 (by decide)
    have hMidRoom : StackRoom mid 369 := ⟨by omega, hMidSpHi⟩
    have hMidProgId : mid.callerProgramId = pubkeyToBytes pid := hMidProgId0
    obtain ⟨hMintSz, hDestSz, hMintWrM, hDestWrM, hMintAuthOpt, hMintAuthEq, hAuthPda,
      hSupNoOv, hBalNoOv, hPostSup, hPostBal, hCpiFr⟩ :=
      op3_mint_cpi_effect S hMidRoom hMidCpi hMidPriv hMidProgId hTokKey hMidWrites hMint
    have hMidMem := mem_eq_of_data_writesOnly S hMidWrites
      (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine ⟨2, by simp [ms], Or.inr rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨1, by simp [ms], Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hIMint := serializeTx_slot_info c ms sg ix pid S.bounds (j := 4) (by simp [ms])
      (nonDup_of_local S (j := 4) (by simp [ms]))
    have hIDest := serializeTx_slot_info c ms sg ix pid S.bounds (j := 5) (by simp [ms])
      (nonDup_of_local S (j := 5) (by simp [ms]))
    have hdpMint := dataPtr_toNat_eq pid S.bounds (j := 4) (by simp [ms])
      (nonDup_of_local S (j := 4) (by simp [ms]))
    have hdpDest := dataPtr_toNat_eq pid S.bounds (j := 5) (by simp [ms])
      (nonDup_of_local S (j := 5) (by simp [ms]))
    have h36N : (36 : UInt64).toNat = 36 := rfl
    have h64N : (64 : UInt64).toNat = 64 := rfl
    have hPadN : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h2M := hIMint.2.1
    have h2D := hIDest.2.1
    have h36 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)).toNat + 36 :=
      MathAuto.toNat_add_eq (by omega)
    have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)).toNat + 64 :=
      MathAuto.toNat_add_eq (by omega)
    have hNotMintDestOfSlot : ∀ {j : Nat} (hj : j < ms.length) (x : Ptr),
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat →
        ((j ≠ 4 ∧ j ≠ 5 ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
            (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) ∨
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88) →
        post.mem x = mid.mem x := by
      intro j hj x hx1 hCase
      have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
      have h1 := hI.1
      have h2 := hI.2.1
      have h1M := hIMint.1
      have h1D := hIDest.1
      have h8 : (8 : UInt64).toNat = 8 := rfl
      refine hCpiFr x (by omega) ?_ ?_
      · intro hIn
        unfold inSpan at hIn
        rw [h36] at hIn
        rcases hCase with ⟨hne4, _, hx2⟩ | hx2
        · rcases slot_disjoint_ne S (i := j) (j := 4) hj (by simp [ms]) hne4 with hlt | hgt
          · omega
          · omega
        · by_cases hEq4 : j = 4
          · subst hEq4
            omega
          · rcases slot_disjoint_ne S (i := j) (j := 4) hj (by simp [ms]) hEq4 with hlt | hgt
            · omega
            · omega
      · intro hIn
        unfold inSpan at hIn
        rw [h64] at hIn
        rcases hCase with ⟨_, hne5, hx2⟩ | hx2
        · rcases slot_disjoint_ne S (i := j) (j := 5) hj (by simp [ms]) hne5 with hlt | hgt
          · omega
          · omega
        · by_cases hEq5 : j = 5
          · subst hEq5
            omega
          · rcases slot_disjoint_ne S (i := j) (j := 5) hj (by simp [ms]) hEq5 with hlt | hgt
            · omega
            · omega
    have hHdrPost : ∀ j (hj : j < ms.length),
        post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
          (serializeTx c ms sg ix pid).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ∧
        post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
          (serializeTx c ms sg ix pid).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) := by
      intro j hj
      have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
      have h2 := hI.2.1
      have hMidH := hMidMem.2 j hj
      have h8 : (8 : UInt64).toNat = 8 := rfl
      refine ⟨?_, ?_⟩
      · have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
          (b := ABI.accLamportsOffset) (by omega)
        refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH.1
        unfold inSpan at hx
        exact hNotMintDestOfSlot hj x (by omega) (Or.inr (by omega))
      · have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hP := MathAuto.toNat_add_eq (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
          (b := ABI.accDataLenOffset) (by omega)
        refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hMidH.2
        unfold inSpan at hx
        exact hNotMintDestOfSlot hj x (by omega) (Or.inr (by omega))
    have hPoolMidPost : EpochPool.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) =
        EpochPool.read mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) := by
      refine EpochPool.read_congr hSpanPool (fun x hx => ?_)
      obtain ⟨hx1, hx2⟩ := hx
      have hdp1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms])
        (nonDup_of_local S (j := 1) (by simp [ms]))
      have h104 : EpochPool.size.toNat = 104 := rfl
      exact hNotMintDestOfSlot (j := 1) (by simp [ms]) x (by omega)
        (Or.inl ⟨by decide, by decide, by omega⟩)
    have hChkMidPost : ReceiptCheckpoint.read post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) =
        ReceiptCheckpoint.read mid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) := by
      refine ReceiptCheckpoint.read_congr hSpanChk (fun x hx => ?_)
      obtain ⟨hx1, hx2⟩ := hx
      have hdp2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms])
        (nonDup_of_local S (j := 2) (by simp [ms]))
      have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
      exact hNotMintDestOfSlot (j := 2) (by simp [ms]) x (by omega)
        (Or.inl ⟨by decide, by decide, by omega⟩)
    have hAllFrame : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < ms.length),
          ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
          ((ms[i]'hi).key = pool.key ∨ (ms[i]'hi).key = chk.key ∨
           (ms[i]'hi).key = mint.key ∨ (ms[i]'hi).key = destTok.key) →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
              (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
        post.mem x = (serializeTx c ms sg ix pid).mem x := by
      intro x hxLo hOut
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hNotM : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4) + 36) 8 x := by
        intro hIn
        unfold inSpan at hIn
        exact hOut 4 (by simp [ms]) (nonDup_of_local S (j := 4) (by simp [ms]))
          (Or.inr (Or.inr (Or.inl rfl))) ⟨by omega, by omega⟩
      have hNotD : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5) + 64) 8 x := by
        intro hIn
        unfold inSpan at hIn
        exact hOut 5 (by simp [ms]) (nonDup_of_local S (j := 5) (by simp [ms]))
          (Or.inr (Or.inr (Or.inr rfl))) ⟨by omega, by omega⟩
      exact (hCpiFr x hxLo hNotM hNotD).trans (hMidMem.1 x hxLo (fun i hi hndi hDi =>
        hOut i hi hndi (by
          rcases hDi with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2))))
    have hPoolWrM := slot_writable_meta S (j := 1) (by simp [ms]) hPoolWr
    have hChkWrM := slot_writable_meta S (j := 2) (by simp [ms]) hChkWr
    have hPoolBM := bytesMatch_post_of_hdr_kept S hLive (j := 1) (by simp [ms]) hPoolWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hHdrPost 1 (by simp [ms])).1 (hHdrPost 1 (by simp [ms])).2
    have hChkBM := bytesMatch_post_of_hdr_kept S hLive (j := 2) (by simp [ms]) hChkWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hHdrPost 2 (by simp [ms])).1 (hHdrPost 2 (by simp [ms])).2
    have hMintBM := bytesMatch_post_of_hdr_kept S hLive (j := 4) (by simp [ms]) hMintWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hHdrPost 4 (by simp [ms])).1 (hHdrPost 4 (by simp [ms])).2
    have hDestBM := bytesMatch_post_of_hdr_kept S hLive (j := 5) (by simp [ms]) hDestWrM
      (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hHdrPost 5 (by simp [ms])).1 (hHdrPost 5 (by simp [ms])).2
    have hICfg := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by simp [ms])
      (nonDup_of_local S (j := 0) (by simp [ms]))
    have hIOwn := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
      (nonDup_of_local S (j := 3) (by simp [ms]))
    have hITok := serializeTx_slot_info c ms sg ix pid S.bounds (j := 7) (by simp [ms])
      (nonDup_of_local S (j := 7) (by simp [ms]))
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    have hPayoutEq : payout.toNat =
        (chkOf c chk.key).epochScore.toNat * (poolOf c pool.key).epochMintCap.toNat /
          (poolOf c pool.key).totalScore.toNat := by
      have h := hClaimed.2.2.2.2.2.2.2.2.1
      rwa [hPoolPre, hChkPre] at h
    rw [runInc_of_ok hDisp]
    have hOwnSg := (slot_signer_iff S (j := 3) (by simp [ms])).mp hClaimed.1
    have hChkOwn := hClaimed.2.1
    have hChkCfg := hClaimed.2.2.1
    have hPoolCfg := hClaimed.2.2.2.1
    have hLastEp := hClaimed.2.2.2.2.1
    have hTgtEq := hClaimed.2.2.2.2.2.1
    have hNotClm := hClaimed.2.2.2.2.2.2.1
    have hDue := hClaimed.2.2.2.2.2.2.2.1
    have hCapSum := hClaimed.2.2.2.2.2.2.2.2.2.1
    have hCapTerm := hClaimed.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hChkPre, hIOwn.2.2.2.1] at hChkOwn
    rw [hChkPre, hICfg.2.2.2.1] at hChkCfg
    rw [hPoolPre, hICfg.2.2.2.1] at hPoolCfg
    rw [hChkPre, hPoolPre] at hLastEp hTgtEq
    rw [hChkPre] at hNotClm hScorePos
    rw [hPoolPre] at hTotPos
    rw [hCfgPre, hPoolPre, hSlotEq] at hDue
    rw [hCfgPre, hPoolPre] at hCapTerm
    rw [hPoolPre, hPayoutEq] at hCapSum
    unfold accKey at hCfgMint hTokKey
    rw [hCfgPre, hIMint.2.2.2.1] at hCfgMint
    have hTokEq : tokProg.key = splTokenProgId := hITok.2.2.2.1.symm.trans hTokKey
    have hIPool := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by simp [ms])
      (nonDup_of_local S (j := 1) (by simp [ms]))
    have hIChk := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by simp [ms])
      (nonDup_of_local S (j := 2) (by simp [ms]))
    have hCfgOwner : (c.acctOrEmpty cfg.key).owner = pid := by
      rw [hICfg.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hCfgOwn0
      exact hCfgOwn0
    have hPoolOwner : (c.acctOrEmpty pool.key).owner = pid := by
      rw [hIPool.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hPoolOwn0
      exact hPoolOwn0
    have hChkOwner : (c.acctOrEmpty chk.key).owner = pid := by
      rw [hIChk.2.2.2.2.1, serializeTx_progId_eq c ms sg ix pid S.bounds] at hChkOwn0
      exact hChkOwn0
    rw [hCfgPre] at hAuthPda
    refine ⟨hOwnSg, hCfgOwner, hPoolOwner, hChkOwner, hChkOwn, hChkCfg, hPoolCfg, hTgtEq, hLastEp,
      hNotClm, hCfgMint.symm, hTokEq, hMintAuthOpt, hMintAuthEq, hAuthPda,
      hDue, hScorePos, hTotPos, hCapSum, hCapTerm, ?_, ?_, ?_, ?_, ?_⟩
    · have hChkPost := hChkBM.2.chk (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hChkBM ⊢
        omega)
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hChkPost
      change (ReceiptCheckpoint.readBytes ((commitTx c ms sg post).acctOrEmpty chk.key).data).hasClaimed = 1
      rw [hChkPost, hChkMidPost]
      exact hMidPost.1
    · have hPoolPost := hPoolBM.2.pool (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPoolBM ⊢
        omega)
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hPoolPost
      change (EpochPool.readBytes ((commitTx c ms sg post).acctOrEmpty pool.key).data).totalMinted.toNat = _
      rw [hPoolPost, hPoolMidPost, hMidPost.2, hPoolPre, hPayoutEq]
    · have hM36 := hMintBM.2.r64 36 (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hMintBM ⊢
        omega)
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hM36
      change (byteArrayReadU64 ((commitTx c ms sg post).acctOrEmpty mint.key).data 36).toNat = _
      rw [hM36, show UInt64.ofNat 36 = 36 from rfl, hPostSup, MathAuto.toNat_add_eq hSupNoOv, hPayoutEq]
    · have hD64 := hDestBM.2.r64 64 (by
        simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hDestBM ⊢
        omega)
      simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hD64
      change (byteArrayReadU64 ((commitTx c ms sg post).acctOrEmpty destTok.key).data 64).toNat = _
      rw [hD64, show UInt64.ofNat 64 = 64 from rfl, hPostBal, MathAuto.toNat_add_eq hBalNoOv, hPayoutEq]
    · intro k hkP hkK hkM hkD
      exact commitTx_frame_full S.bounds hLive
        (DirtyKeys := fun k => k = pool.key ∨ k = chk.key ∨ k = mint.key ∨ k = destTok.key)
        hAllFrame (fun h => by
          rcases h with h1 | h2 | h3 | h4
          · exact hkP h1
          · exact hkK h2
          · exact hkM h3
          · exact hkD h4)
  · intro c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix cpiH ms S hLen hTag
      c0 p0 k0 hBad
    apply not_succeeded_of_not_ok
    intro post hDisp
    have hRun : handleClaimEpoch ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
        .ok () post :=
      (dispatch_eq_of_opcode (op := 3)
        (opcodeInput_with_cpi S.bounds 3 (by omega) hTag (cpiH := cpiH))).symm.trans hDisp
    obtain ⟨args, mid, hPre, _⟩ := (bind_ok_iff ..).mp hRun
    have hLo49 : 49 ≤ ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat :=
      sp_ge (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid) 49 (by decide)
    have hHiS : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat ≤
        STACK_MEM_HI.toNat := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
    obtain ⟨_, _, _, _, _, _, _, _, _, hpClm, hc1Clm, hc2Clm, hc3Clm, hPreClm, hClaimed⟩ :=
      incentives_claimEpoch_strictly_bounded ACC_MEM_LO
        { serializeTx c ms sg ix pid with cpiHandler := cpiH } post hLo49 hHiS hRun
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpEx, hc1, hc2, _, _, _, _, _,
      _, hCfgLen, hPoolLen, hChkLen, _, _, _, _, hScorePos, _, _, _, _, _, _⟩ :=
      claimPrefix_extra hLo49 hHiS hPre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_with_cpi S.bounds hpEx
    have hP := nextCursor_eq_with_cpi S.bounds (j := 0) (by simp [ms]) hc1
    have hK := nextCursor_eq_with_cpi S.bounds (j := 1) (by simp [ms]) (hP ▸ hc2)
    subst hP
    subst hK
    obtain ⟨_, hCfgClm, _, _⟩ := parse_eq_with_cpi S.bounds hpClm
    subst hCfgClm
    have hP1 := nextCursor_eq_with_cpi S.bounds (j := 0) (by simp [ms]) hc1Clm
    have hK1 := nextCursor_eq_with_cpi S.bounds (j := 1) (by simp [ms]) (hP1 ▸ hc2Clm)
    have hO1 := nextCursor_eq_with_cpi S.bounds (j := 2) (by simp [ms]) (hK1 ▸ hc3Clm)
    subst hP1
    subst hK1
    subst hO1
    have hWithU64 : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        ({ s with cpiHandler := h }).readU64 p = s.readU64 p := fun _ _ _ => rfl
    have hWithU8 : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        ({ s with cpiHandler := h }).readU8 p = s.readU8 p := fun _ _ _ => rfl
    have hWithPk : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        readPubkey { s with cpiHandler := h } p = readPubkey s p := fun _ _ _ => rfl
    have hWithCfg : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        IncentiveConfig.read { s with cpiHandler := h } p = IncentiveConfig.read s p :=
      fun _ _ _ => rfl
    have hWithPool : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        EpochPool.read { s with cpiHandler := h } p = EpochPool.read s p := fun _ _ _ => rfl
    have hWithChk : ∀ (s : SvmState) (h : VerifyCpiHandler) (p : Ptr),
        ReceiptCheckpoint.read { s with cpiHandler := h } p = ReceiptCheckpoint.read s p :=
      fun _ _ _ => rfl
    have hWithSlot : ∀ (s : SvmState) (h : VerifyCpiHandler),
        ({ s with cpiHandler := h }).slot = s.slot := fun _ _ => rfl
    rw [hWithU64] at hCfgLen hPoolLen hChkLen
    have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
      have h := slot_dataLen_toNat S (j := 0) (by simp [ms])
      rw [hCfgLen] at h
      exact h.symm
    have hPoolSz : (c.acctOrEmpty pool.key).data.size = 104 := by
      have h := slot_dataLen_toNat S (j := 1) (by simp [ms])
      rw [hPoolLen] at h
      exact h.symm
    have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms])
      rw [hChkLen] at h
      exact h.symm
    have hCfgPre : IncentiveConfig.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) = cfgOf c cfg.key :=
      ((bytesMatch_pre S (j := 0) (by simp [ms])).cfg hCfgSz).symm
    have hPoolPre : EpochPool.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) = poolOf c pool.key :=
      ((bytesMatch_pre S (j := 1) (by simp [ms])).pool hPoolSz).symm
    have hChkPre : ReceiptCheckpoint.read (serializeTx c ms sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)) = chkOf c chk.key :=
      ((bytesMatch_pre S (j := 2) (by simp [ms])).chk hChkSz).symm
    have hIOwn := serializeTx_slot_info c ms sg ix pid S.bounds (j := 3) (by simp [ms])
      (nonDup_of_local S (j := 3) (by simp [ms]))
    have hSlotEq : (serializeTx c ms sg ix pid).slot = c.slot := rfl
    rcases hBad with hNoSg | hOwnNe | hClmNe | hScZero | hEarly
    · have hSg := hClaimed.1
      rw [hWithU8] at hSg
      exact hNoSg ((slot_signer_iff S (j := 3) (by simp [ms])).mp hSg)
    · have h := hClaimed.2.1
      rw [hWithChk, hWithPk, hChkPre, hIOwn.2.2.2.1] at h
      exact hOwnNe h
    · have h := hClaimed.2.2.2.2.2.2.1
      rw [hWithChk, hChkPre] at h
      exact hClmNe h
    · rw [hWithChk, hChkPre, hScZero] at hScorePos
      exact absurd hScorePos (by decide)
    · have h := hClaimed.2.2.2.2.2.2.2.1
      rw [hWithCfg, hWithPool, hWithSlot, hCfgPre, hPoolPre, hSlotEq] at h
      exact Nat.not_le.mpr hEarly h

end Percolator.Incentives.Proofs
