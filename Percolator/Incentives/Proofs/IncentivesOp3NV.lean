import Percolator.Incentives.Proofs.IncentivesAdminNV
import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesCpiFwdHelpers

/-!
# Percolator.Incentives.Proofs.IncentivesOp3NV

Fast non-vacuity witness `Op3ClaimEpochNV`: opaque kernel evaluation of `claimPrefix`
(`op3_prefix_eval`), `CryptoPda.createProgramAddress_isValidPda` (`op3_auth_pda`),
symbolic `stage_mint_full` + `CpiInvokeAuto.of_wire_forward` + `mintTo_handler_succeeds`,
and universal `op3_claimEpoch_proved` for all 4 post-state readbacks and rejection.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private abbrev op3Ms (cfg pool chk owner mint destTok incAuth : Pubkey) : List TxAccMeta :=
  [⟨cfg, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨owner, false⟩,
   ⟨mint, true⟩, ⟨destTok, true⟩, ⟨incAuth, false⟩, ⟨splTokenProgId, false⟩]

private abbrev op3Req (c : Chain) (cfg pool chk owner mint destTok incAuth : Pubkey)
    (payout : UInt64) (bump : UInt8) : SignedMint.Request :=
  let specs := txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]
  ⟨accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 4,
   accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6,
   payout, TAG_INC_MINT, AccountView.keyPtr (accPtr ACC_MEM_LO specs 0), bump⟩

private theorem op3_prefix_eval :
    (match claimPrefix ACC_MEM_LO (serializeTx cOp3 msOp3 [incOwnerKey] ⟨#[3]⟩ incPid) with
      | .ok _ _ => true
      | .err _ _ => false) = true := by
  decide +kernel

private theorem op3_auth_pda :
    pdaDerive (pda3SeedsBytes TAG_INC_MINT incCfgKey incAuthBump) (pubkeyToBytes incPid) =
      pubkeyToBytes incAuthKey ∧ ConcreteIsOffCurvePda incAuthKey :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private theorem op3_prep_valid {c : Chain} {pid cfg pool chk owner mint destTok incAuth : Pubkey}
    {mid : SvmState} {q : SignedMint.Request} {b : Ptr}
    (hS1 : LocalTxSetup c (op3Ms cfg pool chk owner mint destTok incAuth) [owner] ⟨#[3]⟩ pid)
    (hMidWrites : WritesOnly (serializeTx c (op3Ms cfg pool chk owner mint destTok incAuth)
        [owner] ⟨#[3]⟩ pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) 2),
          ReceiptCheckpoint.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) 1),
          EpochPool.size)])
    (hPrepAbove : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (SignedMint.prepared q mid b).mem x = mid.mem x) :
    ValidSerializedInput (SignedMint.prepared q mid b) ACC_MEM_LO
      (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])
      (UInt64.ofNat (⟨#[3]⟩ : ByteArray).size) := by
  have hMidMem := mem_eq_of_data_writesOnly hS1 hMidWrites
    (DirtyKeys := fun k => k = pool ∨ k = chk)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨2, by simp [op3Ms], Or.inr rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide)
      · refine ⟨1, by simp [op3Ms], Or.inl rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide))
  refine validInput_of_hdr_kept hS1 ?_ ?_ ?_
  · intro x hx1 hx2
    refine (hPrepAbove x hx1).trans (hMidMem.1 x hx1 fun i hi hndi _ hIn => ?_)
    have hv0 := hS1.bounds.valid_input pid
    have hiS : i ≤ (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]).length := by
      rw [txAccSpecs_length]
      omega
    have hPtr := hv0.accPtr_toNat (k := i) hiS
    have hIn1 := hIn.1
    omega
  · intro j hj x hx1 hx2
    refine (hPrepAbove x ?_).trans
      (mid_hdr_eq_of_writes hS1 (by simp [op3Ms]) hMidWrites hj x hx1 hx2)
    have hI := serializeTx_slot_info c (op3Ms cfg pool chk owner mint destTok incAuth)
      [owner] ⟨#[3]⟩ pid hS1.bounds hj (nonDup_of_local hS1 hj)
    have h1 := hI.1
    omega
  · intro x hx1 hx2
    have hv0 := hS1.bounds.valid_input pid
    have hAft : (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]).length :=
      hv0.accPtr_toNat (k := (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
        [owner]).length) (Nat.le_refl _)
    have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
    refine (hPrepAbove x hAbv).trans (hMidMem.1 x hAbv fun i hi hndi _ hIn => ?_)
    have hiS : i < (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]).length := by
      rw [txAccSpecs_length]
      exact hi
    have hPtr := hv0.accPtr_toNat (k := i) (Nat.le_of_lt hiS)
    have hMono : accOffsetNat (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])
          (i + 1) ≤
        accOffsetNat (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])
          (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]).length :=
      accOffsetNat_mono (Nat.succ_le_of_lt hiS) (Nat.le_refl _)
    have hSucc := accOffsetNat_succ hiS
    have hI := serializeTx_slot_info c (op3Ms cfg pool chk owner mint destTok incAuth)
      [owner] ⟨#[3]⟩ pid hS1.bounds hi hndi
    have hSpec := txAccSpecs_nonDup_fields c (op3Ms cfg pool chk owner mint destTok incAuth)
      [owner] hi hndi
    have hStr : 88 + (c.acctOrEmpty
          ((op3Ms cfg pool chk owner mint destTok incAuth)[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤
        ((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner])[i]'hiS).stride.toNat := by
      have hndS : ((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
          [owner])[i]'hiS).isDup = false := hndi
      have hSlotV := hv0.slotsValid i hiS
      unfold ValidAccSlot at hSlotV
      rw [hndS] at hSlotV
      simp only [Bool.false_eq_true, ↓reduceIte] at hSlotV
      have hStrEq : ((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
          [owner])[i]'hiS).stride =
          (((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
            [owner])[i]'hiS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride
        simp [hndS]
      have hBnd := accStride_bounds ((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
        [owner])[i]'hiS).dataLen hSlotV.2.2.2.2.2.2.2.2
      rw [← hStrEq] at hBnd
      have hDL := hSpec.2.2.2.2.2.2
      have hSzLt := hI.2.1
      have hDNat : ((txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth)
            [owner])[i]'hiS).dataLen.toNat =
          (c.acctOrEmpty ((op3Ms cfg pool chk owner mint destTok incAuth)[i]'hi).key).data.size := by
        rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
    have hIn2 := hIn.2
    omega

private theorem op3_mint_admitted
    {c : Chain} {pid cfg pool chk owner mint destTok incAuth : Pubkey}
    {m0 d0 : ChainAcct} {mid u : SvmState} {payout : UInt64} {bump : UInt8}
    (hS1 : LocalTxSetup c (op3Ms cfg pool chk owner mint destTok incAuth) [owner] ⟨#[3]⟩ pid)
    (hm0 : c.accts mint = some m0) (hd0 : c.accts destTok = some d0)
    (hMintOwn : m0.owner = splTokenProgId) (hDestOwn : d0.owner = splTokenProgId)
    (hMintSz : m0.data.size = 82) (hDestSz : d0.data.size = 165)
    (hMintInit : byteArrayRead m0.data 45 = 1) (hDestInit : byteArrayRead d0.data 108 = 1)
    (hMintAuthOpt : byteArrayReadU32 m0.data 0 = 1)
    (hMintAuth : byteArrayReadPubkey m0.data 4 = incAuth)
    (hDestMint : byteArrayReadPubkey d0.data 0 = mint)
    (hSup0 : splMintSupply m0 = 0) (hBal0 : d0.splAmount = 0)
    (hRoom : StackRoom mid 369)
    (hMidCpi : mid.cpiHandler = defaultCpiHandler)
    (hMidPriv : mid.callerSlotPrivileges =
      (serializeTx c (op3Ms cfg pool chk owner mint destTok incAuth)
        [owner] ⟨#[3]⟩ pid).callerSlotPrivileges)
    (hMidTx : mid.txDataAllocated = 0)
    (hLinkedNil : u.linkedCalleeProgs = [])
    (hPrepTx : (SignedMint.prepared
      (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
      mid (mid.stackSp - 96)).txDataAllocated = mid.txDataAllocated)
    (hPrepAbove : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      (SignedMint.prepared (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        mid (mid.stackSp - 96)).mem x = mid.mem x)
    (hUAboveMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x)
    (hUSlotEq : ∀ (j : Nat) (hj : j < 8),
      ((op3Ms cfg pool chk owner mint destTok incAuth)[j]'hj).key ≠ pool ∧
      ((op3Ms cfg pool chk owner mint destTok incAuth)[j]'hj).key ≠ chk →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO
        (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) j)
        (c.acctOrEmpty ((op3Ms cfg pool chk owner mint destTok incAuth)[j]'hj).key).data.size x →
      u.mem x = (serializeTx c (op3Ms cfg pool chk owner mint destTok incAuth)
        [owner] ⟨#[3]⟩ pid).mem x)
    (hWire : CpiInvokeSpec
      (SignedMint.prepared (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        mid (mid.stackSp - 96)) u
      (SignedMint.layout (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        (mid.stackSp - 96)).call
      (op3Req c cfg pool chk owner mint destTok incAuth payout bump).token
      ⟨mid.stackSp - 96 - 272 + 256, 9⟩
      (SignedMint.layout (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        (mid.stackSp - 96)).entries
      (SignedMint.layout (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        (mid.stackSp - 96)).views)
    (hMetasPtr : ((SignedMint.layout (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
      (mid.stackSp - 96)).call.inv u).metasPtr = mid.stackSp - 96 - 272 + 40)
    (hBytes : memReadBytes u.mem ((SignedMint.layout
      (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
      (mid.stackSp - 96)).call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes payout)
    (hSigned : cpiSignedBySeeds u.mem u.callerProgramId
      (op3Req c cfg pool chk owner mint destTok incAuth payout bump).auth.keyPtr
      (mid.stackSp - 96 + 80) 1 = true) :
    CpiInvokeAuto.Admitted
      (SignedMint.prepared (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        mid (mid.stackSp - 96)) u
      (SignedMint.layout (op3Req c cfg pool chk owner mint destTok incAuth payout bump)
        (mid.stackSp - 96)).call := by
  intro _
  let ms := op3Ms cfg pool chk owner mint destTok incAuth
  let ix : ByteArray := ⟨#[3]⟩
  let s0 := serializeTx c ms [owner] ix pid
  let b := mid.stackSp - 96
  let q := op3Req c cfg pool chk owner mint destTok incAuth payout bump
  let L := SignedMint.layout q b
  have hlo := hRoom.1
  have hhi := hRoom.2
  have hlt := STACK_MEM_HI.toNat_lt
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hbNat : b.toNat = mid.stackSp.toNat - 96 := u64_sub_toNat_noWrap (by omega)
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hSub : (b - 272).toNat = b.toNat - 272 := u64_sub_toNat_noWrap (by omega)
  have hPrepSp := prepared_sp_and_handler q mid b (by omega)
  have hNd := hS1.keys
  simp only [op3Ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
  have hClean4 : mint ≠ pool ∧ mint ≠ chk := ⟨Ne.symm hNd.2.1.2.2.1, Ne.symm hNd.2.2.1.2.1⟩
  have hClean5 : destTok ≠ pool ∧ destTok ≠ chk :=
    ⟨Ne.symm hNd.2.1.2.2.2.1, Ne.symm hNd.2.2.1.2.2.1⟩
  have hClean6 : incAuth ≠ pool ∧ incAuth ≠ chk :=
    ⟨Ne.symm hNd.2.1.2.2.2.2.1, Ne.symm hNd.2.2.1.2.2.2.1⟩
  have hClean7 : splTokenProgId ≠ pool ∧ splTokenProgId ≠ chk :=
    ⟨Ne.symm hNd.2.1.2.2.2.2.2.1, Ne.symm hNd.2.2.1.2.2.2.2.1⟩
  have hSlotKeyU (j : Nat) (hj : j < 8)
      (hClean : (ms[j]'hj).key ≠ pool ∧ (ms[j]'hj).key ≠ chk) :
      readPubkey u (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j)) =
        (ms[j]'hj).key := by
    have hI := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
    have h1 := hI.1
    have h2 := hI.2.1
    have hkp := keyPtr_toNat_eq pid hS1.bounds hj (nonDup_of_local hS1 hj)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    dsimp only [ms] at h1 h2
    refine (readPubkey_eq_of_memEqRange (by
        rw [hkp]
        omega) fun x hx => ?_).trans hI.2.2.2.1
    unfold inSpan at hx
    rw [hkp] at hx
    exact hUSlotEq j hj hClean x ⟨by omega, by omega⟩
  have hK4 := hSlotKeyU 4 (by decide) hClean4
  have hK5 := hSlotKeyU 5 (by decide) hClean5
  have hK6 := hSlotKeyU 6 (by decide) hClean6
  have hK7 := hSlotKeyU 7 (by decide) hClean7
  simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hK4 hK5 hK6 hK7
  have hMNz : (L.call.inv u).metasLen = 3 := by
    have hL := congrArg List.length hWire.metas
    rw [decodeCpiMetas_length] at hL
    exact UInt64.toNat_inj.mp hL
  have hMPNz : (L.call.inv u).metasPtr ≠ 0 := fun hz => by
    have h0 := congrArg UInt64.toNat (hMetasPtr.symm.trans hz)
    have hAdd40 : (b - 272 + 40).toNat = (b - 272).toNat + 40 := u64_add_toNat_noWrap (by omega)
    change (b - 272 + 40).toNat = 0 at h0
    omega
  have hInfosPtrEq : L.call.infosPtr = b - 272 + 88 := rfl
  let mInfo := expectedCpiInfo (SignedMint.prepared q mid b) (b - 272 + 88) q.mint
  let dInfo := expectedCpiInfo (SignedMint.prepared q mid b) (b - 272 + 88 + 56) q.dest
  let aInfo := expectedCpiInfo (SignedMint.prepared q mid b) (b - 272 + 88 + 56 + 56) q.auth
  have hInfosEq : (L.call.inv u).infos = [mInfo, dInfo, aInfo] := by
    have h := hWire.infos
    rw [hInfosPtrEq] at h
    exact h
  have hMetasEq : decodeCpiMetas u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat =
      [⟨q.mint.keyPtr, true, false⟩, ⟨q.dest.keyPtr, true, false⟩, ⟨q.auth.keyPtr, false, true⟩] := by
    exact hWire.metas
  have hPairwise : (L.call.inv u).infos.Pairwise
      (fun a b => memEq32 u.mem a.keyPtr b.keyPtr = false) := by
    rw [hInfosEq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true]
    have hNe45 : memEq32 u.mem q.mint.keyPtr q.dest.keyPtr = false := by
      rw [Bool.eq_false_iff, ne_eq, memEq32_iff_readPubkey u, hK4, hK5]
      exact hNd.2.2.2.2.1.1
    have hNe46 : memEq32 u.mem q.mint.keyPtr q.auth.keyPtr = false := by
      rw [Bool.eq_false_iff, ne_eq, memEq32_iff_readPubkey u, hK4, hK6]
      exact hNd.2.2.2.2.1.2.1
    have hNe56 : memEq32 u.mem q.dest.keyPtr q.auth.keyPtr = false := by
      rw [Bool.eq_false_iff, ne_eq, memEq32_iff_readPubkey u, hK5, hK6]
      exact hNd.2.2.2.2.2.1.1
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun _ h => False.elim h⟩
    · rcases ha with rfl | rfl
      · exact hNe45
      · exact hNe46
    · subst ha
      exact hNe56
  have hRes : resolveDefaultCpiInfos u.mem (L.call.inv u) = some [mInfo, dInfo, aInfo] := by
    have hAl := resolveDefaultCpiInfos_aligned u.mem (L.call.inv u)
      (fun _ => hMPNz) (by
          rw [hMNz]
          decide) hPairwise
      (by
          rw [hMetasEq, hInfosEq]
          rfl)
      (fun k hk hm => by
        have hk3 : k < 3 := by
          rw [hInfosEq] at hk
          exact hk
        match k, hk3 with
        | 0, _ =>
          have h1 : (L.call.inv u).infos[0] = mInfo := by simp [hInfosEq]
          have h2 : (decodeCpiMetas u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat)[0] =
              ⟨q.mint.keyPtr, true, false⟩ := by simp [hMetasEq]
          rw [h1, h2]
          exact memEq32_self u.mem _
        | 1, _ =>
          have h1 : (L.call.inv u).infos[1] = dInfo := by simp [hInfosEq]
          have h2 : (decodeCpiMetas u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat)[1] =
              ⟨q.dest.keyPtr, true, false⟩ := by simp [hMetasEq]
          rw [h1, h2]
          exact memEq32_self u.mem _
        | 2, _ =>
          have h1 : (L.call.inv u).infos[2] = aInfo := by simp [hInfosEq]
          have h2 : (decodeCpiMetas u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat)[2] =
              ⟨q.auth.keyPtr, false, true⟩ := by simp [hMetasEq]
          rw [h1, h2]
          exact memEq32_self u.mem _)
    rw [hInfosEq] at hAl
    exact hAl
  have hI4 := serializeTx_slot_info c ms [owner] ix pid hS1.bounds (j := 4) (by simp [ms, op3Ms])
    (nonDup_of_local hS1 (j := 4) (by simp [op3Ms]))
  have hI5 := serializeTx_slot_info c ms [owner] ix pid hS1.bounds (j := 5) (by simp [ms, op3Ms])
    (nonDup_of_local hS1 (j := 5) (by simp [op3Ms]))
  have h1_4 := hI4.1
  have h2_4 := hI4.2.1
  have h1_5 := hI5.1
  have h2_5 := hI5.2.1
  dsimp only [ms] at h1_4 h2_4 h1_5 h2_5
  have hq4 : q.mint = accPtr ACC_MEM_LO (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) 4 := rfl
  have hq5 : q.dest = accPtr ACC_MEM_LO (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) 5 := rfl
  have hq6 : q.auth = accPtr ACC_MEM_LO (txAccSpecs c (op3Ms cfg pool chk owner mint destTok incAuth) [owner]) 6 := rfl
  have hdp4 := dataPtr_toNat_eq pid hS1.bounds (j := 4) (by simp [op3Ms])
    (nonDup_of_local hS1 (j := 4) (by simp [op3Ms]))
  have hdp5 := dataPtr_toNat_eq pid hS1.bounds (j := 5) (by simp [op3Ms])
    (nonDup_of_local hS1 (j := 5) (by simp [op3Ms]))
  rw [← hq4] at h1_4 h2_4 hdp4
  rw [← hq5] at h1_5 h2_5 hdp5
  have hMDP : mInfo.dataPtr = AccountView.dataPtr q.mint := rfl
  have hDDP : dInfo.dataPtr = AccountView.dataPtr q.dest := rfl
  have h80Off : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
  have h40Off : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
  have hMintLenU : mInfo.dataLen = 82 := by
    have h80 := u64_add_toNat_noWrap (a := q.mint) (b := ABI.accDataLenOffset) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLenEq : (SignedMint.prepared q mid b).readU64 (q.mint + ABI.accDataLenOffset) =
        s0.readU64 (q.mint + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
        exact (hPrepAbove x hAbv).trans ((hUAboveMid x hAbv).symm.trans
          (hUSlotEq 4 (by decide) hClean4 x ⟨by
              rw [← hq4]
              omega, by
              rw [← hq4]
              omega⟩))
    have hS0Len := slot_dataLen_toNat hS1 (j := 4) (by simp [op3Ms])
    simp only [op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hm0] at hS0Len
    exact UInt64.toNat_inj.mp ((congrArg UInt64.toNat hLenEq).trans (hS0Len.trans hMintSz))
  have hDestLenU : dInfo.dataLen = 165 := by
    have h80 := u64_add_toNat_noWrap (a := q.dest) (b := ABI.accDataLenOffset) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLenEq : (SignedMint.prepared q mid b).readU64 (q.dest + ABI.accDataLenOffset) =
        s0.readU64 (q.dest + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
        exact (hPrepAbove x hAbv).trans ((hUAboveMid x hAbv).symm.trans
          (hUSlotEq 5 (by decide) hClean5 x ⟨by
              rw [← hq5]
              omega, by
              rw [← hq5]
              omega⟩))
    have hS0Len := slot_dataLen_toNat hS1 (j := 5) (by simp [op3Ms])
    simp only [op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hd0] at hS0Len
    exact UInt64.toNat_inj.mp ((congrArg UInt64.toNat hLenEq).trans (hS0Len.trans hDestSz))
  have hIsTok : isSplTokenV1Inv u.mem (L.call.inv u) := by
    unfold isSplTokenV1Inv
    rw [hWire.programPtr]
    exact ⟨congrArg Pubkey.w0 hK7, congrArg Pubkey.w1 hK7,
      congrArg Pubkey.w2 hK7, congrArg Pubkey.w3 hK7⟩
  have hOp7 : u.mem (L.call.inv u).dataPtr = 7 := by
    have hB : u.mem (L.call.inv u).dataPtr :: memReadBytes u.mem ((L.call.inv u).dataPtr + 1) 8 =
        7 :: u64ToLeBytes payout := hBytes
    exact (List.cons.inj hB).1
  have hAmtU : memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = payout := by
    have hB : u.mem (L.call.inv u).dataPtr :: memReadBytes u.mem ((L.call.inv u).dataPtr + 1) 8 =
        7 :: u64ToLeBytes payout := hBytes
    rw [memReadBytes_8_eq_u64ToLeBytes] at hB
    exact u64ToLeBytes_injective (List.cons.inj hB).2
  have hWrt4 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.mint = true := by
    have h1 := SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [owner] ix pid
      hS1.bounds (hPriv := hPrepSp.2.2.trans hMidPriv) (j := 4) (by simp [ms, op3Ms])
      (nonDup_of_local hS1 (j := 4) (by simp [op3Ms]))
    rw [h1]
    simp [metaIsWritable, ms, op3Ms]
  have hWrt5 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.dest = true := by
    have h1 := SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [owner] ix pid
      hS1.bounds (hPriv := hPrepSp.2.2.trans hMidPriv) (j := 5) (by simp [ms, op3Ms])
      (nonDup_of_local hS1 (j := 5) (by simp [op3Ms]))
    rw [h1]
    simp [metaIsWritable, ms, op3Ms]
  have hW0 : cpiCalleeIsWritable u.mem (L.call.inv u) 0 mInfo = true := by
    unfold cpiCalleeIsWritable
    have hCP0 : (cpiCallerPrivileges (L.call.inv u).callerSlotPrivileges u.mem mInfo).2 = true := by
      have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi
        (s0 := SignedMint.prepared q mid b) (sPrep := u)
        (acc := q.mint) (info := mInfo) rfl rfl (by omega) (by omega)
        (fun x hx => hWire.above x (by
            rw [hPrepSp.1]
            omega))
      change (cpiCallerPrivileges u.callerSlotPrivileges u.mem mInfo).2 = true
      rw [hWire.privileges, hPin]
      exact hWrt4
    rw [hMetasEq]
    simp only [hCP0, Bool.not_true, hMNz, show ((3 : UInt64) == 0) = false by decide,
      beq_false_of_ne hMPNz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hK : mInfo.keyPtr = q.mint.keyPtr := rfl
    rw [hK]
    simp only [List.getElem?_cons_zero, List.any_cons, memEq32_self, Bool.true_and, Bool.true_or]
  have hW1 : cpiCalleeIsWritable u.mem (L.call.inv u) 1 dInfo = true := by
    unfold cpiCalleeIsWritable
    have hCP1 : (cpiCallerPrivileges (L.call.inv u).callerSlotPrivileges u.mem dInfo).2 = true := by
      have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi
        (s0 := SignedMint.prepared q mid b) (sPrep := u)
        (acc := q.dest) (info := dInfo) rfl rfl (by omega) (by omega)
        (fun x hx => hWire.above x (by
            rw [hPrepSp.1]
            omega))
      change (cpiCallerPrivileges u.callerSlotPrivileges u.mem dInfo).2 = true
      rw [hWire.privileges, hPin]
      exact hWrt5
    rw [hMetasEq]
    simp only [hCP1, Bool.not_true, hMNz, show ((3 : UInt64) == 0) = false by decide,
      beq_false_of_ne hMPNz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hK : dInfo.keyPtr = q.dest.keyPtr := rfl
    rw [hK]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons, memEq32_self,
      Bool.true_and, Bool.true_or, Bool.or_true]
  have hS2' : cpiCalleeIsSigner u.mem (L.call.inv u) 2 aInfo = true := by
    unfold cpiCalleeIsSigner
    rw [hMetasEq]
    simp only [hMNz, show ((3 : UInt64) == 0) = false by decide,
      beq_false_of_ne hMPNz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hK : aInfo.keyPtr = q.auth.keyPtr := rfl
    have hSigA : cpiSignedBySeeds u.mem (L.call.inv u).callerProgramId q.auth.keyPtr
        (L.call.inv u).seedsPtr (L.call.inv u).seedsLen = true := hSigned
    rw [hK, hSigA]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons, memEq32_self,
      Bool.true_and, Bool.or_true, Bool.true_or]
  have hMOwnU : memEq32 u.mem mInfo.ownerPtr (L.call.inv u).progKeyPtr = true := by
    rw [hWire.programPtr, memEq32_iff_readPubkey u]
    have hOp4 : (q.mint + ABI.accOwnerOffset).toNat = q.mint.toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h1 : readPubkey u (q.mint + ABI.accOwnerOffset) =
        readPubkey s0 (q.mint + ABI.accOwnerOffset) :=
      readPubkey_eq_of_memEqRange (by
          rw [hOp4]
          omega) fun x hx => by
        unfold inSpan at hx
        rw [hOp4] at hx
        exact hUSlotEq 4 (by decide) hClean4 x ⟨by
            rw [← hq4]
            omega, by
            rw [← hq4]
            omega⟩
    have hO4 := hI4.2.2.2.2.1
    simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hm0] at hO4
    exact (h1.trans (hO4.trans hMintOwn)).trans hK7.symm
  have hDOwnU : memEq32 u.mem dInfo.ownerPtr (L.call.inv u).progKeyPtr = true := by
    rw [hWire.programPtr, memEq32_iff_readPubkey u]
    have hOp5 : (q.dest + ABI.accOwnerOffset).toNat = q.dest.toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h1 : readPubkey u (q.dest + ABI.accOwnerOffset) =
        readPubkey s0 (q.dest + ABI.accOwnerOffset) :=
      readPubkey_eq_of_memEqRange (by
          rw [hOp5]
          omega) fun x hx => by
        unfold inSpan at hx
        rw [hOp5] at hx
        exact hUSlotEq 5 (by decide) hClean5 x ⟨by
            rw [← hq5]
            omega, by
            rw [← hq5]
            omega⟩
    have hO5 := hI5.2.2.2.2.1
    simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hd0] at hO5
    exact (h1.trans (hO5.trans hDestOwn)).trans hK7.symm
  have hMDataSz : (c.acctOrEmpty (ms[4]'(by simp [ms, op3Ms])).key).data.size = 82 := by
    simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hm0]
    exact hMintSz
  have hDDataSz : (c.acctOrEmpty (ms[5]'(by simp [ms, op3Ms])).key).data.size = 165 := by
    simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hd0]
    exact hDestSz
  dsimp only [ms] at hMDataSz hDDataSz
  rw [hMDataSz] at h2_4
  rw [hDDataSz] at h2_5
  have hBM4 := bytesMatch_pre hS1 (j := 4) (by simp [op3Ms])
  have hBM5 := bytesMatch_pre hS1 (j := 5) (by simp [op3Ms])
  simp only [op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hm0] at hBM4
  simp only [op3Ms, List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hd0] at hBM5
  have hMInitU : u.mem (mInfo.dataPtr + 45) = 1 := by
    rw [hMDP]
    have h45Off : (45 : UInt64).toNat = 45 := rfl
    have h45 : (AccountView.dataPtr q.mint + 45).toNat = q.mint.toNat + 88 + 45 := by
      rw [u64_add_toNat_noWrap (by omega), hdp4, h45Off]
    rw [hUSlotEq 4 (by decide) hClean4 (AccountView.dataPtr q.mint + 45)
      ⟨by
          rw [← hq4]
          omega, by
          rw [← hq4, hMDataSz]
          omega⟩]
    have hB := hBM4.r8 45 (by omega)
    rw [← hq4] at hB
    exact hB.symm.trans hMintInit
  have hDInitU : u.mem (dInfo.dataPtr + 108) = 1 := by
    rw [hDDP]
    have h108Off : (108 : UInt64).toNat = 108 := rfl
    have h108 : (AccountView.dataPtr q.dest + 108).toNat = q.dest.toNat + 88 + 108 := by
      rw [u64_add_toNat_noWrap (by omega), hdp5, h108Off]
    rw [hUSlotEq 5 (by decide) hClean5 (AccountView.dataPtr q.dest + 108)
      ⟨by
          rw [← hq5]
          omega, by
          rw [← hq5, hDDataSz]
          omega⟩]
    have hB := hBM5.r8 108 (by omega)
    rw [← hq5] at hB
    exact hB.symm.trans hDestInit
  have hMAuthOptU : memReadU32 u.mem mInfo.dataPtr = 1 := by
    rw [hMDP]
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hEq : u.readU32 (AccountView.dataPtr q.mint) = s0.readU32 (AccountView.dataPtr q.mint) :=
      readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hUSlotEq 4 (by decide) hClean4 x ⟨by
            rw [← hq4]
            omega, by
            rw [← hq4, hMDataSz]
            omega⟩
    have hR := hBM4.r32 0 (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, ← hq4] at hR
    exact (hEq.trans hR.symm).trans hMintAuthOpt
  have hMAuthU : memEq32 u.mem (mInfo.dataPtr + 4) aInfo.keyPtr = true := by
    rw [hMDP, memEq32_iff_readPubkey u]
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h4Off : (4 : UInt64).toNat = 4 := rfl
    have h4N : (AccountView.dataPtr q.mint + 4).toNat = q.mint.toNat + 88 + 4 := by
      rw [u64_add_toNat_noWrap (by omega), hdp4, h4Off]
    have hEq : readPubkey u (AccountView.dataPtr q.mint + 4) =
        readPubkey s0 (AccountView.dataPtr q.mint + 4) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hUSlotEq 4 (by decide) hClean4 x ⟨by
            rw [← hq4]
            omega, by
            rw [← hq4, hMDataSz]
            omega⟩
    have hPK := hBM4.rPk 4 (by omega)
    rw [← hq4] at hPK
    exact (hEq.trans (hPK.symm.trans hMintAuth)).trans hK6.symm
  have hDMintU : memEq32 u.mem dInfo.dataPtr mInfo.keyPtr = true := by
    rw [hDDP, memEq32_iff_readPubkey u]
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hEq : readPubkey u (AccountView.dataPtr q.dest) =
        readPubkey s0 (AccountView.dataPtr q.dest) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hUSlotEq 5 (by decide) hClean5 x ⟨by
            rw [← hq5]
            omega, by
            rw [← hq5, hDDataSz]
            omega⟩
    have hPK := hBM5.rPk 0 (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, ← hq5] at hPK
    exact (hEq.trans (hPK.symm.trans hDestMint)).trans hK4.symm
  have h36Off : (36 : UInt64).toNat = 36 := rfl
  have h64Off : (64 : UInt64).toNat = 64 := rfl
  have hM36N : (mInfo.dataPtr + 36).toNat = q.mint.toNat + 88 + 36 := by
    rw [hMDP, u64_add_toNat_noWrap (by omega), hdp4, h36Off]
  have hD64N : (dInfo.dataPtr + 64).toNat = q.dest.toNat + 88 + 64 := by
    rw [hDDP, u64_add_toNat_noWrap (by omega), hdp5, h64Off]
  have hSupU : u.readU64 (mInfo.dataPtr + 36) = 0 := by
    rw [hMDP]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq : u.readU64 (AccountView.dataPtr q.mint + 36) =
        s0.readU64 (AccountView.dataPtr q.mint + 36) :=
      readU64_eq_of_memEqRange (by
          rw [← hMDP]
          omega) fun x hx => by
        unfold inSpan at hx
        rw [← hMDP] at hx
        exact hUSlotEq 4 (by decide) hClean4 x ⟨by
            rw [← hq4]
            omega, by
            rw [← hq4, hMDataSz]
            omega⟩
    have hR := hBM4.r64 36 (by omega)
    rw [← hq4] at hR
    exact (hEq.trans hR.symm).trans hSup0
  have hBalU : u.readU64 (dInfo.dataPtr + 64) = 0 := by
    rw [hDDP]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq : u.readU64 (AccountView.dataPtr q.dest + 64) =
        s0.readU64 (AccountView.dataPtr q.dest + 64) :=
      readU64_eq_of_memEqRange (by
          rw [← hDDP]
          omega) fun x hx => by
        unfold inSpan at hx
        rw [← hDDP] at hx
        exact hUSlotEq 5 (by decide) hClean5 x ⟨by
            rw [← hq5]
            omega, by
            rw [← hq5, hDDataSz]
            omega⟩
    have hR := hBM5.r64 64 (by omega)
    rw [← hq5] at hR
    exact (hEq.trans hR.symm).trans hBal0
  have hDLen9 : (L.call.inv u).dataLen ≥ 9 := by
    have hL : (L.call.inv u).dataLen = 9 := hWire.dataLen
    rw [hL]
    decide
  have hCallOk := mintTo_handler_succeeds hIsTok hDLen9 hOp7 hRes
    hW0 hW1 hS2' hMOwnU hDOwnU hMintLenU hDestLenU hMInitU hMAuthOptU hMAuthU hDInitU hDMintU
    (by
      change (u.readU64 (mInfo.dataPtr + 36)).toNat + (memReadU64 u.mem ((L.call.inv u).dataPtr + 1)).toNat < _
      rw [hSupU, hAmtU]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hP := payout.toNat_lt
      omega)
    (by
      change (u.readU64 (dInfo.dataPtr + 64)).toNat + (memReadU64 u.mem ((L.call.inv u).dataPtr + 1)).toNat < _
      rw [hBalU, hAmtU]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hP := payout.toNat_lt
      omega)
  rw [hAmtU] at hCallOk
  let prop := SignedMint.update u mInfo dInfo payout
  have hPropStack : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x := by
    intro x hx
    unfold prop SignedMint.update
    have hNotD : ¬ inSpan (dInfo.dataPtr + 64) 8 x := fun hIn => by
      unfold inSpan at hIn
      omega
    have hNotM : ¬ inSpan (mInfo.dataPtr + 36) 8 x := fun hIn => by
      unfold inSpan at hIn
      omega
    let vM := memReadU64 u.mem (mInfo.dataPtr + 36) + payout
    let vD := memReadU64 u.mem (dInfo.dataPtr + 64) + payout
    exact (memWriteU64_outside _ (dInfo.dataPtr + 64) x vD (by omega) hNotD).trans
      (memWriteU64_outside u.mem (mInfo.dataPtr + 36) x vM (by omega) hNotM)
  have hDL : cpiDataLensValid u.mem prop (L.call.inv u)
      (cpiActiveInfos u.mem (L.call.inv u)) = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    have hIn : info ∈ (L.call.inv u).infos := cpiActiveInfos_mem hMem
    have hInfoField : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen :=
      decodeCpiInfos_dataLen u.mem L.call.infosLen.toNat L.call.infosPtr info hIn
    rw [hInfosEq] at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    have hB88 : (b - 272 + 88).toNat = (b - 272).toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hB144 : (b - 272 + 88 + 56).toNat = (b - 272).toNat + 88 + 56 := by
      rw [u64_add_toNat_noWrap (by omega), hB88, h56]
    have hB200 : (b - 272 + 88 + 56 + 56).toNat = (b - 272).toNat + 88 + 56 + 56 := by
      rw [u64_add_toNat_noWrap (by omega), hB144, h56]
    have hStackInfo : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
      rcases hIn with rfl | rfl | rfl
      · change (b - 272 + 88).toNat + 24 ≤ _
        omega
      · change (b - 272 + 88 + 56).toNat + 24 ≤ _
        omega
      · change (b - 272 + 88 + 56 + 56).toNat + 24 ≤ _
        omega
    have hLenEq : memReadU64 prop (info.infoPtr + 16) = memReadU64 u.mem (info.infoPtr + 16) := by
      have h16Off : (16 : UInt64).toNat = 16 := rfl
      have h16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
        u64_add_toNat_noWrap (by omega)
      refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropStack _ ?_
      have hK : (info.infoPtr + 16 + UInt64.ofNat k).toNat = info.infoPtr.toNat + 16 + k := by
        rw [u64_add_toNat_noWrap (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            omega),
          h16, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    have hDisj (j : Nat) (hj : j < 8) :
        memReadU64 prop (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j +
          ABI.accLamportsOffset + 8) =
        memReadU64 u.mem (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j +
          ABI.accLamportsOffset + 8) := by
      have hIj := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1j := hIj.1
      have h2j := hIj.2.1
      have h80Off : (80 : UInt64).toNat = 80 := rfl
      have h8Off : (8 : UInt64).toNat = 8 := rfl
      have hL8 : (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j +
          ABI.accLamportsOffset + 8).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j).toNat + 80 := by
        rw [u64_add_assoc, show (ABI.accLamportsOffset : UInt64) + 8 = 80 from rfl,
          u64_add_toNat_noWrap (by omega), h80Off]
      refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
        let x := accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j + ABI.accLamportsOffset + 8 +
          UInt64.ofNat k
        have hxNat : x.toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j).toNat + 80 + k := by
          dsimp only [x]
          rw [u64_add_toNat_noWrap (by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              omega),
            hL8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j)
            (c.acctOrEmpty (ms[j]'hj).key).data.size x :=
          ⟨by omega, by omega⟩
        have hNotM : ¬ inSpan (mInfo.dataPtr + 36) 8 x := fun hInM => by
          unfold inSpan at hInM
          by_cases hE4 : j = 4
          · subst hE4
            dsimp only [ms] at hxNat
            rw [← hq4] at hxNat
            omega
          · have hIn4 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 4)
                (c.acctOrEmpty (ms[4]'(by simp [ms, op3Ms])).key).data.size x := by
              dsimp only [ms]
              rw [← hq4]
              exact ⟨by omega, by omega⟩
            exact inSlotFull_disjoint_of_ne c ms [owner] ix pid hS1.bounds (i := 4) (j := j)
              (by simp [ms, op3Ms]) hj (Ne.symm hE4) (nonDup_of_local hS1 (j := 4) (by simp [op3Ms]))
              (nonDup_of_local hS1 hj) hInJ hIn4
        have hNotD : ¬ inSpan (dInfo.dataPtr + 64) 8 x := fun hInD => by
          unfold inSpan at hInD
          by_cases hE5 : j = 5
          · subst hE5
            dsimp only [ms] at hxNat
            rw [← hq5] at hxNat
            omega
          · have hIn5 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 5)
                (c.acctOrEmpty (ms[5]'(by simp [ms, op3Ms])).key).data.size x := by
              dsimp only [ms]
              rw [← hq5]
              exact ⟨by omega, by omega⟩
            exact inSlotFull_disjoint_of_ne c ms [owner] ix pid hS1.bounds (i := 5) (j := j)
              (by simp [ms, op3Ms]) hj (Ne.symm hE5) (nonDup_of_local hS1 (j := 5) (by simp [op3Ms]))
              (nonDup_of_local hS1 hj) hInJ hIn5
        unfold prop SignedMint.update
        let vM := memReadU64 u.mem (mInfo.dataPtr + 36) + payout
        let vD := memReadU64 u.mem (dInfo.dataPtr + 64) + payout
        exact (memWriteU64_outside _ (dInfo.dataPtr + 64) x vD (by omega) hNotD).trans
          (memWriteU64_outside u.mem (mInfo.dataPtr + 36) x vM (by omega) hNotM)
    have hOrig (j : Nat) (hj : j < 8) :
        memReadU64 u.mem (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j +
          ABI.accLamportsOffset + 8) =
        (SignedMint.prepared q mid b).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j + ABI.accDataLenOffset) := by
      have hIj := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1j := hIj.1
      have h2j := hIj.2.1
      rw [u64_add_assoc, show (ABI.accLamportsOffset : UInt64) + 8 = ABI.accDataLenOffset from rfl]
      have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j)
        (b := ABI.accDataLenOffset) (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
        exact hWire.above x (by
            rw [hPrepSp.1]
            omega)
    have hFinish (hOrigEq : memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen)
        (hPropEq : memReadU64 prop (info.lamportsPtr + 8) = memReadU64 u.mem (info.lamportsPtr + 8))
        (hLeMax : info.dataLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
        (if !cpiMetaAllowsWrite u.mem (L.call.inv u) info ||
            !memEq32 u.mem info.ownerPtr (L.call.inv u).progKeyPtr then true
         else
           let newInfoLen := memReadU64 prop (info.infoPtr + 16)
           let newSlotLen := memReadU64 prop (info.lamportsPtr + 8)
           (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8)) &&
           (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
           (newInfoLen == newSlotLen) &&
           (newInfoLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
           (newInfoLen ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
      split
      · rfl
      · dsimp only
        rw [hLenEq, hInfoField, hPropEq, hOrigEq]
        have hLe : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := UInt64.le_iff_toNat_le.mpr hLeMax
        have hInc : info.dataLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
          Nat.le_add_right _ _
        simp [hLe, hInc]
    rcases hIn with rfl | rfl | rfl
    · exact hFinish (hOrig 4 (by decide)) (hDisj 4 (by decide)) (by
        rw [hMintLenU]
        decide)
    · exact hFinish (hOrig 5 (by decide)) (hDisj 5 (by decide)) (by
        rw [hDestLenU]
        decide)
    · have hI6 := serializeTx_slot_info c ms [owner] ix pid hS1.bounds (j := 6) (by simp [ms, op3Ms])
        (nonDup_of_local hS1 (j := 6) (by simp [op3Ms]))
      have h1_6 := hI6.1
      have h2_6 := hI6.2.1
      dsimp only [ms] at h1_6 h2_6
      rw [← hq6] at h1_6 h2_6
      have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 := u64_add_toNat_noWrap (a := q.auth) (b := ABI.accDataLenOffset) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLen6 : (SignedMint.prepared q mid b).readU64 (q.auth + ABI.accDataLenOffset) =
          s0.readU64 (q.auth + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
          exact (hPrepAbove x hAbv).trans ((hUAboveMid x hAbv).symm.trans
            (hUSlotEq 6 (by decide) hClean6 x ⟨by
                rw [← hq6]
                omega, by
                rw [← hq6]
                omega⟩))
      have hS0Len6 := slot_dataLen_toNat hS1 (j := 6) (by simp [op3Ms])
      refine hFinish (hOrig 6 (by decide)) (hDisj 6 (by decide)) ?_
      change ((SignedMint.prepared q mid b).readU64 (q.auth + ABI.accDataLenOffset)).toNat ≤ _
      rw [hLen6, hS0Len6]
      have hMaxEq : MAX_ACCOUNT_DATA_LEN.toNat = MAX_PERMITTED_DATA_LENGTH := by decide
      rw [hMaxEq]
      exact hS1.sizes _ (by simp [op3Ms])
  have hBud := CpiMarshalForward.budget_of_stackPreserved hWire prop
    (by
        rw [hPrepSp.2.1, hMidCpi]
        exact hCallOk) hDL (by
        rw [hPrepTx, hMidTx]
        decide) hPropStack
  obtain ⟨prop', hDL', hCall', hUsed⟩ := hBud
  have hModeDirect : cpiModeOf u (L.call.inv u) = .direct := by
    unfold cpiModeOf
    simp [hLinkedNil]
  exact ⟨prop', hDL', hCall', (fun hMode => by
    dsimp only [L, q, b] at hModeDirect
    rw [hModeDirect] at hMode
    cases hMode), hUsed⟩

private theorem op3_nv_of_prefix
    {c : Chain} {pid cfg pool chk owner mint destTok incAuth : Pubkey}
    {p0 m0 d0 : ChainAcct}
    (hS1 : LocalTxSetup c (op3Ms cfg pool chk owner mint destTok incAuth) [owner] ⟨#[3]⟩ pid)
    (hS2 : LocalTxSetup c (op3Ms cfg pool chk owner mint destTok incAuth) [] ⟨#[3]⟩ pid)
    (hLive : IncLive c (op3Ms cfg pool chk owner mint destTok incAuth))
    (hp0 : c.accts pool = some p0) (hm0 : c.accts mint = some m0) (hd0 : c.accts destTok = some d0)
    (hPda : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg (cfgOf c cfg).pdaBump) (pubkeyToBytes pid) =
      pubkeyToBytes incAuth ∧ ConcreteIsOffCurvePda incAuth)
    (hMintOwn : m0.owner = splTokenProgId) (hDestOwn : d0.owner = splTokenProgId)
    (hMintSz : m0.data.size = 82) (hDestSz : d0.data.size = 165)
    (hMintInit : byteArrayRead m0.data 45 = 1) (hDestInit : byteArrayRead d0.data 108 = 1)
    (hMintAuthOpt : byteArrayReadU32 m0.data 0 = 1)
    (hMintAuth : byteArrayReadPubkey m0.data 4 = incAuth)
    (hDestMint : byteArrayReadPubkey d0.data 0 = mint)
    (hSup0 : splMintSupply m0 = 0) (hBal0 : d0.splAmount = 0)
    (hMintExec : m0.executable = false) (hDestExec : d0.executable = false)
    (hPayoutPos : 0 < (chkOf c chk).epochScore.toNat * (poolOf c pool).epochMintCap.toNat /
      (poolOf c pool).totalScore.toNat)
    (hPrefOk : (match claimPrefix ACC_MEM_LO
        (serializeTx c (op3Ms cfg pool chk owner mint destTok incAuth) [owner] ⟨#[3]⟩ pid) with
      | .ok _ _ => true
      | .err _ _ => false) = true) :
    Op3ClaimEpochNV := by
  let ms := op3Ms cfg pool chk owner mint destTok incAuth
  let ix : ByteArray := ⟨#[3]⟩
  let s0 := serializeTx c ms [owner] ix pid
  have hBad : incRejects c pid ms [] ix := by
    have hNo := op3_claimEpoch_proved.2 c pid ⟨cfg, false⟩ ⟨pool, true⟩ ⟨chk, true⟩ ⟨owner, false⟩
      ⟨mint, true⟩ ⟨destTok, true⟩ ⟨incAuth, false⟩ ⟨splTokenProgId, false⟩ [] [] ix
      defaultCpiHandler hS2 (by decide) (by decide) (Or.inl (by simp))
    refine rejects_of_incOk_false ?_
    cases h : incOk c pid ms [] ix with
    | false => rfl
    | true => exact False.elim (hNo h)
  change (match claimPrefix ACC_MEM_LO s0 with | .ok _ _ => true | .err _ _ => false) = true at hPrefOk
  cases hPre : claimPrefix ACC_MEM_LO s0 with
  | err _ _ => simp [hPre] at hPrefOk
  | ok args mid =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, payout, hp, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
      hArgsEq, hCfgLen, _, _, _, _, _, _, _, _, hMidCpi, hMidPriv,
      hMidSpHi, hMidSpLo, hMidWO⟩ := claimPrefix_extra (sp_ge 49 (by decide)) sp_le hPre
    obtain ⟨hMidCfg, hMidCP, hMidTx, _, hMidOrig, _⟩ :=
      claimPrefix_cfg (sp_ge 49 (by decide)) sp_le hPre
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds hS1.bounds hp
    have hA1 := nextCursor_eq_of_bounds hS1.bounds (j := 0) (by simp [op3Ms]) hc1
    have hA2 := nextCursor_eq_of_bounds hS1.bounds (j := 1) (by simp [op3Ms]) (hA1 ▸ hc2)
    have hA3 := nextCursor_eq_of_bounds hS1.bounds (j := 2) (by simp [op3Ms]) (hA2 ▸ hc3)
    have hA4 := nextCursor_eq_of_bounds hS1.bounds (j := 3) (by simp [op3Ms]) (hA3 ▸ hc4)
    have hA5 := nextCursor_eq_of_bounds hS1.bounds (j := 4) (by simp [op3Ms]) (hA4 ▸ hc5)
    have hA6 := nextCursor_eq_of_bounds hS1.bounds (j := 5) (by simp [op3Ms]) (hA5 ▸ hc6)
    have hA7 := nextCursor_eq_of_bounds hS1.bounds (j := 6) (by simp [op3Ms]) (hA6 ▸ hc7)
    subst hA1
    subst hA2
    subst hA3
    subst hA4
    subst hA5
    subst hA6
    subst hA7
    subst hArgsEq
    have hSpanPool := slot_spanValid hS1 (j := 1) (by simp [op3Ms]) (sz := EpochPool.size)
      (le_size_add_pad (by decide))
    have hSpanChk := slot_spanValid hS1 (j := 2) (by simp [op3Ms]) (sz := ReceiptCheckpoint.size)
      (le_size_add_pad (by decide))
    have hMidWrites := hMidWO hSpanChk hSpanPool
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hRoom : StackRoom mid 369 := by
      have hSpS0 : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hStackBig : 420 ≤ STACK_MEM_HI.toNat := by decide
      dsimp only [s0] at hSpS0
      exact ⟨by omega, hMidSpHi⟩
    let bump := (IncentiveConfig.read s0
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 0))).pdaBump
    let q := op3Req c cfg pool chk owner mint destTok incAuth payout bump
    have hSlotInAcc (j : Nat) (hj : j < 8) :
        WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j) 88 := by
      have hI := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1 := hI.1
      have h2 := hI.2.1
      exact ⟨by omega, by omega⟩
    have hInAcc : ∀ a ∈ SignedMint.views q, WireAuto.CpiBufAuto.inAccMem a 88 := by
      intro a ha
      simp only [SignedMint.views, q, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hSlotInAcc 4 (by decide)
      · exact hSlotInAcc 5 (by decide)
      · exact hSlotInAcc 6 (by decide)
    let b := mid.stackSp - 96
    let L := SignedMint.layout q b
    obtain ⟨u, wire, hSc, hCfgU, hTxU, _, hCPU, hPdaBufU, hFlagsU, hMetasPtr, hBytes, hStageEq⟩ :=
      stage_mint_full q mid hRoom hInAcc
    have hlo := hRoom.1
    have hhi := hRoom.2
    have hlt := STACK_MEM_HI.toNat_lt
    have h96 : (96 : UInt64).toNat = 96 := rfl
    have hbNat : b.toNat = mid.stackSp.toNat - 96 := u64_sub_toNat_noWrap (by omega)
    have h272 : (272 : UInt64).toNat = 272 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hSub : (b - 272).toNat = b.toNat - 272 := u64_sub_toNat_noWrap (by omega)
    have hPrepSp := prepared_sp_and_handler q mid b (by omega)
    have hPrepAbove : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        (SignedMint.prepared q mid b).mem x = mid.mem x := fun x hx =>
      prepared_mem_above q mid b (by omega) rfl (by omega) x (by omega)
    have hUAboveMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x hx =>
      (wire.above x (by
          rw [hPrepSp.1]
          omega)).trans (hPrepAbove x hx)
    have hMidMem := mem_eq_of_data_writesOnly hS1 hMidWrites
      (DirtyKeys := fun k => k = pool ∨ k = chk)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine ⟨2, by simp [op3Ms], Or.inr rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨1, by simp [op3Ms], Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hUSlotEq (j : Nat) (hj : j < 8)
        (hClean : (ms[j]'hj).key ≠ pool ∧ (ms[j]'hj).key ≠ chk) :
        ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j)
          (c.acctOrEmpty (ms[j]'hj).key).data.size x → u.mem x = s0.mem x := by
      intro x hx
      have hI := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1 := hI.1
      have h2 := hI.2.1
      have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by
        have hIn1 := hx.1
        omega
      refine (hUAboveMid x hAbv).trans (hMidMem.1 x hAbv fun i hi hndi hDi hIn => ?_)
      have hNe : i ≠ j := by
        intro hEq
        subst hEq
        rcases hDi with hP | hK
        · exact hClean.1 hP
        · exact hClean.2 hK
      exact inSlotFull_disjoint_of_ne c ms [owner] ix pid hS1.bounds hi hj hNe hndi
        (nonDup_of_local hS1 hj) hx hIn
    have hSlotKeyU (j : Nat) (hj : j < 8)
        (hClean : (ms[j]'hj).key ≠ pool ∧ (ms[j]'hj).key ≠ chk) :
        readPubkey u (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j)) =
          (ms[j]'hj).key := by
      have hI := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1 := hI.1
      have h2 := hI.2.1
      have hkp := keyPtr_toNat_eq pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      dsimp only [ms] at h1 h2
      refine (readPubkey_eq_of_memEqRange (by
          rw [hkp]
          omega) fun x hx => ?_).trans hI.2.2.2.1
      unfold inSpan at hx
      rw [hkp] at hx
      exact hUSlotEq j hj hClean x ⟨by
          dsimp only [ms]
          omega, by
          dsimp only [ms]
          omega⟩
    have hNd := hS1.keys
    simp only [op3Ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    have hClean0 : cfg ≠ pool ∧ cfg ≠ chk := ⟨hNd.1.1, hNd.1.2.1⟩
    have hClean4 : mint ≠ pool ∧ mint ≠ chk := ⟨Ne.symm hNd.2.1.2.2.1, Ne.symm hNd.2.2.1.2.1⟩
    have hClean5 : destTok ≠ pool ∧ destTok ≠ chk :=
      ⟨Ne.symm hNd.2.1.2.2.2.1, Ne.symm hNd.2.2.1.2.2.1⟩
    have hClean6 : incAuth ≠ pool ∧ incAuth ≠ chk :=
      ⟨Ne.symm hNd.2.1.2.2.2.2.1, Ne.symm hNd.2.2.1.2.2.2.1⟩
    have hBumpEq : bump = (cfgOf c cfg).pdaBump := by
      have hCfgSz : (c.acctOrEmpty cfg).data.size = 208 := by
        have h := slot_dataLen_toNat hS1 (j := 0) (by simp [op3Ms])
        rw [hCfgLen] at h
        exact h.symm
      exact congrArg IncentiveConfig.pdaBump
        ((bytesMatch_pre hS1 (j := 0) (by simp [op3Ms])).cfg hCfgSz).symm
    have hSigned : cpiSignedBySeeds u.mem u.callerProgramId q.auth.keyPtr (b + 80) 1 = true := by
      have hB80 : b + 24 + 56 = b + 80 := by
        rw [u64_add_assoc]
        rfl
      rw [← hB80]
      have hKey0 : readPubkey u q.seed = cfg := hSlotKeyU 0 (by decide) hClean0
      have hKey6 : readPubkey u q.auth.keyPtr = incAuth := hSlotKeyU 6 (by decide) hClean6
      have hI0 := serializeTx_slot_info c ms [owner] ix pid hS1.bounds (j := 0) (by simp [ms, op3Ms])
        (nonDup_of_local hS1 (j := 0) (by simp [op3Ms]))
      have h1_0 := hI0.1
      have hkp0 := keyPtr_toNat_eq pid hS1.bounds (j := 0) (by simp [op3Ms])
        (nonDup_of_local hS1 (j := 0) (by simp [op3Ms]))
      dsimp only [ms] at h1_0
      have hSeedNe : q.seed ≠ 0 := fun h => by
        have h0 := congrArg UInt64.toNat h
        change (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c (op3Ms cfg pool chk owner mint
          destTok incAuth) [owner]) 0)).toNat = 0 at h0
        have : 0 < ACC_MEM_LO.toNat := by decide
        omega
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have hB24 := u64_add_toNat_noWrap (a := b) (b := 24) (by omega)
      have hPL : u.callerProgramId.length = 32 := by
        rw [hCPU, hMidCP]
        change (pubkeyToBytes pid).length = 32
        unfold pubkeyToBytes
        simp only [List.length_append, u64ToLeBytes, List.length_cons, List.length_nil]
      refine pda3_signedBySeeds (by omega) (by omega) hSeedNe hPL hPdaBufU ?_ ?_
      · rw [hKey0, hKey6, hCPU, hMidCP]
        dsimp only [q]
        rw [hBumpEq]
        exact hPda.1
      · rw [hKey6]
        exact hPda.2
    have hSeedsValid : cpiSignerSeedsValid u.mem (L.call.inv u) = true :=
      cpiSignerSeedsValid_of_signedOne u.mem (L.call.inv u) q.auth.keyPtr rfl hSigned
    have hPrepSlotKey (j : Nat) (hj : j < 8)
        (hClean : (ms[j]'hj).key ≠ pool ∧ (ms[j]'hj).key ≠ chk) :
        accKey (SignedMint.prepared q mid b) (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j) =
          (ms[j]'hj).key := by
      have hI := serializeTx_slot_info c ms [owner] ix pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h1 := hI.1
      have h2 := hI.2.1
      have hkp := keyPtr_toNat_eq pid hS1.bounds hj (nonDup_of_local hS1 hj)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      dsimp only [ms] at h1 h2
      refine (readPubkey_eq_of_memEqRange (by
          rw [hkp]
          omega) fun x hx => ?_).trans hI.2.2.2.1
      unfold inSpan at hx
      rw [hkp] at hx
      have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
      exact (hPrepAbove x hAbv).trans ((hUAboveMid x hAbv).symm.trans
        (hUSlotEq j hj hClean x ⟨by
            dsimp only [ms]
            omega, by
            dsimp only [ms]
            omega⟩))
    have hViewsNodup : (L.views.map (accKey (SignedMint.prepared q mid b))).Nodup := by
      have hP4 := hPrepSlotKey 4 (by decide) hClean4
      have hP5 := hPrepSlotKey 5 (by decide) hClean5
      have hP6 := hPrepSlotKey 6 (by decide) hClean6
      simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hP4 hP5 hP6
      change [accKey (SignedMint.prepared q mid b) q.mint,
        accKey (SignedMint.prepared q mid b) q.dest,
        accKey (SignedMint.prepared q mid b) q.auth].Nodup
      rw [hP4, hP5, hP6]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨hNd.2.2.2.2.1.1, hNd.2.2.2.2.1.2.1⟩, hNd.2.2.2.2.2.1.1⟩
    have hAccWin : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hInAcc a ha)
    have hEntryWin : ∀ e ∈ L.entries, AccWindow e.1 := fun e he => by
      simp only [L, SignedMint.layout, metasFirstLayout, SignedMint.entries, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
      · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
      · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
    have hCallerSlot (j : Nat) (hj : j < 8) :
        CallerAccount (SignedMint.prepared q mid b) (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j) := by
      have hCA := LocalTxSetup.callerAccount hS1 ⟨j, hj⟩
      exact ⟨hCA.1, hCA.2.1, by
          rw [hPrepSp.2.2, hMidPriv]
          exact hCA.2.2⟩
    have hPrepValid := op3_prep_valid hS1 hMidWrites hPrepAbove
    have hConsistent (j : Nat) (hj : j < 8) (mustNonExec : Bool)
        (hNE : mustNonExec = true → (c.acctOrEmpty (ms[j]'hj).key).executable = false) :
        AgaveAuto.CallerSlotConsistent (SignedMint.prepared q mid b)
          (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) j) mustNonExec :=
      callerSlotConsistent_of_valid hS1 hPrepValid hMidOrig hj hNE
    have hWrt4 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.mint = true := by
      have h1 := SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [owner] ix pid
        hS1.bounds (hPriv := hPrepSp.2.2.trans hMidPriv) (j := 4) (by simp [ms, op3Ms])
        (nonDup_of_local hS1 (j := 4) (by simp [op3Ms]))
      rw [h1]
      simp [metaIsWritable, ms, op3Ms]
    have hWrt5 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.dest = true := by
      have h1 := SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [owner] ix pid
        hS1.bounds (hPriv := hPrepSp.2.2.trans hMidPriv) (j := 5) (by simp [ms, op3Ms])
        (nonDup_of_local hS1 (j := 5) (by simp [op3Ms]))
      rw [h1]
      simp [metaIsWritable, ms, op3Ms]
    have hBaseNone : u.cpiBaselineMem = none := hCfgU.1.trans hMidCfg.1
    have hLinkedNil : u.linkedCalleeProgs = [] := hCfgU.2.2.trans hMidCfg.2.2
    have hIxNz : L.call.ixPtr ≠ 0 := fun hz => by
      have h0 := congrArg UInt64.toNat hz
      change (b - 272).toNat = 0 at h0
      omega
    have hMetasNz : L.entries.length ≠ 0 → (L.call.inv u).metasPtr ≠ 0 := fun _ hz => by
      have h0 := congrArg UInt64.toNat (hMetasPtr.symm.trans hz)
      have hAdd40 : (b - 272 + 40).toNat = (b - 272).toNat + 40 := u64_add_toNat_noWrap (by omega)
      change (b - 272 + 40).toNat = 0 at h0
      omega
    have hInfosNz : L.views.length ≠ 0 → L.call.infosPtr ≠ 0 := fun _ hz => by
      have h0 := congrArg UInt64.toNat hz
      change (b - 272 + 88).toNat = 0 at h0
      have hAdd88 : (b - 272 + 88).toNat = (b - 272).toNat + 88 := u64_add_toNat_noWrap (by omega)
      omega
    have hCallee := op3_mint_admitted hS1 hm0 hd0 hMintOwn hDestOwn hMintSz hDestSz hMintInit
      hDestInit hMintAuthOpt hMintAuth hDestMint hSup0 hBal0 hRoom hMidCpi hMidPriv hMidTx
      hLinkedNil (hSc.txAlloc.symm.trans hTxU) hPrepAbove hUAboveMid hUSlotEq wire
      hMetasPtr hBytes hSigned
    have hMNz : (L.call.inv u).metasLen.toNat = L.entries.length := by
      have hL := congrArg List.length wire.metas
      rw [decodeCpiMetas_length] at hL
      exact hL
    have hFlagsInv : cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat =
        true := by
      rw [hMetasPtr, hMNz]
      exact hFlagsU
    obtain ⟨t, hSys, _⟩ := CpiMarshalForward.of_wire_forward (reserve := 272) (err := id) wire
      (by
          rw [hPrepSp.1]
          omega) hSc.sp hSc.slot hSc.txAlloc
      ⟨by
        rw [hPrepSp.1]
        change b.toNat - 272 ≤ (b - 272).toNat
        omega,
       by
        rw [hPrepSp.1]
        change (b - 272).toNat ≤ b.toNat
        omega⟩
      hIxNz hMetasNz hInfosNz hSeedsValid hFlagsInv (by simp [SignedMint.layout, metasFirstLayout,
        SignedMint.entries]) (by simp [SignedMint.layout, metasFirstLayout, SignedMint.views])
      hEntryWin hAccWin hViewsNodup
      (fun e he => by
        simp only [SignedMint.layout, metasFirstLayout, SignedMint.entries, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · refine ⟨q.mint, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
            hConsistent 4 (by decide) true (fun _ => by
              simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero,
                Chain.acctOrEmpty, hm0]
              exact hMintExec),
            fun _ => hWrt4, fun h => False.elim (h rfl)⟩
        · refine ⟨q.dest, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
            hConsistent 5 (by decide) true (fun _ => by
              simp only [ms, op3Ms, List.getElem_cons_succ, List.getElem_cons_zero,
                Chain.acctOrEmpty, hd0]
              exact hDestExec),
            fun _ => hWrt5, fun h => False.elim (h rfl)⟩
        · refine ⟨q.auth, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
            hConsistent 6 (by decide) false (fun h => by cases h),
            fun h => False.elim (h rfl), fun _ => Or.inr hSigned⟩)
      (fun h => by simp [hBaseNone] at h) hCallee
      (fun a ha => by
        simp only [SignedMint.layout, metasFirstLayout, SignedMint.views, q, op3Req,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hCallerSlot 4 (by decide)
        · exact hCallerSlot 5 (by decide)
        · exact hCallerSlot 6 (by decide))
    have hDisp : Percolator.IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () t := by
      have hOp : Percolator.IncentivesModule.dispatch ACC_MEM_LO s0 =
          handleClaimEpoch ACC_MEM_LO s0 :=
        dispatch_eq_of_opcode (op := 3)
          (opcodeInput_of_bounds (pid := pid) hS1.bounds 3 (by decide) (by decide))
      rw [hOp]
      have hEq : handleClaimEpoch ACC_MEM_LO s0 =
          (claimPrefix ACC_MEM_LO >>= fun a =>
            tokenMintToSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
              TAG_INC_MINT a.2.2.2.2.2.1 a.2.2.2.2.2.2) s0 := rfl
      rw [hEq, bind_ok hPre]
      exact hStageEq.trans hSys
    have hOk : incOk c pid ms [owner] ix = true := incOk_iff_ok.mpr ⟨t, hDisp⟩
    have hUni := op3_claimEpoch_proved.1 c pid ⟨cfg, false⟩ ⟨pool, true⟩ ⟨chk, true⟩ ⟨owner, false⟩
      ⟨mint, true⟩ ⟨destTok, true⟩ ⟨incAuth, false⟩ ⟨splTokenProgId, false⟩ [] [owner] ix
      hS1 hLive (by decide) (by decide) hOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hClaimed, hMintInc, hSupInc, hBalInc, _⟩ := hUni
    dsimp only at hClaimed hMintInc hSupInc hBalInc
    change (chkOf (runInc c pid ms [owner] ix) chk).hasClaimed = 1 at hClaimed
    change (poolOf (runInc c pid ms [owner] ix) pool).totalMinted.toNat = _ at hMintInc
    change (splMintSupply ((runInc c pid ms [owner] ix).acctOrEmpty mint)).toNat = _ at hSupInc
    change ((runInc c pid ms [owner] ix).acctOrEmpty destTok).splAmount.toNat = _ at hBalInc
    have hPoolPos : (EpochPool.readBytes p0.data).totalMinted.toNat <
        (poolOf (runInc c pid ms [owner] ix) pool).totalMinted.toNat := by
      have hEq0 : (poolOf c pool) = EpochPool.readBytes p0.data := by
        simp [poolOf, Chain.acctOrEmpty, hp0]
      have hPPos := hPayoutPos
      rw [hEq0] at hMintInc hPPos
      omega
    have hSupPos : (splMintSupply m0).toNat <
        (splMintSupply ((runInc c pid ms [owner] ix).acctOrEmpty mint)).toNat := by
      have hEq0 : c.acctOrEmpty mint = m0 := by simp [Chain.acctOrEmpty, hm0]
      rw [hEq0] at hSupInc
      omega
    have hBalPos : d0.splAmount.toNat <
        ((runInc c pid ms [owner] ix).acctOrEmpty destTok).splAmount.toNat := by
      have hEq0 : c.acctOrEmpty destTok = d0 := by simp [Chain.acctOrEmpty, hd0]
      rw [hEq0] at hBalInc
      omega
    cases hP' : (runInc c pid ms [owner] ix).accts pool with
    | none =>
      simp only [poolOf, Chain.acctOrEmpty, hP'] at hPoolPos
      have hZ : (EpochPool.readBytes ByteArray.empty).totalMinted.toNat = 0 := by decide
      omega
    | some p' =>
      cases hK' : (runInc c pid ms [owner] ix).accts chk with
      | none =>
        simp only [chkOf, Chain.acctOrEmpty, hK'] at hClaimed
        have hZ : (ReceiptCheckpoint.readBytes ByteArray.empty).hasClaimed = 0 := by decide
        rw [hZ] at hClaimed
        cases hClaimed
      | some k' =>
        cases hM' : (runInc c pid ms [owner] ix).accts mint with
        | none =>
          simp only [Chain.acctOrEmpty, hM'] at hSupPos
          have hZ : (splMintSupply ⟨mint, Pubkey.zero, 0, ByteArray.empty, false⟩).toNat = 0 := by
            change (byteArrayReadU64 ByteArray.empty 36).toNat = 0
            decide
          omega
        | some m' =>
          cases hD' : (runInc c pid ms [owner] ix).accts destTok with
          | none =>
            simp only [Chain.acctOrEmpty, hD'] at hBalPos
            have hZ : (ChainAcct.mk destTok Pubkey.zero 0 ByteArray.empty false).splAmount.toNat = 0 := by
              change (byteArrayReadU64 ByteArray.empty 64).toNat = 0
              decide
            omega
          | some d' =>
            simp only [poolOf, Chain.acctOrEmpty, hP'] at hPoolPos
            simp only [chkOf, Chain.acctOrEmpty, hK'] at hClaimed
            simp only [Chain.acctOrEmpty, hM'] at hSupPos
            simp only [Chain.acctOrEmpty, hD'] at hBalPos
            exact ⟨c, pid, cfg, pool, chk, owner, mint, destTok, incAuth, p0, m0, d0,
              p', k', m', d', hS1, hS2, hLive, hp0, hm0, hd0, hOk, hP', hK', hM', hD',
              hClaimed, hPoolPos, hSupPos, hBalPos, hBad⟩

theorem op3_nv_proved : Op3ClaimEpochNV :=
  op3_nv_of_prefix
    (c := cOp3) (pid := incPid) (cfg := incCfgKey) (pool := incPoolKey)
    (chk := incChkKey) (owner := incOwnerKey) (mint := incMintKey)
    (destTok := incDestTokKey) (incAuth := incAuthKey)
    (p0 := mkPoolAcct 0 500 1_000 0)
    (m0 := mkSplMintAcct 0)
    (d0 := mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0)
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (live_of_mkChain _ _ _ (by decide))
    rfl rfl rfl
    (by
      have hB : (cfgOf cOp3 incCfgKey).pdaBump = incAuthBump := by decide +kernel
      rw [hB]
      exact op3_auth_pda)
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
    op3_prefix_eval

end Percolator.Incentives.Proofs
