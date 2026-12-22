import Percolator.Reward.Proofs.RewardCrossNVSetup
import Percolator.Reward.Proofs.RewardCrossClaimFwd
import LeanSVM.Verify.CalleeTransfer
import LeanSVM.Verify.SplExitAuto

/-!
# Percolator.Reward.Proofs.RewardCrossNVCore

Concrete Core Op 21 (`ClaimReward`) 2-level linked CPI execution step on `crossChain`:
under `coreLinkedCpiRuntime rewPid abiVaultPid` (`depthCpiFullHandler` -> `Percolator.Core.dispatch`
-> `defaultCpiHandler`), returns the marshaled callee execution `t`, `data_commit` checks, and
`depth_success`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreDebitFwd (subtract)

theorem cross_ixTag : byteArrayRead (claimRewardIx 40_000) 0 = IxOp.claimReward := by
  decide +kernel

theorem cross_ixAmt : byteArrayReadU64 (claimRewardIx 40_000) 1 = 40_000 := by
  decide +kernel

theorem cross_dex_dec : byteArrayRead crossDex0.data Dex.decimalsOff.toNat = 6 := by
  decide +kernel

theorem cross_dex_bump : byteArrayRead crossDex0.data Dex.vaultBumpOff.toNat = 255 := by
  decide +kernel

private theorem cross_splFacts_exec :
    SplTransferFacts crossDv0 { crossMint0 with executable := true } crossQv0
      abiWMintKey abiVaultKey 40_000 6 := by
  constructor
  all_goals decide +kernel

/-! ### 2-Level Linked CPI Core Execution (`RewardModule -> Core -> SPL Token v1`) -/

private theorem cross_keys_nodup :
    ([abiDexKey, abiWMktKey, rewAuthKey, abiWMintKey, abiVaultKey, rewQuoteVaultKey,
      splTokenProgId] : List Pubkey).Nodup := by
  decide +kernel

private theorem cross_resolve_meta_props {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {i0 i1 i2 i3 i4 i5 i6 : CpiAccountInfo}
    (hInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6])
    (hMLen : inv.metasLen = 7)
    (hM0 : memReadU64 mem inv.metasPtr = i0.keyPtr ∧
      mem (inv.metasPtr + 8) = 1 ∧ mem (inv.metasPtr + 9) = 0)
    (hM1 : memReadU64 mem (inv.metasPtr + 16) = i1.keyPtr ∧
      mem (inv.metasPtr + 24) = 1 ∧ mem (inv.metasPtr + 25) = 0)
    (hM2 : memReadU64 mem (inv.metasPtr + 32) = i2.keyPtr ∧
      mem (inv.metasPtr + 40) = 0 ∧ mem (inv.metasPtr + 41) = 1)
    (hM3 : memReadU64 mem (inv.metasPtr + 48) = i3.keyPtr ∧
      mem (inv.metasPtr + 56) = 0 ∧ mem (inv.metasPtr + 57) = 0)
    (hM4 : memReadU64 mem (inv.metasPtr + 64) = i4.keyPtr ∧
      mem (inv.metasPtr + 72) = 1 ∧ mem (inv.metasPtr + 73) = 0)
    (hM5 : memReadU64 mem (inv.metasPtr + 80) = i5.keyPtr ∧
      mem (inv.metasPtr + 88) = 1 ∧ mem (inv.metasPtr + 89) = 0)
    (hM6 : memReadU64 mem (inv.metasPtr + 96) = i6.keyPtr ∧
      mem (inv.metasPtr + 104) = 0 ∧ mem (inv.metasPtr + 105) = 0)
    (hK0 : memReadPubkey mem i0.keyPtr = abiDexKey)
    (hK1 : memReadPubkey mem i1.keyPtr = abiWMktKey)
    (hK2 : memReadPubkey mem i2.keyPtr = rewAuthKey)
    (hK3 : memReadPubkey mem i3.keyPtr = abiWMintKey)
    (hK4 : memReadPubkey mem i4.keyPtr = abiVaultKey)
    (hK5 : memReadPubkey mem i5.keyPtr = rewQuoteVaultKey)
    (hK6 : memReadPubkey mem i6.keyPtr = splTokenProgId) :
    let res := [i0, i1, i2, i3, i4, i5, i6]
    resolveCpiInfos mem inv = some res ∧
    (res.map (cpiInfoKey mem)).Nodup ∧
    cpiMetaAllowsWrite mem inv i2 = false ∧
    cpiMetaAllowsWrite mem inv i3 = false ∧
    cpiMetaAllowsWrite mem inv i6 = false := by
  have hNd : ([i0, i1, i2, i3, i4, i5, i6].map (cpiInfoKey mem)).Nodup := by
    simp only [List.map_cons, List.map_nil, cpiInfoKey, hK0, hK1, hK2, hK3, hK4, hK5, hK6]
    exact cross_keys_nodup
  have hDec : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat =
      [⟨i0.keyPtr, true, false⟩, ⟨i1.keyPtr, true, false⟩, ⟨i2.keyPtr, false, true⟩,
       ⟨i3.keyPtr, false, false⟩, ⟨i4.keyPtr, true, false⟩, ⟨i5.keyPtr, true, false⟩,
       ⟨i6.keyPtr, false, false⟩] := by
    rw [hMLen]
    change decodeCpiMetas mem inv.metasPtr 7 = _
    simp only [decodeCpiMetas, UInt64.add_assoc, show (16 : UInt64) + 8 = 24 from rfl,
      show (16 : UInt64) + 9 = 25 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 9 = 41 from rfl,
      show (32 : UInt64) + 16 = 48 from rfl, show (48 : UInt64) + 8 = 56 from rfl,
      show (48 : UInt64) + 9 = 57 from rfl, show (48 : UInt64) + 16 = 64 from rfl,
      show (64 : UInt64) + 8 = 72 from rfl, show (64 : UInt64) + 9 = 73 from rfl,
      show (64 : UInt64) + 16 = 80 from rfl, show (80 : UInt64) + 8 = 88 from rfl,
      show (80 : UInt64) + 9 = 89 from rfl, show (80 : UInt64) + 16 = 96 from rfl,
      show (96 : UInt64) + 8 = 104 from rfl, show (96 : UInt64) + 9 = 105 from rfl,
      hM0.1, hM0.2.1, hM0.2.2, hM1.1, hM1.2.1, hM1.2.2, hM2.1, hM2.2.1, hM2.2.2,
      hM3.1, hM3.2.1, hM3.2.2, hM4.1, hM4.2.1, hM4.2.2, hM5.1, hM5.2.1, hM5.2.2,
      hM6.1, hM6.2.1, hM6.2.2]
    rfl
  have hRes : resolveCpiInfos mem inv = some [i0, i1, i2, i3, i4, i5, i6] := by
    unfold resolveCpiInfos cpiInfoPool
    rw [hDec, hInfos]
    apply resolve_append
    exact cpi_resolveKeys_positional_of_nodup (cpiInfoKey mem) [i0, i1, i2, i3, i4, i5, i6] hNd
  have hMemEq (p q : UInt64) : memEq32 mem p q = (memReadPubkey mem p == memReadPubkey mem q) := by
    apply Bool.eq_iff_iff.mpr
    have h1 := memEq32_iff_readPubkey { SvmState.empty with mem := mem } p q
    exact h1.trans beq_iff_eq.symm
  have hWrFalse (info : CpiAccountInfo) (k : Pubkey) (hK : memReadPubkey mem info.keyPtr = k)
      (hNo : ((k == abiDexKey) || ((k == abiWMktKey) || ((k == abiVaultKey) || (k == rewQuoteVaultKey)))) = false) :
      cpiMetaAllowsWrite mem inv info = false := by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    · rw [hDec]
      simp only [List.any_cons, List.any_nil, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
        hMemEq, hK, hK0, hK1, hK4, hK5]
      exact hNo
  refine ⟨hRes, hNd, hWrFalse i2 rewAuthKey hK2 (by decide +kernel),
    hWrFalse i3 abiWMintKey hK3 (by decide +kernel),
    hWrFalse i6 splTokenProgId hK6 (by decide +kernel)⟩

private theorem callee_accountImage {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {innerCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    {s : SvmState} {resolved : List CpiAccountInfo}
    (hMar : marshalCpiCalleeStateWith abiVaultPid mem inv innerCpi linked ret = some s)
    (hRes : resolveCpiInfos mem inv = some resolved)
    (_hNd : (resolved.map (cpiInfoKey mem)).Nodup)
    (layout : CalleeEntry s (cpiCalleeAccSpecs mem inv) inv.dataLen)
    {j : Nat} (hj : j < resolved.length) {acct : ChainAcct}
    (hOwn : memReadPubkey mem (resolved[j]'hj).ownerPtr = acct.owner)
    (hSz : (resolved[j]'hj).dataLen.toNat = acct.data.size)
    (hExec : acct.executable = false →
      mem ((resolved[j]'hj).keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0)
    (hBytes : ∀ k < acct.data.size,
      mem ((resolved[j]'hj).dataPtr + UInt64.ofNat k) = byteArrayRead acct.data k) :
    AccountImage s (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) acct := by
  have hj' : j < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hj
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hFull := layout.full j hj'
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[j]'hj' = cpiCalleeAccSpec mem inv (resolved[j]'hj) := by
    simp only [hSpecOf] at hFull ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hj hFull
  have hVal := layout.valid.slotsValid j hj'
  unfold ValidAccSlot at hVal
  rw [hFull] at hVal
  simp only [Bool.false_eq_true, ↓reduceIte] at hVal
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hVal.2.2.2.2.2.1.trans (by
      rw [hSpecEq]
      exact hOwn)
  · rw [hVal.2.2.2.2.2.2.2.1, hSpecEq]
    exact hSz
  · intro hE
    have hEx := hVal.2.2.2.1
    change s.mem _ = _ at hEx
    rw [hEx, hSpecEq]
    unfold cpiCalleeAccSpec
    dsimp only
    split
    · rw [hExec hE]
      rfl
    · rfl
  · intro k hk
    have hB := marshalCpiCalleeState_data_byte hMar hRes hj hFull (hSz.symm ▸ hk)
    exact (hBytes k hk).symm.trans hB.symm

private theorem callee_readU32_at_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray} {off : UInt64}
    (hFit : off.toNat + 4 ≤ ba.size) (hP : p.toNat + ba.size < 2 ^ 64)
    (hBytes : ∀ k < ba.size, byteArrayRead ba k = s.mem (p + UInt64.ofNat k)) :
    s.readU32 (p + off) = byteArrayReadU32 ba off.toNat := by
  have hO := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  have hB (k : Nat) (hk : k < 4) :
      s.mem (p + off + UInt64.ofNat k) = byteArrayRead ba (off.toNat + k) := by
    have hEq : p + off + UInt64.ofNat k = p + UInt64.ofNat (off.toNat + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), hO, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hEq]
    exact (hBytes (off.toNat + k) (by omega)).symm
  unfold SvmState.readU32 byteArrayReadU32
  have h0 : s.mem (p + off) = byteArrayRead ba off.toNat := by
    simpa only [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero, Nat.add_zero] using hB 0 (by decide)
  have h1 : s.mem (p + off + 1) = byteArrayRead ba (off.toNat + 1) := hB 1 (by decide)
  have h2 : s.mem (p + off + 2) = byteArrayRead ba (off.toNat + 2) := hB 2 (by decide)
  have h3 : s.mem (p + off + 3) = byteArrayRead ba (off.toNat + 3) := hB 3 (by decide)
  rw [h0, h1, h2, h3]

private theorem callee_readU32_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray}
    (hFit : 4 ≤ ba.size) (hP : p.toNat + ba.size < 2 ^ 64)
    (hBytes : ∀ k < ba.size, byteArrayRead ba k = s.mem (p + UInt64.ofNat k)) :
    s.readU32 p = byteArrayReadU32 ba 0 := by
  simpa only [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl] using
    callee_readU32_at_of_bytes (off := 0) hFit hP hBytes

private theorem callee_readU64_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray} {off : UInt64}
    (hFit : off.toNat + 8 ≤ ba.size) (hP : p.toNat + ba.size < 2 ^ 64)
    (hBytes : ∀ k < ba.size, byteArrayRead ba k = s.mem (p + UInt64.ofNat k)) :
    s.readU64 (p + off) = byteArrayReadU64 ba off.toNat := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hO4 := u64_add_toNat_noWrap (a := off) (b := 4) (by omega)
  have hLo := callee_readU32_at_of_bytes (off := off) (by omega) hP hBytes
  have hHi := callee_readU32_at_of_bytes (off := off + 4) (by omega) hP hBytes
  rw [hO4] at hHi
  unfold SvmState.readU64 byteArrayReadU64
  rw [hLo, UInt64.add_assoc, hHi]
  rfl

private theorem callee_readPubkey_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray} {off : UInt64}
    (hFit : off.toNat + 32 ≤ ba.size) (hP : p.toNat + ba.size < 2 ^ 64)
    (hBytes : ∀ k < ba.size, byteArrayRead ba k = s.mem (p + UInt64.ofNat k)) :
    readPubkey s (p + off) = byteArrayReadPubkey ba off.toNat := by
  have hW (k : UInt64) (hk : k.toNat + 8 ≤ 32) :
      s.readU64 (p + off + k) = byteArrayReadU64 ba (off.toNat + k.toNat) := by
    have hO := u64_add_toNat_noWrap (a := off) (b := k) (by omega)
    rw [UInt64.add_assoc, callee_readU64_of_bytes (off := off + k) (by omega) hP hBytes, hO]
  unfold readPubkey byteArrayReadPubkey
  have h0 := hW 0 (by decide)
  simp only [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h0
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  rfl

/-- Core 2-level linked CPI execution step on `crossChain`: resolves the 7 CPI accounts, marshals
    `sCallee`, steps real `Percolator.Core.dispatch` Op 21 -> `defaultCpiHandler` SPL Token v1,
    and proves `depth_success` + `data_commit`. -/
theorem cross_coreClaimRewardCpi_step {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {i0 i1 i2 i3 i4 i5 i6 : CpiAccountInfo} {views : List AccountView}
    (hReent : isIndirectReentrancy inv [rewPid] abiVaultPid = false)
    (hProg : memReadPubkey mem inv.progKeyPtr = abiVaultPid)
    (hDLen : inv.dataLen = 9)
    (_hDPtr : inv.dataPtr.toNat + 9 ≤ 2 ^ 64)
    (hOp : mem inv.dataPtr = IxOp.claimReward)
    (hAmt : memReadU64 mem (inv.dataPtr + 1) = 40_000)
    (hPriv : cpiPrivilegesValid mem inv = true)
    (hInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6])
    (hGeom : CpiSlotsGeom [i0, i1, i2, i3, i4, i5, i6] views)
    (hMetaLen : ∀ info ∈ inv.infos,
      memReadU64 mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hEx4 : mem (i4.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0)
    (hEx5 : mem (i5.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0)
    (hW0 : cpiMetaAllowsWrite mem inv i0 = true)
    (hW1 : cpiMetaAllowsWrite mem inv i1 = true)
    (hW4 : cpiMetaAllowsWrite mem inv i4 = true)
    (hW5 : cpiMetaAllowsWrite mem inv i5 = true)
    (hS2 : cpiMetaAllowsSign mem inv i2 = true)
    (hMLen : inv.metasLen = 7)
    (hM0 : memReadU64 mem inv.metasPtr = i0.keyPtr ∧
      mem (inv.metasPtr + 8) = 1 ∧ mem (inv.metasPtr + 9) = 0)
    (hM1 : memReadU64 mem (inv.metasPtr + 16) = i1.keyPtr ∧
      mem (inv.metasPtr + 24) = 1 ∧ mem (inv.metasPtr + 25) = 0)
    (hM2 : memReadU64 mem (inv.metasPtr + 32) = i2.keyPtr ∧
      mem (inv.metasPtr + 40) = 0 ∧ mem (inv.metasPtr + 41) = 1)
    (hM3 : memReadU64 mem (inv.metasPtr + 48) = i3.keyPtr ∧
      mem (inv.metasPtr + 56) = 0 ∧ mem (inv.metasPtr + 57) = 0)
    (hM4 : memReadU64 mem (inv.metasPtr + 64) = i4.keyPtr ∧
      mem (inv.metasPtr + 72) = 1 ∧ mem (inv.metasPtr + 73) = 0)
    (hM5 : memReadU64 mem (inv.metasPtr + 80) = i5.keyPtr ∧
      mem (inv.metasPtr + 88) = 1 ∧ mem (inv.metasPtr + 89) = 0)
    (hM6 : memReadU64 mem (inv.metasPtr + 96) = i6.keyPtr ∧
      mem (inv.metasPtr + 104) = 0 ∧ mem (inv.metasPtr + 105) = 0)
    (hK0 : memReadPubkey mem i0.keyPtr = abiDexKey)
    (hK1 : memReadPubkey mem i1.keyPtr = abiWMktKey)
    (hK2 : memReadPubkey mem i2.keyPtr = rewAuthKey)
    (hK3 : memReadPubkey mem i3.keyPtr = abiWMintKey)
    (hK4 : memReadPubkey mem i4.keyPtr = abiVaultKey)
    (hK5 : memReadPubkey mem i5.keyPtr = rewQuoteVaultKey)
    (hK6 : memReadPubkey mem i6.keyPtr = splTokenProgId)
    (hO0 : memReadPubkey mem i0.ownerPtr = abiVaultPid)
    (hO1 : memReadPubkey mem i1.ownerPtr = abiVaultPid)
    (hO3 : memReadPubkey mem i3.ownerPtr = splTokenProgId)
    (hO4 : memReadPubkey mem i4.ownerPtr = splTokenProgId)
    (hO5 : memReadPubkey mem i5.ownerPtr = splTokenProgId)
    (hL0 : i0.dataLen = DexOff.size) (hL1 : i1.dataLen = MktOff.size)
    (hL3 : i3.dataLen = 82) (hL4 : i4.dataLen = 165) (hL5 : i5.dataLen = 165)
    (hB0 : ∀ k, k < DexOff.size.toNat → mem (i0.dataPtr + UInt64.ofNat k) = byteArrayRead crossDex0.data k)
    (hB1 : ∀ k, k < MktOff.size.toNat → mem (i1.dataPtr + UInt64.ofNat k) = byteArrayRead crossMkt0.data k)
    (hB3 : ∀ k, k < 82 → mem (i3.dataPtr + UInt64.ofNat k) = byteArrayRead crossMint0.data k)
    (hB4 : ∀ k, k < 165 → mem (i4.dataPtr + UInt64.ofNat k) = byteArrayRead crossDv0.data k)
    (hB5 : ∀ k, k < 165 → mem (i5.dataPtr + UInt64.ofNat k) = byteArrayRead crossQv0.data k)
    (hAlloc : inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    let res := [i0, i1, i2, i3, i4, i5, i6]
    let specs := cpiCalleeAccSpecs mem inv
    let reg : ProgramRegistry := fun k => if k == abiVaultPid then some Percolator.Core.dispatch else none
    let innerFull := depthCpiFullHandler reg 1 (fun m i => (defaultCpiHandler m i, none))
      [abiVaultPid, rewPid] [pubkeyToBytes abiVaultPid]
    ∃ sCallee t,
      resolveCpiInfos mem inv = some res ∧
      (res.map (cpiInfoKey mem)).Nodup ∧
      cpiMetaAllowsWrite mem inv i0 = true ∧
      cpiMetaAllowsWrite mem inv i1 = true ∧
      cpiMetaAllowsWrite mem inv i2 = false ∧
      cpiMetaAllowsWrite mem inv i3 = false ∧
      cpiMetaAllowsWrite mem inv i4 = true ∧
      cpiMetaAllowsWrite mem inv i5 = true ∧
      cpiMetaAllowsWrite mem inv i6 = false ∧
      marshalCpiCalleeStateWith abiVaultPid mem inv (fun m i => (innerFull m i).1)
        [pubkeyToBytes abiVaultPid] (fun m i => (innerFull m i).2) = some sCallee ∧
      ValidSerializedInput sCallee ACC_MEM_LO specs 9 ∧
      sCallee.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = 40_000 ∧
      ClaimChecks sCallee specs ∧
      MemStackOr sCallee t (DataByte ACC_MEM_LO specs) ∧
      MemStackOr (claimStaged sCallee specs) t
        (transferBalanceWrites (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)) ∧
      splBalance t (accPtr ACC_MEM_LO specs 4) =
        splBalance (claimStaged sCallee specs) (accPtr ACC_MEM_LO specs 4) - 40_000 ∧
      splBalance t (accPtr ACC_MEM_LO specs 5) =
        splBalance (claimStaged sCallee specs) (accPtr ACC_MEM_LO specs 5) + 40_000 ∧
      Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid mem inv =
        (0, commitCpiCalleeWritable mem inv t) ∧
      cpiCommittedWritebackOk mem (commitCpiCalleeWritable mem inv t) inv = true ∧
      cpiDataLensValid mem (commitCpiCalleeWritable mem inv t) inv (cpiActiveInfos mem inv) = true ∧
      cpiTotalDataIncrease mem (commitCpiCalleeWritable mem inv t) inv (cpiActiveInfos mem inv) = 0 := by
  intro res specs reg innerFull
  obtain ⟨hRes, hNd, hW2, hW3, hW6⟩ :=
    cross_resolve_meta_props hInfos hMLen hM0 hM1 hM2 hM3 hM4 hM5 hM6 hK0 hK1 hK2 hK3 hK4 hK5 hK6
  have hBds := marshal_bounds hRes hNd (by
      show 7 ≤ 255
      decide)
    (hDLen ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (hMetaLen i (hInfos.symm ▸ hi)).2.2)
  have hMar : ∃ sCallee, marshalCpiCalleeStateWith abiVaultPid mem inv (fun m i => (innerFull m i).1)
      [pubkeyToBytes abiVaultPid] (fun m i => (innerFull m i).2) = some sCallee := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr hBds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨sCallee, hMar⟩ := hMar
  obtain ⟨_, _, hSp, hCaller, hAllocEq, hCpiEq⟩ := marshalCpiCalleeStateWith_elim hMar
  have hLinkedEq : sCallee.linkedCalleeProgs = [pubkeyToBytes abiVaultPid] :=
    (marshalCpiCalleeStateWith_linked hMar).1
  have layout := CalleeEntry.of_marshal hMar hRes hNd
  rw [hDLen] at layout
  have hSpecLen : specs.length = 7 := cpiCalleeAccSpecs_length hRes
  have hSpecOf : specs = cpiCalleeAccSpecsOf mem inv res := by
    dsimp only [specs, res]
    simp [cpiCalleeAccSpecs, hRes]
  have hResLen : res.length = 7 := rfl
  have hSpecAt (j : Nat) (hj : j < 7) :
      specs[j]'(hSpecLen ▸ hj) = cpiCalleeAccSpec mem inv (res[j]'hj) := by
    have hFull := layout.full j (hSpecLen ▸ hj)
    have hFull' : ((cpiCalleeAccSpecsOf mem inv res)[j]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hj)).isDup = false := by
      simp only [cpiCalleeAccSpecs, hRes] at hFull
      exact hFull
    have hEq := cpiCalleeAccSpecsOf_nonDup_eq mem inv res hj hFull'
    simpa [hSpecOf] using hEq
  have hKeyAt (j : Nat) (hj : j < 7) :
      accKey sCallee (accPtr ACC_MEM_LO specs j) = memReadPubkey mem (res[j]'hj).keyPtr := by
    rw [layout.key (hSpecLen ▸ hj), hSpecAt j hj]
    rfl
  have hWrAt (j : Nat) (hj : j < 7) (hW : cpiMetaAllowsWrite mem inv (res[j]'hj) = true) :
      sCallee.readU8 (accPtr ACC_MEM_LO specs j + ABI.accIsWritableOffset) ≠ 0 := by
    have hVal := layout.valid.slotsValid j (hSpecLen ▸ hj)
    unfold ValidAccSlot at hVal
    rw [layout.full j (hSpecLen ▸ hj)] at hVal
    simp only [Bool.false_eq_true, ↓reduceIte] at hVal
    rw [hVal.2.2.1, hSpecAt j hj]
    simp [cpiCalleeAccSpec, hW]
  have hSg2 : sCallee.readU8 (accPtr ACC_MEM_LO specs 2 + ABI.accIsSignerOffset) ≠ 0 := by
    have hVal := layout.valid.slotsValid 2 (hSpecLen ▸ (by decide))
    unfold ValidAccSlot at hVal
    rw [layout.full 2 (hSpecLen ▸ (by decide))] at hVal
    simp only [Bool.false_eq_true, ↓reduceIte] at hVal
    rw [hVal.2.1, hSpecAt 2 (by decide)]
    have hS2' : cpiMetaAllowsSign mem inv (res[2]'(hResLen ▸ (by decide))) = true := hS2
    simp [cpiCalleeAccSpec, hS2']
  have hP := cross_data_props
  have hImg0 : AccountImage sCallee (accPtr ACC_MEM_LO specs 0) { crossDex0 with executable := true } :=
    callee_accountImage hMar hRes hNd (hDLen ▸ layout) (j := 0) (hResLen ▸ (by decide)) hO0
      (by
        change i0.dataLen.toNat = crossDex0.data.size
        rw [hL0, hP.dexSz]) (fun h => nomatch h) (fun k hk => hB0 k (hP.dexSz ▸ hk))
  have hImg1 : AccountImage sCallee (accPtr ACC_MEM_LO specs 1) { crossMkt0 with executable := true } :=
    callee_accountImage hMar hRes hNd (hDLen ▸ layout) (j := 1) (hResLen ▸ (by decide)) hO1
      (by
        change i1.dataLen.toNat = crossMkt0.data.size
        rw [hL1, hP.mktSz]) (fun h => nomatch h) (fun k hk => hB1 k (hP.mktSz ▸ hk))
  have hImg3 : AccountImage sCallee (accPtr ACC_MEM_LO specs 3) { crossMint0 with executable := true } :=
    callee_accountImage hMar hRes hNd (hDLen ▸ layout) (j := 3) (hResLen ▸ (by decide)) hO3
      (by
        change i3.dataLen.toNat = crossMint0.data.size
        rw [hL3, hP.mintSz]
        rfl) (fun h => nomatch h) (fun k hk => hB3 k (hP.mintSz ▸ hk))
  have hImg4 : AccountImage sCallee (accPtr ACC_MEM_LO specs 4) crossDv0 :=
    callee_accountImage hMar hRes hNd (hDLen ▸ layout) (j := 4) (hResLen ▸ (by decide)) hO4
      (by
        change i4.dataLen.toNat = crossDv0.data.size
        rw [hL4, hP.dvSz]
        rfl) (fun _ => hEx4) (fun k hk => hB4 k (hP.dvSz ▸ hk))
  have hImg5 : AccountImage sCallee (accPtr ACC_MEM_LO specs 5) crossQv0 :=
    callee_accountImage hMar hRes hNd (hDLen ▸ layout) (j := 5) (hResLen ▸ (by decide)) hO5
      (by
        change i5.dataLen.toNat = crossQv0.data.size
        rw [hL5, hP.qvSz]
        rfl) (fun _ => hEx5) (fun k hk => hB5 k (hP.qvSz ▸ hk))
  have hTag : sCallee.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.claimReward := by
    have h1 := marshalCpiCalleeState_ix_byte hMar (off := 0) (by
      rw [hDLen]
      decide)
    change sCallee.mem _ = _
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using h1.trans (by
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      exact hOp)
  have hAmtCallee : sCallee.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = 40_000 := by
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have hIxB (k : Nat) (hk : k < 8) :
        sCallee.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + UInt64.ofNat k) =
          mem (inv.dataPtr + 1 + UInt64.ofNat k) := by
      have h1 := marshalCpiCalleeState_ix_byte hMar (off := 1 + k) (by
        rw [hDLen, h9]
        omega)
      have h1k : (1 : UInt64) + UInt64.ofNat k = UInt64.ofNat (1 + k) := by
        apply UInt64.toNat_inj.mp
        have h1n : (1 : UInt64).toNat = 1 := rfl
        have hkLt : k < 2 ^ 64 := by omega
        have hsLt : 1 + k < 2 ^ 64 := by omega
        rw [u64_add_ofNat_toNat_noWrap (by omega), h1n, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsLt]
      have hL : afterAccsPtr ACC_MEM_LO specs + 8 + 1 + UInt64.ofNat k =
          afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat (1 + k) := by
        rw [UInt64.add_assoc, h1k]
      have hR : inv.dataPtr + 1 + UInt64.ofNat k = inv.dataPtr + UInt64.ofNat (1 + k) := by
        rw [UInt64.add_assoc, h1k]
      rw [hL, hR]
      exact h1
    have hEq : memReadU64 sCallee.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = memReadU64 mem (inv.dataPtr + 1) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs hIxB
    exact (memReadU64_eq_readU64 sCallee (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).symm.trans (hEq.trans hAmt)
  have hProgId : readPubkey sCallee (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = abiVaultPid := by
    have h := marshalCpiCalleeState_progId hMar
    rw [hDLen] at h
    exact h
  have hD0In := (slot_bounds layout.valid (hSpecLen ▸ (by decide : 0 < 7)) (layout.full 0 (hSpecLen ▸ (by decide)))).1
  have hM1In := (slot_bounds layout.valid (hSpecLen ▸ (by decide : 1 < 7)) (layout.full 1 (hSpecLen ▸ (by decide)))).1
  have hD0Sz : (sCallee.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat = crossDex0.data.size :=
    hImg0.size
  have hM1Sz : (sCallee.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)).toNat = crossMkt0.data.size :=
    hImg1.size
  have hD0Fit : (dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + crossDex0.data.size < 2 ^ 64 := by
    have hB : (accPtr ACC_MEM_LO specs 0).toNat + (88 + crossDex0.data.size) < 2 ^ 64 := by
      have h1 := hD0In.2
      change (accPtr ACC_MEM_LO specs 0).toNat + _ < 2 ^ 64 at h1
      rw [hD0Sz] at h1
      exact h1
    have h88 : (dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hM1Fit : (dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + crossMkt0.data.size < 2 ^ 64 := by
    have hB : (accPtr ACC_MEM_LO specs 1).toNat + (88 + crossMkt0.data.size) < 2 ^ 64 := by
      have h1 := hM1In.2
      change (accPtr ACC_MEM_LO specs 1).toNat + _ < 2 ^ 64 at h1
      rw [hM1Sz] at h1
      exact h1
    have h88 : (dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hChk : ClaimChecks sCallee specs := by
    have hD0Ge4 : 4 ≤ crossDex0.data.size := by
      rw [hP.dexSz]
      decide
    have hM1Ge4 : 4 ≤ crossMkt0.data.size := by
      rw [hP.mktSz]
      decide
    have hM1Dex : Market.dexOff.toNat + 32 ≤ crossMkt0.data.size := by
      rw [hP.mktSz]
      decide
    have hD0QM : Dex.quoteMintOff.toNat + 32 ≤ crossDex0.data.size := by
      rw [hP.dexSz]
      decide
    have hD0VP : Dex.vaultPdaOff.toNat + 32 ≤ crossDex0.data.size := by
      rw [hP.dexSz]
      decide
    have hM1Rec : Market.rewardRecipientOff.toNat + 32 ≤ crossMkt0.data.size := by
      rw [hP.mktSz]
      decide
    have hM1Rew : Market.rewardAccruedOff.toNat + 8 ≤ crossMkt0.data.size := by
      rw [hP.mktSz]
      decide
    have hD0Tr : Dex.totalRewardsOff.toNat + 8 ≤ crossDex0.data.size := by
      rw [hP.dexSz]
      decide
    have hD0Vb : Dex.vaultBalanceOff.toNat + 8 ≤ crossDex0.data.size := by
      rw [hP.dexSz]
      decide
    refine ⟨layout.valid, by omega, fun j hj => layout.full j (hSpecLen ▸ hj), hTag, hSg2, ?_, ?_,
      hImg0.length hP.dexSz,
      (callee_readU32_of_bytes hD0Ge4 hD0Fit hImg0.bytes).trans hP.dexMag,
      hImg1.length hP.mktSz,
      (callee_readU32_of_bytes hM1Ge4 hM1Fit hImg1.bytes).trans hP.mktMag,
      (hKeyAt 0 (by decide)).trans (hK0.trans ((callee_readPubkey_of_bytes (off := Market.dexOff)
        hM1Dex hM1Fit hImg1.bytes).trans hP.mktDex).symm),
      (hKeyAt 6 (by decide)).trans hK6,
      (hKeyAt 3 (by decide)).trans (hK3.trans ((callee_readPubkey_of_bytes (off := Dex.quoteMintOff)
        hD0QM hD0Fit hImg0.bytes).trans hP.dexQMint).symm),
      (hKeyAt 4 (by decide)).trans (hK4.trans ((callee_readPubkey_of_bytes (off := Dex.vaultPdaOff)
        hD0VP hD0Fit hImg0.bytes).trans hP.dexVPda).symm),
      hImg3.owner, hImg4.owner,
      by
        rw [hKeyAt 5 (by decide), hKeyAt 4 (by decide)]
        change memReadPubkey mem i5.keyPtr ≠ memReadPubkey mem i4.keyPtr
        rw [hK5, hK4]
        decide,
      by
        change readPubkey sCallee (dataPtr (accPtr ACC_MEM_LO specs 1) + Market.rewardRecipientOff) ≠ Pubkey.zero
        rw [(callee_readPubkey_of_bytes (off := Market.rewardRecipientOff)
          hM1Rec hM1Fit hImg1.bytes).trans hP.mktRec]
        decide,
      (hKeyAt 2 (by decide)).trans (hK2.trans ((callee_readPubkey_of_bytes (off := Market.rewardRecipientOff)
        hM1Rec hM1Fit hImg1.bytes).trans hP.mktRec).symm),
      by
        rw [hAmtCallee]
        decide,
      by
        rw [hAmtCallee, (callee_readU64_of_bytes (off := Market.rewardAccruedOff)
          hM1Rew hM1Fit hImg1.bytes).trans hP.mktRew]
        decide,
      by
        rw [hAmtCallee, (callee_readU64_of_bytes (off := Dex.totalRewardsOff)
          hD0Tr hD0Fit hImg0.bytes).trans hP.dexTotRew]
        decide,
      by
        rw [hAmtCallee, (callee_readU64_of_bytes (off := Dex.vaultBalanceOff)
          hD0Vb hD0Fit hImg0.bytes).trans hP.dexVBal]
        decide⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact hWrAt 0 (by decide) hW0
      · exact hWrAt 1 (by decide) hW1
      · exact hWrAt 4 (by decide) hW4
      · exact hWrAt 5 (by decide) hW5
    · intro j hj
      rw [hProgId]
      rcases j with _ | _ | k
      · exact hImg0.owner
      · exact hImg1.owner
      · omega
  have hDecCallee : sCallee.readU8 (dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.decimalsOff) = 6 := by
    have h1 := hImg0.bytes Dex.decimalsOff.toNat (by
      rw [hP.dexSz]
      decide)
    exact h1.symm.trans cross_dex_dec
  have hBumpCallee : sCallee.readU8 (dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBumpOff) = 255 := by
    have h1 := hImg0.bytes Dex.vaultBumpOff.toNat (by
      rw [hP.dexSz]
      decide)
    exact h1.symm.trans cross_dex_bump
  have hPay : ClaimPayment sCallee specs := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hAmtCallee, hDecCallee]
      exact layout.transfer (token := 6) (src := 4) (mint := 3) (dst := 5) (auth := 4)
        (hSpecLen ▸ (by decide)) (hSpecLen ▸ (by decide)) (hSpecLen ▸ (by decide))
        (hSpecLen ▸ (by decide)) (hSpecLen ▸ (by decide)) (by decide)
        ((hKeyAt 6 (by decide)).trans hK6) (hWrAt 4 (by decide) hW4) (hWrAt 5 (by decide) hW5)
        hImg4 hImg3 hImg5
        (by
          rw [hKeyAt 3 (by decide), hKeyAt 4 (by decide)]
          change SplTransferFacts crossDv0 { crossMint0 with executable := true } crossQv0
            (memReadPubkey mem i3.keyPtr) (memReadPubkey mem i4.keyPtr) 40_000 6
          rw [hK3, hK4]
          exact cross_splFacts_exec)
        (hAllocEq ▸ hAlloc)
        (by
          rw [hLinkedEq]
          decide +kernel)
    · rw [hBumpCallee, hCaller]
      have hK0' : readPubkey sCallee (keyPtr (accPtr ACC_MEM_LO specs 0)) = abiDexKey :=
        (hKeyAt 0 (by decide)).trans hK0
      have hK4' : accKey sCallee (accPtr ACC_MEM_LO specs 4) = abiVaultKey :=
        (hKeyAt 4 (by decide)).trans hK4
      rw [hK0', hK4']
      exact concreteTypedWorld.hVaultDerived
    · rw [(hKeyAt 4 (by decide)).trans hK4]
      exact concreteTypedWorld.hVaultOff
  have hTokCpi : ∀ m i, isSplTokenV1Inv m i → sCallee.cpiHandler m i = defaultCpiHandler m i := by
    intro m i hSpl
    rw [hCpiEq]
    have hProgTok : memReadPubkey m i.progKeyPtr = splTokenProgId := by
      unfold memReadPubkey splTokenProgId
      rw [hSpl.1, hSpl.2.1, hSpl.2.2.1, hSpl.2.2.2]
    have hNotRe : isIndirectReentrancy i [abiVaultPid, rewPid] splTokenProgId = false := by
      unfold isIndirectReentrancy
      have h1 : splTokenProgId ≠ abiVaultPid := by decide +kernel
      have h2 : splTokenProgId ≠ rewPid := by decide +kernel
      simp [h1, h2]
    have hRegNone : reg splTokenProgId = none := by
      unfold reg
      have h1 : (splTokenProgId == abiVaultPid) = false := by decide +kernel
      simp [h1]
    simp [innerFull, depthCpiFullHandler, hProgTok, hNotRe, hRegNone]
  have hRoom : StackRoom sCallee 449 := by
    unfold StackRoom
    rw [hSp]
    decide
  have hId : pubkeyToBytes (readPubkey sCallee (afterAccsPtr ACC_MEM_LO specs + 8 + 9)) = sCallee.callerProgramId :=
    (congrArg pubkeyToBytes hProgId).trans hCaller.symm
  obtain ⟨t, hDispOk, hDataFr, hXferFr, hDeb, hCred, hReset⟩ :=
    claimReward_dispatch_paid hChk hPay layout hRoom (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
      hTokCpi hId
  rw [hAmtCallee] at hDeb hCred
  have hDiffOk : cpiDirectDiffValid (t.cpiBaselineMem.getD sCallee.mem) t.mem
      (pubkeyToBytes abiVaultPid) sCallee.cpiBaselineSlots = true := by
    rw [layout.slots]
    exact refreshed_valid layout.valid hDataFr hReset _
  have hDepth : Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid mem inv =
      (0, commitCpiCalleeWritable mem inv t) := by
    unfold Percolator.Audit.coreLinkedCpiRuntime
    exact depth_success hProg (by simp) hReent hPriv hMar hDispOk hDiffOk
  obtain ⟨hLensOk, hCommOk, hInc0⟩ := data_commit layout.valid hDataFr hRes hInfos hNd hGeom
    (fun i hi => by
      have hm := hMetaLen (res[i]'hi) (hInfos.symm ▸ List.getElem_mem hi)
      exact ⟨hm.2.1, hm.2.2⟩)
  exact ⟨sCallee, t, hRes, hNd, hW0, hW1, hW2, hW3, hW4, hW5, hW6, hMar, layout.valid, hAmtCallee,
    hChk, hDataFr, hXferFr, hDeb, hCred, hDepth, hCommOk, hLensOk, hInc0⟩

end Percolator.Reward.Proofs
