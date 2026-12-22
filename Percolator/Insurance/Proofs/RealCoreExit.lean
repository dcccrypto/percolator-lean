import Percolator.Insurance.CrossAudit
import Percolator.Insurance.Proofs.RealCoreNoForge
import Percolator.Insurance.Proofs.RealCoreTyped
import Percolator.Insurance.Proofs.InsuranceExitFwd
import Percolator.Insurance.Proofs.InsuranceDelayedExitFwd
import Percolator.Insurance.Proofs.InsuranceExitNV
import Percolator.Verify.PromiseCoreDebitFwd
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CalleeTransfer
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.RealCoreExit

Closes `percolator-lean#263` cross-program Audit promises over REAL compiled
`Percolator.Core.dispatch` (`CrossAudit.realCoreCpi`):
- `real_core_satisfies_withdraw_contract : RealCoreSatisfiesWithdrawContract`
- `real_core_no_forge_pid : RealCoreNoForgePid`
- `real_core_ins_owned_typed_preserved : RealCoreInsOwnedTypedPreserved`
- `real_core_withdraw_live : RealCoreWithdrawLive`
- `real_core_delayed_exit_live : RealCoreDelayedExitLive`
- `delayed_exit_live_real_core_nv : DelayedExitLiveRealCoreNV`
- `real_core_exit_complete : RealCoreExitPromises`
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.HandlerCpiForwarded
open Percolator Percolator.InsuranceModule Percolator.Insurance.Abi
open Percolator.Insurance.Audit Percolator.Insurance.CrossAudit
open Percolator.Verify.PromiseLinkedCoreCpi Percolator.Verify.PromiseCoreDebitFwd

private theorem memEq32_of_readPubkey_eq {mem : UInt64 → UInt8} {p q : UInt64}
    (h : memReadPubkey mem p = memReadPubkey mem q) : memEq32 mem p q = true :=
  (memEq32_iff_readPubkey { SvmState.empty with mem := mem } p q).mpr h

private theorem memEq32_of_readPubkey_ne {mem : UInt64 → UInt8} {p q : UInt64}
    (h : memReadPubkey mem p ≠ memReadPubkey mem q) : memEq32 mem p q = false :=
  Bool.eq_false_iff.mpr fun ht => h ((memEq32_iff_readPubkey { SvmState.empty with mem := mem } p q).mp ht)

private theorem cpiInfoKey_eq_memReadPubkey (mem : UInt64 → UInt8) (info : CpiAccountInfo) :
    cpiInfoKey mem info = memReadPubkey mem info.keyPtr := by
  unfold cpiInfoKey
  rfl

private theorem cpiSlotsGeom_of_clean {mem : UInt64 → UInt8} {infos : List CpiAccountInfo}
    (hCl : CpiInfosClean mem infos) :
    CpiSlotsGeom infos (infos.map fun i => i.keyPtr - 8) := by
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨(List.length_map _).symm, fun j hj => ?_, fun j1 j2 h1 h2 hne => ?_⟩
  · have lj := hCl.1 _ (List.getElem_mem hj)
    have hLo := lj.1
    simp only [List.getElem_map]
    exact ⟨lj.2.2.2.1, lj.2.2.2.2.1, lj.2.2.2.2.2.1, lj.2.2.2.2.2.2.1, lj.2.2.2.2.2.2.2, by omega, lj.2.1⟩
  · have hD := hCl.2 ⟨j1, h1⟩ ⟨j2, h2⟩ (fun h => hne (congrArg Fin.val h))
    simp only [List.getElem_map]
    exact ⟨hD.1, hD.2.imp (fun h => Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 56) _) h)
      (fun h => Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 56) _) h)⟩

private theorem resolve_of_7 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {i0 i1 i2 i3 i4 i5 i6 : CpiAccountInfo} {k0 k1 k2 k3 k4 k5 k6 : Pubkey}
    (hInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6])
    (hMetas : CoreWithdrawMetasOk mem inv k0 k1 k2 k3 k4 k5)
    (hK6 : k6 = splTokenProgId)
    (hNd : [k0, k1, k2, k3, k4, k5, k6].Nodup)
    (hI0 : memReadPubkey mem i0.keyPtr = k0) (hI1 : memReadPubkey mem i1.keyPtr = k1)
    (hI2 : memReadPubkey mem i2.keyPtr = k2) (hI3 : memReadPubkey mem i3.keyPtr = k3)
    (hI4 : memReadPubkey mem i4.keyPtr = k4) (hI5 : memReadPubkey mem i5.keyPtr = k5)
    (hI6 : memReadPubkey mem i6.keyPtr = k6) :
    resolveCpiInfos mem inv = some [i0, i1, i2, i3, i4, i5, i6] ∧
    ([i0, i1, i2, i3, i4, i5, i6].map (cpiInfoKey mem)).Nodup := by
  subst hK6
  have hLen7 : inv.metasLen.toNat = 7 := congrArg UInt64.toNat hMetas.1
  have hMetasLen : (decodeCpiMetas mem inv.metasPtr 7).length = 7 := by
    have hL := congrArg List.length hMetas.2
    simpa using hL
  cases hMs : decodeCpiMetas mem inv.metasPtr 7 with
  | nil => simp [hMs] at hMetasLen
  | cons m0 r0 => cases r0 with
  | nil => simp [hMs] at hMetasLen
  | cons m1 r1 => cases r1 with
  | nil => simp [hMs] at hMetasLen
  | cons m2 r2 => cases r2 with
  | nil => simp [hMs] at hMetasLen
  | cons m3 r3 => cases r3 with
  | nil => simp [hMs] at hMetasLen
  | cons m4 r4 => cases r4 with
  | nil => simp [hMs] at hMetasLen
  | cons m5 r5 => cases r5 with
  | nil => simp [hMs] at hMetasLen
  | cons m6 r6 => cases r6 with
  | cons _ _ => simp [hMs] at hMetasLen
  | nil =>
    have hMap := hMetas.2
    rw [hMs] at hMap
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hMap
    obtain ⟨⟨hm0k, _, _⟩, ⟨hm1k, _, _⟩, ⟨hm2k, _, _⟩, ⟨hm3k, _, _⟩,
      ⟨hm4k, _, _⟩, ⟨hm5k, _, _⟩, ⟨hm6k, _, _⟩⟩ := hMap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
    obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩,
      ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, _⟩ := hNd
    have hEq (a : CpiAccountInfo) (xs : List CpiAccountInfo) (k : Pubkey)
        (h : memReadPubkey mem a.keyPtr = k) :
        resolveKey (cpiInfoKey mem) (a :: xs) k = some a := by
      unfold resolveKey
      have hT : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey mem a) k = true :=
        (@beq_iff_eq Pubkey instBEqOfDecidableEq _).mpr h
      simp [hT]
    have hNe (a : CpiAccountInfo) (xs : List CpiAccountInfo) (k : Pubkey)
        (h : memReadPubkey mem a.keyPtr ≠ k) :
        resolveKey (cpiInfoKey mem) (a :: xs) k = resolveKey (cpiInfoKey mem) xs k := by
      unfold resolveKey
      have hF : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey mem a) k = false :=
        (@beq_eq_false_iff_ne Pubkey instBEqOfDecidableEq _).mpr h
      simp [hF]
    have hStep {a : CpiAccountInfo} {k : Pubkey} {ks : List Pubkey} {rs : List CpiAccountInfo}
        (h1 : resolveKey (cpiInfoKey mem) (cpiInfoPool inv) k = some a)
        (h2 : resolveKeys (cpiInfoKey mem) (cpiInfoPool inv) ks = some rs) :
        resolveKeys (cpiInfoKey mem) (cpiInfoPool inv) (k :: ks) = some (a :: rs) := by
      simp [resolveKeys, h1, h2]
    have hPoolEq : cpiInfoPool inv = i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: cpiExecSlotInfos inv := by
      rw [cpiInfoPool, hInfos]
      rfl
    have hRes : resolveCpiInfos mem inv = some [i0, i1, i2, i3, i4, i5, i6] := by
      unfold resolveCpiInfos
      rw [hLen7, hMs]
      simp only [List.map_cons, List.map_nil, cpiMetaKey, hm0k, hm1k, hm2k, hm3k, hm4k, hm5k, hm6k]
      refine hStep (hPoolEq ▸ hEq _ _ _ hI0) (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ rfl))))))
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n01)]
        exact hEq _ _ _ hI1
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n02), hNe _ _ _ (hI1.symm ▸ n12)]
        exact hEq _ _ _ hI2
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n03), hNe _ _ _ (hI1.symm ▸ n13), hNe _ _ _ (hI2.symm ▸ n23)]
        exact hEq _ _ _ hI3
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n04), hNe _ _ _ (hI1.symm ▸ n14), hNe _ _ _ (hI2.symm ▸ n24),
          hNe _ _ _ (hI3.symm ▸ n34)]
        exact hEq _ _ _ hI4
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n05), hNe _ _ _ (hI1.symm ▸ n15), hNe _ _ _ (hI2.symm ▸ n25),
          hNe _ _ _ (hI3.symm ▸ n35), hNe _ _ _ (hI4.symm ▸ n45)]
        exact hEq _ _ _ hI5
      · rw [hPoolEq, hNe _ _ _ (hI0.symm ▸ n06), hNe _ _ _ (hI1.symm ▸ n16), hNe _ _ _ (hI2.symm ▸ n26),
          hNe _ _ _ (hI3.symm ▸ n36), hNe _ _ _ (hI4.symm ▸ n46), hNe _ _ _ (hI5.symm ▸ n56)]
        exact hEq _ _ _ hI6
    have hResNd : ([i0, i1, i2, i3, i4, i5, i6].map (cpiInfoKey mem)).Nodup := by
      simp [cpiInfoKey_eq_memReadPubkey, hI0, hI1, hI2, hI3, hI4, hI5, hI6,
        n01, n02, n03, n04, n05, n06, n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56]
    exact ⟨hRes, hResNd⟩

private theorem accountImage_of_marshal {core : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {linked : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {s : SvmState}
    {resolved : List CpiAccountInfo} {j : Nat} {key : Pubkey} {acct : ChainAcct}
    (hM : marshalCpiCalleeStateWith core mem inv inner linked ret = some s)
    (hRes : resolveCpiInfos mem inv = some resolved) (hNd : (resolved.map (cpiInfoKey mem)).Nodup)
    (hj : j < resolved.length) (hMatch : CpiInfoMatches mem (resolved[j]'hj) key acct)
    (_hLay : CpiSlotLayout mem (resolved[j]'hj)) (hSzLe : acct.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    AccountImage s (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) acct := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hj' : j < (cpiCalleeAccSpecs mem inv).length := cpiCalleeAccSpecs_length hRes ▸ hj
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hNdJ : ((cpiCalleeAccSpecs mem inv)[j]'hj').isDup = false := by
    simpa only [hSpecOf] using specs_nonDup_of_nodup hNd j hj
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[j]'hj' = cpiCalleeAccSpec mem inv (resolved[j]'hj) := by
    simp only [hSpecOf] at hNdJ ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hj hNdJ
  have hSlot := hv.slotsValid j hj'
  rw [hSpecEq] at hSlot
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at hSlot
  obtain ⟨_, _, _, hExecS, _, hOwnS, _, hLenS, _⟩ := hSlot
  have hMax64 : MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hOwnS.trans hMatch.2.1
  · rw [hLenS]
    change (resolved[j]'hj).dataLen.toNat = acct.data.size
    rw [hMatch.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · intro hNotExec
    change s.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accIsExecutableOffset) = 0
    rw [hExecS]
    have hExecByte : mem ((resolved[j]'hj).keyPtr - 8 + 3) = 0 := by
      simpa [hNotExec] using hMatch.2.2.1
    split
    · simp [hExecByte]
    · rfl
  · intro k hk
    have hk' : k < (resolved[j]'hj).dataLen.toNat := by
      rw [hMatch.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hk
    exact ((marshalCpiCalleeState_data_byte hM hRes hj hNdJ hk').trans (hMatch.2.2.2.2.2.2.2 k hk)).symm

private theorem cpi_hdr_fields_of_marshal {core : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {linked : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {s : SvmState}
    {resolved : List CpiAccountInfo} {j : Nat}
    (hM : marshalCpiCalleeStateWith core mem inv inner linked ret = some s)
    (hRes : resolveCpiInfos mem inv = some resolved) (hNd : (resolved.map (cpiInfoKey mem)).Nodup)
    (hj : j < resolved.length) :
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j
    let info := resolved[j]'hj
    accKey s slot = memReadPubkey mem info.keyPtr ∧
    accOwner s slot = memReadPubkey mem info.ownerPtr ∧
    s.readU64 (slot + ABI.accLamportsOffset) = memReadU64 mem info.lamportsPtr ∧
    s.readU64 (slot + ABI.accDataLenOffset) = info.dataLen ∧
    s.readU8 (slot + ABI.accIsSignerOffset) = (if cpiMetaAllowsSign mem inv info then 1 else 0) ∧
    s.readU8 (slot + ABI.accIsWritableOffset) = (if cpiMetaAllowsWrite mem inv info then 1 else 0) := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hj' : j < (cpiCalleeAccSpecs mem inv).length := cpiCalleeAccSpecs_length hRes ▸ hj
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hNdJ : ((cpiCalleeAccSpecs mem inv)[j]'hj').isDup = false := by
    simpa only [hSpecOf] using specs_nonDup_of_nodup hNd j hj
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[j]'hj' = cpiCalleeAccSpec mem inv (resolved[j]'hj) := by
    simp only [hSpecOf] at hNdJ ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hj hNdJ
  have hSlot := hv.slotsValid j hj'
  rw [hSpecEq] at hSlot
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at hSlot
  obtain ⟨_, hSg, hWr, _, hKey, hOwn, hLam, hLen, _⟩ := hSlot
  exact ⟨hKey, hOwn, hLam, hLen, hSg, hWr⟩

private theorem dex_fields_readBytes (d : ByteArray) :
    (Dex.readBytes d).magic = byteArrayReadU32 d 0 ∧
    (Dex.readBytes d).vaultBump = byteArrayRead d Dex.vaultBumpOff.toNat ∧
    (Dex.readBytes d).decimals = byteArrayRead d Dex.decimalsOff.toNat ∧
    (Dex.readBytes d).quoteMint = byteArrayReadPubkey d Dex.quoteMintOff.toNat ∧
    (Dex.readBytes d).vaultPda = byteArrayReadPubkey d Dex.vaultPdaOff.toNat ∧
    (Dex.readBytes d).vaultBalance = byteArrayReadU64 d Dex.vaultBalanceOff.toNat ∧
    (Dex.readBytes d).totalInsurance = byteArrayReadU64 d Dex.totalInsuranceOff.toNat ∧
    (Dex.readBytes d).totalBuffer = byteArrayReadU64 d Dex.totalBufferOff.toNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkt_fields_readBytes (m : ByteArray) :
    (Market.readBytes m).magic = byteArrayReadU32 m 0 ∧
    (Market.readBytes m).dex = byteArrayReadPubkey m Market.dexOff.toNat ∧
    (Market.readBytes m).insurance = byteArrayReadU64 m Market.insuranceOff.toNat ∧
    (Market.readBytes m).buffer = byteArrayReadU64 m Market.bufferOff.toNat ∧
    (Market.readBytes m).insuranceAuth = byteArrayReadPubkey m Market.insuranceAuthOff.toNat ∧
    (Market.readBytes m).bufferAuth = byteArrayReadPubkey m Market.bufferAuthOff.toNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dataByte_preserves_hdr {s t : SvmState} {specs : List SerializedAccSpec}
    (hVal : ValidSerializedInput s ACC_MEM_LO specs 9) (hFr : MemStackOr s t (DataByte ACC_MEM_LO specs))
    {j : Nat} (hj : j < specs.length) (hNd : specs[j].isDup = false) :
    let slot := accPtr ACC_MEM_LO specs j
    t.readU64 (slot + ABI.accLamportsOffset) = s.readU64 (slot + ABI.accLamportsOffset) ∧
    t.readU64 (slot + ABI.accDataLenOffset) = s.readU64 (slot + ABI.accDataLenOffset) := by
  have hHdr := CpiSlotEffect.data_headers hVal hFr hj hNd
  exact ⟨hHdr.lamports, hHdr.dataLen⟩

private theorem real_core_withdraw_inputs
    {c : Chain} {pid pool dex mkt dest mint vault core : Pubkey} {pay : UInt64}
    (hCoreSpl : core ≠ splTokenProgId) (hPos : 0 < pay)
    (hPre : CoreWithdrawPre c pool dex mkt dest mint vault core pay)
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {iDex iMkt iPool iDest iMint iVault iTok : CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some [iDex, iMkt, iPool, iDest, iMint, iVault, iTok])
    (hResNd : ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok].map (cpiInfoKey mem)).Nodup)
    (hCl : CpiInfosClean mem [iDex, iMkt, iPool, iDest, iMint, iVault, iTok])
    (hLen9 : inv.dataLen = 9) (hAmt : memReadU64 mem (inv.dataPtr + 1) = pay)
    (hTxAlloc : inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hWr0 : cpiMetaAllowsWrite mem inv iDex = true) (hWr1 : cpiMetaAllowsWrite mem inv iMkt = true)
    (hWr3 : cpiMetaAllowsWrite mem inv iDest = true) (hWr5 : cpiMetaAllowsWrite mem inv iVault = true)
    (hSg2 : cpiMetaAllowsSign mem inv iPool = true)
    (hMDex : CpiInfoMatches mem iDex dex (c.acctOrEmpty dex))
    (hMMkt : CpiInfoMatches mem iMkt mkt (c.acctOrEmpty mkt))
    (hMPool : memReadPubkey mem iPool.keyPtr = pool)
    (hMDest : CpiInfoMatches mem iDest dest (c.acctOrEmpty dest))
    (hMMint : CpiInfoMatches mem iMint mint (c.acctOrEmpty mint))
    (hMVault : CpiInfoMatches mem iVault vault (c.acctOrEmpty vault))
    (hMTok : CpiInfoMatches mem iTok splTokenProgId (c.acctOrEmpty splTokenProgId)) :
    let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
    let fb : VerifyCpiFullHandler := fun m i => (defaultCpiHandler m i, none)
    Inputs (realCoreRegistry core) 0 fb pid core [] [pubkeyToBytes core] mem inv kind := by
  let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
  obtain ⟨hPoolNz, hDexOwn, hDexSz, hDexMag, hDexMint, hDexVault, hDexTot, hDexVBal,
    hMktOwn, hMktSz, hMktMag, hMktDex, hMktAuth, hMktCash, hSpl, hVaultPda, hVaultOff⟩ := hPre
  dsimp only
  intro s hM
  let specs := cpiCalleeAccSpecs mem inv
  have hVLen : specs.length = 7 := by
    simp [specs, cpiCalleeAccSpecs_length hRes]
  have hLayout : CalleeEntry s specs 9 := hLen9 ▸ CalleeEntry.of_marshal hM hRes hResNd
  have hLt7 (r : Nat) (hr : r < 7) : r < specs.length := hVLen.symm ▸ hr
  have hHdr (r : Nat) (hr : r < 7) := cpi_hdr_fields_of_marshal hM hRes hResNd (j := r) (by simpa using hr)
  have hImgDex := accountImage_of_marshal hM hRes hResNd (j := 0) (by simp) hMDex
    (hCl.1 _ (by simp)) (hDexSz ▸ by decide)
  have hImgMkt := accountImage_of_marshal hM hRes hResNd (j := 1) (by simp) hMMkt
    (hCl.1 _ (by simp)) (hMktSz ▸ by decide)
  have hImgDst := accountImage_of_marshal hM hRes hResNd (j := 3) (by simp) hMDest
    (hCl.1 _ (by simp)) (hSpl.dstSize ▸ by decide)
  have hImgMint := accountImage_of_marshal hM hRes hResNd (j := 4) (by simp) hMMint
    (hCl.1 _ (by simp)) (hSpl.mintSize ▸ by decide)
  have hImgV := accountImage_of_marshal hM hRes hResNd (j := 5) (by simp) hMVault
    (hCl.1 _ (by simp)) (hSpl.srcSize ▸ by decide)
  have rDex := hImgDex.recordRegion hLayout (hLt7 0 (by decide)) hDexSz
  have rMkt := hImgMkt.recordRegion hLayout (hLt7 1 (by decide)) hMktSz
  have df := dex_fields_readBytes (c.acctOrEmpty dex).data
  have mf := mkt_fields_readBytes (c.acctOrEmpty mkt).data
  have hProgS : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + 9) = core := by
    have hp := marshalCpiCalleeState_progId hM
    rw [hLen9] at hp
    exact hp
  have hAmtS : s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = pay := by
    have hLen9Nat : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hLen9
    rw [← memReadU64_eq_readU64]
    refine (CpiReadback.word_of_bytes (off := 1) fun k hk => ?_).trans hAmt
    exact marshalCpiCalleeState_ix_byte hM (off := 1 + k) (by omega)
  have hBktFacts :
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + (bucket kind).authority) = pool ∧
      s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + (bucket kind).cash) =
        byteArrayReadU64 (c.acctOrEmpty mkt).data (bucket kind).cash.toNat ∧
      pay ≤ s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + (bucket kind).total) ∧
      pay ≤ byteArrayReadU64 (c.acctOrEmpty mkt).data (bucket kind).cash.toNat := by
    unfold bucket insurance buffer
    by_cases hk0 : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind == 0
    · simp only [kind, hk0, ↓reduceIte] at hMktAuth hDexTot hMktCash ⊢
      refine ⟨(rb_pubkey_of_mem (hImgMkt.data hMktSz) rMkt.span (off := Market.insuranceAuthOff)
          (by decide)).symm.trans (mf.2.2.2.2.1.symm.trans hMktAuth),
        (rb_u64_of_mem (hImgMkt.data hMktSz) rMkt.span (off := Market.insuranceOff) (by decide)).symm,
        (rb_u64_of_mem (hImgDex.data hDexSz) rDex.span (off := Dex.totalInsuranceOff) (by decide)) ▸
          (df.2.2.2.2.2.2.1 ▸ hDexTot),
        mf.2.2.1 ▸ hMktCash⟩
    · simp only [kind, hk0, Bool.false_eq_true, ↓reduceIte] at hMktAuth hDexTot hMktCash ⊢
      refine ⟨(rb_pubkey_of_mem (hImgMkt.data hMktSz) rMkt.span (off := Market.bufferAuthOff)
          (by decide)).symm.trans (mf.2.2.2.2.2.symm.trans hMktAuth),
        (rb_u64_of_mem (hImgMkt.data hMktSz) rMkt.span (off := Market.bufferOff) (by decide)).symm,
        (rb_u64_of_mem (hImgDex.data hDexSz) rDex.span (off := Dex.totalBufferOff) (by decide)) ▸
          (df.2.2.2.2.2.2.2 ▸ hDexTot),
        mf.2.2.2.1 ▸ hMktCash⟩
  have hMktMagS : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) = MAGIC_MARKET := by
    have eq1 := rb_u32_of_mem (hImgMkt.data hMktSz) rMkt.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans (mf.1.symm.trans hMktMag)
  have hDexMagS : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) = MAGIC_DEX := by
    have eq1 := rb_u32_of_mem (hImgDex.data hDexSz) rDex.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans (df.1.symm.trans hDexMag)
  have hTokKey : accKey s (accPtr ACC_MEM_LO specs 6) = splTokenProgId := (hHdr 6 (by decide)).1.trans hMTok.1
  have hChecks : Checks s specs (bucket kind) :=
    ⟨hLayout.valid, hVLen ▸ Nat.le_refl _, fun r hr => hLayout.full r (hLt7 r hr),
     by
       have h := (hHdr 2 (by decide)).2.2.2.2.1
       simp only [List.getElem_cons_zero, List.getElem_cons_succ, hSg2, ↓reduceIte] at h
       exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0),
     fun r hr => by
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl | rfl | rfl | rfl
       · have h := (hHdr 0 (by decide)).2.2.2.2.2
         simp only [List.getElem_cons_zero, hWr0, ↓reduceIte] at h
         exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0)
       · have h := (hHdr 1 (by decide)).2.2.2.2.2
         simp only [List.getElem_cons_zero, List.getElem_cons_succ, hWr1, ↓reduceIte] at h
         exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0)
       · have h := (hHdr 3 (by decide)).2.2.2.2.2
         simp only [List.getElem_cons_zero, List.getElem_cons_succ, hWr3, ↓reduceIte] at h
         exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0)
       · have h := (hHdr 5 (by decide)).2.2.2.2.2
         simp only [List.getElem_cons_zero, List.getElem_cons_succ, hWr5, ↓reduceIte] at h
         exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0),
     fun r hr => match r, hr with
       | 0, _ => hImgDex.owner.trans (hDexOwn.trans hProgS.symm)
       | 1, _ => hImgMkt.owner.trans (hMktOwn.trans hProgS.symm),
     hImgDex.length hDexSz, hDexMagS, hImgMkt.length hMktSz, hMktMagS,
     ((hHdr 0 (by decide)).1.trans hMDex.1).trans ((mf.2.1.symm.trans hMktDex).symm.trans
       (rb_pubkey_of_mem (hImgMkt.data hMktSz) rMkt.span (off := Market.dexOff) (by decide))),
     hBktFacts.1.symm ▸ hPoolNz,
     ((hHdr 2 (by decide)).1.trans hMPool).trans hBktFacts.1.symm, hTokKey,
     ((hHdr 4 (by decide)).1.trans hMMint.1).trans ((df.2.2.2.1.symm.trans hDexMint).symm.trans
       (rb_pubkey_of_mem (hImgDex.data hDexSz) rDex.span (off := Dex.quoteMintOff) (by decide))),
     ((hHdr 5 (by decide)).1.trans hMVault.1).trans ((df.2.2.2.2.1.symm.trans hDexVault).symm.trans
       (rb_pubkey_of_mem (hImgDex.data hDexSz) rDex.span (off := Dex.vaultPdaOff) (by decide))),
     hImgMint.owner.trans hSpl.mintOwner, hImgV.owner.trans hSpl.srcOwner,
     hLayout.distinctKeys (hLt7 3 (by decide)) (hLt7 5 (by decide)) (by decide),
     hAmtS ▸ hPos, hAmtS ▸ hBktFacts.2.1.symm ▸ hBktFacts.2.2.2, hAmtS ▸ hBktFacts.2.2.1,
     hAmtS ▸ (rb_u64_of_mem (hImgDex.data hDexSz) rDex.span (off := Dex.vaultBalanceOff) (by decide)) ▸
       (df.2.2.2.2.2.1 ▸ hDexVBal)⟩
  have hElim := marshalCpiCalleeStateWith_elim hM
  have hLinkedS : s.linkedCalleeProgs = [pubkeyToBytes core] := (marshalCpiCalleeStateWith_linked hM).1
  have hNotLinkedSpl : ¬ s.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
    rw [hLinkedS]
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
    intro hEq
    exact hCoreSpl (pubkeyToBytes_injective hEq.symm)
  have hK0 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) = dex :=
    (hHdr 0 (by decide)).1.trans hMDex.1
  have hK4 : accKey s (accPtr ACC_MEM_LO specs 4) = mint := (hHdr 4 (by decide)).1.trans hMMint.1
  have hK5 : accKey s (accPtr ACC_MEM_LO specs 5) = vault := (hHdr 5 (by decide)).1.trans hMVault.1
  have hPay : Payment s specs :=
    ⟨hLayout.transfer (hLt7 6 (by decide)) (hLt7 5 (by decide)) (hLt7 4 (by decide)) (hLt7 3 (by decide))
      (hLt7 5 (by decide)) (by decide) hTokKey
      (by
        have h := (hHdr 5 (by decide)).2.2.2.2.2
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hWr5, ↓reduceIte] at h
        exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0))
      (by
        have h := (hHdr 3 (by decide)).2.2.2.2.2
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hWr3, ↓reduceIte] at h
        exact h.symm ▸ (by decide : (1 : UInt8) ≠ 0))
      hImgV hImgMint hImgDst (by
        rw [hK4, hK5, hAmtS,
          (rb_u8_of_mem (hImgDex.data hDexSz) (off := Dex.decimalsOff) (by decide)).symm, ← df.2.2.1]
        exact hSpl)
      (hElim.2.2.2.2.1.symm ▸ hTxAlloc) hNotLinkedSpl,
     by
       rw [hK0, (rb_u8_of_mem (hImgDex.data hDexSz) (off := Dex.vaultBumpOff) (by decide)).symm,
         ← df.2.1, hElim.2.2.2.1, hK5]
       exact hVaultPda,
     hK5.symm ▸ hVaultOff⟩
  exact ⟨hChecks, hPay⟩

/-- `CrossAudit.RealCoreSatisfiesWithdrawContract`: REAL `Percolator.Core.dispatch` satisfies
    the conditional `CoreAccepts` contract on Ops 9 / 25, debiting `dex`/`mkt`/`vault` and
    crediting `dest.splAmount` by exact `+payout`. -/
theorem real_core_satisfies_withdraw_contract : RealCoreSatisfiesWithdrawContract := by
  unfold RealCoreSatisfiesWithdrawContract CoreAccepts
  dsimp only
  intro c pid pool dex mkt dest mint vault core pay hCorePid hCoreSpl hCoreSys hPidSpl hPidSys
    hPos hPre mem inv iDex iMkt iPool iDest iMint iVault iTok hInfos hMetas hKeysNd hCl hProg hLen9
    hTag hAmt hPriv hLensIn hTxAlloc hPrivB hMDex hMMkt hMPool hMDest hMMint hMVault hMTok hTokSz
  let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
  let infos : List CpiAccountInfo := [iDex, iMkt, iPool, iDest, iMint, iVault, iTok]
  let fb : VerifyCpiFullHandler := fun m i => (defaultCpiHandler m i, none)
  have hReg : realCoreRegistry core core = some Core.dispatch := by simp [realCoreRegistry]
  obtain ⟨hRes, hResNd⟩ :=
    resolve_of_7 hInfos hMetas rfl hKeysNd hMDex.1 hMMkt.1 hMPool.1 hMDest.1 hMMint.1 hMVault.1 hMTok.1
  have hWrAll := hPrivB.1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hWrAll
  obtain ⟨hWr0, hWr1, hWr3, hWr5⟩ := hWrAll
  have hSg2 : cpiMetaAllowsSign mem inv iPool = true :=
    cpiCalleeIsSigner_implies_cpiMetaAllowsSign mem inv 2 iPool hPrivB.2
  have hGeom := cpiSlotsGeom_of_clean hCl
  have hSafe : isIndirectReentrancy inv [pid] core = false :=
    indirectReentrancy_false_of_not_mem inv (stack := []) (by simp)
  have hPol : CpiPolicyAgave core (linkedCore (realCoreRegistry core) 0 fb [core, pid] [pubkeyToBytes core]) :=
    CpiSlotEffect.stack_policy 0 [pubkeyToBytes core]
      (fun key hNot => by
        have hNe : key ≠ core := fun h => hNot (h ▸ List.mem_cons_self)
        simp [realCoreRegistry, hNe])
      (by simp [hCoreSpl.symm, hPidSpl.symm])
      (by simp [hCoreSys.symm, hPidSys.symm])
      (defaultCpiHandler_satisfies_cpiPolicyAgave core)
  have ⟨_, _, hDexSz, _, _, _, _, _, _, hMktSz, _, _, _, _, hSpl, _, _⟩ := hPre
  have hSizes : ∀ info ∈ inv.infos,
      info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧ info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    rw [hInfos] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hMDex.2.2.2.2.2.2.1.symm, hMDex.2.2.2.2.1 ▸ hDexSz ▸ by decide⟩
    · exact ⟨hMMkt.2.2.2.2.2.2.1.symm, hMMkt.2.2.2.2.1 ▸ hMktSz ▸ by decide⟩
    · exact ⟨hMPool.2.2.2.2.symm, hMPool.2.2.1⟩
    · exact ⟨hMDest.2.2.2.2.2.2.1.symm, hMDest.2.2.2.2.1 ▸ hSpl.dstSize ▸ by decide⟩
    · exact ⟨hMMint.2.2.2.2.2.2.1.symm, hMMint.2.2.2.2.1 ▸ hSpl.mintSize ▸ by decide⟩
    · exact ⟨hMVault.2.2.2.2.2.2.1.symm, hMVault.2.2.2.2.1 ▸ hSpl.srcSize ▸ by decide⟩
    · exact ⟨hMTok.2.2.2.2.2.2.1.symm, hTokSz⟩
  have hInputs := real_core_withdraw_inputs (pid := pid) hCoreSpl hPos hPre hRes hResNd hCl hLen9 hAmt hTxAlloc
    hWr0 hWr1 hWr3 hWr5 hSg2 hMDex hMMkt hMPool.1 hMDest hMMint hMVault hMTok
  obtain ⟨prop, hLensOut, hOk, hCommit, hGrowth, _⟩ :=
    Percolator.Verify.PromiseCoreDebitFwd.invoke (reg := realCoreRegistry core) (d := 0) (fb := fb) (caller := pid)
      (pid := core) (stack := []) (linked := [pubkeyToBytes core]) (k := kind)
      hReg hProg hPriv hPol hLen9 hTag hRes hInfos hResNd hGeom hSafe (by simp) hSizes hInputs
  have hMarshalBounds : CpiCalleeMarshalBounds mem inv :=
    CpiSlotEffect.marshal_bounds hRes hResNd (by simp) (hLen9 ▸ by decide) (fun i hi => (hSizes i (hInfos.symm ▸ hi)).2)
  obtain ⟨s, hM⟩ : ∃ s, marshalCpiCalleeStateWith core mem inv
      (fun m i => (depthCpiFullHandler (realCoreRegistry core) 1 fb [core, pid] [pubkeyToBytes core] m i).1)
      [pubkeyToBytes core]
      (fun m i => (depthCpiFullHandler (realCoreRegistry core) 1 fb [core, pid] [pubkeyToBytes core] m i).2) =
      some s := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr hMarshalBounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨hChecks, hPay⟩ := hInputs s hM
  obtain ⟨t, hOkT, hDataOnly, hXferFr, hVBal, hDBal⟩ :=
    Percolator.Verify.PromiseCoreDebitFwd.linked_paid_exact (reg := realCoreRegistry core) (d := 0) (fb := fb)
      (caller := pid) (pid := core) (stack := []) (linked := [pubkeyToBytes core]) (k := kind)
      hRes hResNd hReg hProg hSafe hPriv hM hPol hLen9 hTag hChecks hPay
  have hPropEq : prop = commitCpiCalleeWritable mem inv t :=
    congrArg Prod.snd (hOk.symm.trans hOkT)
  have hCpiEq : realCoreCpi pid core mem inv = (0, prop) := hOk
  change (realCoreCpi pid core mem inv).1 = 0 ∧ _
  rw [hCpiEq]
  dsimp only
  let specs := cpiCalleeAccSpecs mem inv
  have hAmtS : s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = pay := by
    have hLen9Nat : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hLen9
    rw [← memReadU64_eq_readU64]
    refine (CpiReadback.word_of_bytes (off := 1) fun k hk => ?_).trans hAmt
    exact marshalCpiCalleeState_ix_byte hM (off := 1 + k) (by omega)
  have hVLen : specs.length = 7 := by simp [specs, cpiCalleeAccSpecs_length hRes]
  have hHdr (r : Nat) (hr : r < 7) := cpi_hdr_fields_of_marshal hM hRes hResNd (j := r) (by simpa [infos] using hr)
  have hVal := hChecks.valid
  have hNdS := hChecks.nd
  have hLenS := hChecks.len
  have hRB (r : Nat) (hr : r < 7) (hWr : cpiMetaAllowsWrite mem inv (infos[r]'(by simpa [infos] using hr)) = true) :=
    commitCpiCalleeWritable_slot_readback (cs' := t) hRes hResNd hGeom (i := r) (by simpa [infos] using hr) hWr
  have hTHdr (r : Nat) (hr : r < 7) := dataByte_preserves_hdr hVal hDataOnly (j := r) (hVLen.symm ▸ hr) (hNdS r hr)
  have hDataU64 (r : Nat) (hr : r < 7)
      (hWr : cpiMetaAllowsWrite mem inv (infos[r]'(by simpa [infos] using hr)) = true)
      (off : UInt64) (hFit : off.toNat + 8 ≤ (infos[r]'(by simpa [infos] using hr)).dataLen.toNat) :
      memReadU64 prop ((infos[r]'(by simpa [infos] using hr)).dataPtr + off) =
        t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs r) + off) := by
    rw [hPropEq]
    exact commitCpiCalleeWritable_slot_data_u64 hRes hResNd hGeom (i := r) (by simpa [infos] using hr) hWr hFit
  have hBal (r : Nat) (hr : r < 7)
      (hWr : cpiMetaAllowsWrite mem inv (infos[r]'(by simpa [infos] using hr)) = true)
      (off sz : UInt64) (acct : ChainAcct) (key : Pubkey)
      (hMatch : CpiInfoMatches mem (infos[r]'(by simpa [infos] using hr)) key acct)
      (hSz : acct.data.size = sz.toNat) (hFit : off.toNat + 8 ≤ sz.toNat)
      (bal : UInt64) (hWord : t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs r) + off) = bal) :
      CpiBalOk prop (infos[r]'(by simpa [infos] using hr)) off sz acct.lamports bal := by
    have hSzU : (infos[r]'(by simpa [infos] using hr)).dataLen = sz := by
      rw [hMatch.2.2.2.2.1, hSz, UInt64.ofNat_toNat]
    have hFitI : off.toNat + 8 ≤ (infos[r]'(by simpa [infos] using hr)).dataLen.toNat := hSzU ▸ hFit
    obtain ⟨rbLam, rbInf, rbLen, -, -⟩ := hRB r hr hWr
    obtain ⟨tLam, tLen⟩ := hTHdr r hr
    refine ⟨(hDataU64 r hr hWr off hFitI).trans hWord, ?_, ?_, ?_⟩
    · rw [hPropEq, rbInf, tLen, (hHdr r hr).2.2.2.1, hSzU]
    · rw [hPropEq, rbLen, tLen, (hHdr r hr).2.2.2.1, hSzU]
    · rw [hPropEq, rbLam, tLam, (hHdr r hr).2.2.1, hMatch.2.2.2.1]
  have hImgDex := accountImage_of_marshal hM hRes hResNd (j := 0) (by simp) hMDex
    (hCl.1 _ (by simp)) (hDexSz ▸ by decide)
  have hImgMkt := accountImage_of_marshal hM hRes hResNd (j := 1) (by simp) hMMkt
    (hCl.1 _ (by simp)) (hMktSz ▸ by decide)
  have hImgDst := accountImage_of_marshal hM hRes hResNd (j := 3) (by simp) hMDest
    (hCl.1 _ (by simp)) (hSpl.dstSize ▸ by decide)
  have hImgV := accountImage_of_marshal hM hRes hResNd (j := 5) (by simp) hMVault
    (hCl.1 _ (by simp)) (hSpl.srcSize ▸ by decide)
  have hStg0 := threeDebitStaged_mem_slot0 hVal hLenS hNdS hChecks.dexSize hChecks.marketSize
    (bucket kind).cashFits (bucket kind).totalFits (by decide) (bucket kind).afterVault
  have hStg1 := threeDebitStaged_mem_slot1 hVal hLenS hNdS hChecks.dexSize hChecks.marketSize
    (bucket kind).cashFits (bucket kind).totalFits (off0b := Dex.vaultBalanceOff) (by decide)
  have hD3 := hImgDst.length (n := 165) hSpl.dstSize
  have hD5 := hImgV.length (n := 165) hSpl.srcSize
  have hStgDst : splBalance (debitStaged s specs (bucket kind)) (accPtr ACC_MEM_LO specs 3) =
      (c.acctOrEmpty dest).splAmount := by
    have hReg3 := CpiSlotEffect.record hVal (Nat.lt_of_lt_of_le (by decide : 3 < 7) hLenS)
      (hNdS 3 (by decide)) (UInt64.le_of_eq hD3.symm)
    have hEq3 : splBalance (debitStaged s specs (bucket kind)) (accPtr ACC_MEM_LO specs 3) =
        splBalance s (accPtr ACC_MEM_LO specs 3) := by
      unfold splBalance
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiReadback.word_of_bytes (off := SPL_TOKEN_AMOUNT_OFF) fun k hk => ?_
      exact threeDebitStaged_mem_other hVal hLenS hNdS hChecks.dexSize hChecks.marketSize
        (bucket kind).cashFits (bucket kind).totalFits (off0b := Dex.vaultBalanceOff) (by decide)
        (j := 3) (by decide) (by decide) (by decide) hD3 (off := SPL_TOKEN_AMOUNT_OFF.toNat + k) (by
          have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
          have h165 : (165 : UInt64).toNat = 165 := rfl
          omega)
    rw [hEq3]
    unfold splBalance ChainAcct.splAmount
    exact (rb_u64_of_mem (hImgDst.data (n := 165) hSpl.dstSize) hReg3.span (off := 64) (by decide)).symm
  have hStgV : splBalance (debitStaged s specs (bucket kind)) (accPtr ACC_MEM_LO specs 5) =
      (c.acctOrEmpty vault).splAmount := by
    have hReg5 := CpiSlotEffect.record hVal (Nat.lt_of_lt_of_le (by decide : 5 < 7) hLenS)
      (hNdS 5 (by decide)) (UInt64.le_of_eq hD5.symm)
    have hEq5 : splBalance (debitStaged s specs (bucket kind)) (accPtr ACC_MEM_LO specs 5) =
        splBalance s (accPtr ACC_MEM_LO specs 5) := by
      unfold splBalance
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiReadback.word_of_bytes (off := SPL_TOKEN_AMOUNT_OFF) fun k hk => ?_
      exact threeDebitStaged_mem_other hVal hLenS hNdS hChecks.dexSize hChecks.marketSize
        (bucket kind).cashFits (bucket kind).totalFits (off0b := Dex.vaultBalanceOff) (by decide)
        (j := 5) (by decide) (by decide) (by decide) hD5 (off := SPL_TOKEN_AMOUNT_OFF.toNat + k) (by
          have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
          have h165 : (165 : UInt64).toNat = 165 := rfl
          omega)
    rw [hEq5]
    unfold splBalance ChainAcct.splAmount
    exact (rb_u64_of_mem (hImgV.data (n := 165) hSpl.srcSize) hReg5.span (off := 64) (by decide)).symm
  have hSlotPres (r : Nat) (hr : r < 7) (hNe5 : r ≠ 5) (hNe3 : r ≠ 3) {sz off : UInt64}
      (hLenR : s.readU64 (accPtr ACC_MEM_LO specs r + ABI.accDataLenOffset) = sz)
      (hFit : off.toNat + 8 ≤ sz.toNat) :
      t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs r) + off) =
        (debitStaged s specs (bucket kind)).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs r) + off) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiReadback.word_of_bytes (off := off) fun k hk => ?_
    exact transferBalanceWrites_disj_other hVal
      (Nat.lt_of_lt_of_le (by decide : 5 < 7) hLenS) (Nat.lt_of_lt_of_le (by decide : 3 < 7) hLenS)
      (Nat.lt_of_lt_of_le hr hLenS) (hNdS 5 (by decide)) (hNdS 3 (by decide)) (hNdS r hr)
      (by
        rw [hD5]
        decide)
      (by
        rw [hD3]
        decide)
      hXferFr hNe5 hNe3 hLenR (by omega)
  have hCashOff : (if kind == 0 then MktOff.insurance else MktOff.buffer) = (bucket kind).cash := by
    unfold bucket insurance buffer
    by_cases hk0 : kind == 0
    · simp [hk0, MktOff.insurance, Market.insuranceOff]
    · simp [hk0, MktOff.buffer, Market.bufferOff]
  have hTotOff : (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer) = (bucket kind).total := by
    unfold bucket insurance buffer
    by_cases hk0 : kind == 0
    · simp [hk0, DexOff.totalInsurance, Dex.totalInsuranceOff]
    · simp [hk0, DexOff.totalBuffer, Dex.totalBufferOff]
  have hReg0 := CpiSlotEffect.record hVal (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLenS)
    (hNdS 0 (by decide)) (UInt64.le_of_eq hChecks.dexSize.symm)
  have hReg1 := CpiSlotEffect.record hVal (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLenS)
    (hNdS 1 (by decide)) (UInt64.le_of_eq hChecks.marketSize.symm)
  have hMktWord : t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + (bucket kind).cash) =
      byteArrayReadU64 (c.acctOrEmpty mkt).data (bucket kind).cash.toNat - pay := by
    rw [hSlotPres 1 (by decide) (by decide) (by decide) hChecks.marketSize (bucket kind).cashFits]
    unfold debitStaged
    rw [hStg1.1, hAmtS, (rb_u64_of_mem (hImgMkt.data hMktSz) hReg1.span (bucket kind).cashFits).symm]
  have hDexTotWord : t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + (bucket kind).total) =
      byteArrayReadU64 (c.acctOrEmpty dex).data (bucket kind).total.toNat - pay := by
    rw [hSlotPres 0 (by decide) (by decide) (by decide) hChecks.dexSize (bucket kind).totalFits]
    unfold debitStaged
    rw [hStg0.1, hAmtS, (rb_u64_of_mem (hImgDex.data hDexSz) hReg0.span (bucket kind).totalFits).symm]
  have hDexVBalWord : t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBalanceOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - pay := by
    rw [hSlotPres 0 (by decide) (by decide) (by decide) hChecks.dexSize (by decide)]
    unfold debitStaged
    rw [hStg0.2.1, hAmtS,
      (rb_u64_of_mem (hImgDex.data hDexSz) hReg0.span (off := Dex.vaultBalanceOff) (by decide)).symm]
    rfl
  refine ⟨rfl, hLensOut, hCommit, by
      rw [hGrowth]
      decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact hBal 3 (by decide) hWr3 64 165 (c.acctOrEmpty dest) dest hMDest hSpl.dstSize (by decide) _
      (by
        change splBalance t (accPtr ACC_MEM_LO specs 3) = (c.acctOrEmpty dest).splAmount + pay
        rw [hDBal, hStgDst, hAmtS])
  · exact hBal 5 (by decide) hWr5 64 165 (c.acctOrEmpty vault) vault hMVault hSpl.srcSize (by decide) _
      (by
        change splBalance t (accPtr ACC_MEM_LO specs 5) = (c.acctOrEmpty vault).splAmount - pay
        rw [hVBal, hStgV, hAmtS])
  · rw [hCashOff]
    exact hBal 1 (by decide) hWr1 (bucket kind).cash Market.size (c.acctOrEmpty mkt) mkt hMMkt hMktSz
      (bucket kind).cashFits _ hMktWord
  · rw [hTotOff]
    exact hBal 0 (by decide) hWr0 (bucket kind).total Dex.size (c.acctOrEmpty dex) dex hMDex hDexSz
      (bucket kind).totalFits _ hDexTotWord
  · exact (hDataU64 0 (by decide) hWr0 DexOff.vaultBalance (by
      change DexOff.vaultBalance.toNat + 8 ≤ iDex.dataLen.toNat
      rw [hMDex.2.2.2.2.1, hDexSz]
      decide)).trans hDexVBalWord

/-- `CrossAudit.RealCoreWithdrawLive`: universal paying `Op 2 Withdraw` liveness instantiated
    with REAL `Percolator.Core.dispatch`. -/
theorem real_core_withdraw_live : RealCoreWithdrawLive := by
  intro c pid pool receipt owner dex mkt dest mint vault core burn
    ms p0 r0 payout cpi linked
    hCorePid hCoreSpl hCoreSys hPidSpl hPidSys hS hLive hPB hRB hPos hLe hSh hCd hDel hPosP
  exact withdraw_live c pid pool receipt owner dex mkt dest mint vault splTokenProgId core burn
    cpi linked
    hS hLive hPB hRB hPos hLe hSh hCd hDel
    (fun hp => by
      obtain ⟨hNE, hPda, hOff, hPre⟩ := hPosP hp
      exact ⟨rfl, hNE, hPda, hOff, List.mem_cons_self, hPre,
        real_core_satisfies_withdraw_contract c pid pool dex mkt dest mint vault core
          payout hCorePid hCoreSpl hCoreSys hPidSpl hPidSys⟩)

/-- `CrossAudit.RealCoreDelayedExitLive`: universal 2-tx `Op 4 RequestWithdraw -> slot2 -> Op 2
    Withdraw` liveness instantiated with REAL `Percolator.Core.dispatch`. -/
theorem real_core_delayed_exit_live : RealCoreDelayedExitLive := by
  intro c pid pool receipt owner dex mkt dest mint vault core req slot2
    reqMs wdMs p0 r0 c2 payout cpi linked
    hCorePid hCoreSpl hCoreSys hPidSpl hPidSys hSReq hLReq hSWd hLWd hPB hRB
    hDel hPend0 hPos hLe hSh hCapFit hSlFit hSl2 hCd hPosP
  exact delayed_exit_live c pid pool receipt owner dex mkt dest mint vault splTokenProgId core req slot2
    cpi linked
    hSReq hLReq hSWd hLWd hPB hRB hDel hPend0 hPos hLe hSh hCapFit hSlFit hSl2 hCd
    (fun hp => by
      obtain ⟨hNE, hPda, hOff, hPre⟩ := hPosP hp
      exact ⟨rfl, hNE, hPda, hOff, List.mem_cons_self, hPre,
        real_core_satisfies_withdraw_contract c2 pid pool dex mkt dest mint vault core payout
          hCorePid hCoreSpl hCoreSys hPidSpl hPidSys⟩)

/-- `CrossAudit.DelayedExitLiveRealCoreNV`: concrete outer-existential Audit witness executing
    REAL `Percolator.Core.dispatch` through `DelayedExitLive` (with `insFronted = 2_000 > 0`)
    and paying exact `+2_500` into `dest.splAmount`. -/
theorem delayed_exit_live_real_core_nv : DelayedExitLiveRealCoreNV := by
  have hDelPos : 0 < (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).delay := by
    rw [del_pool_acct]
    decide +kernel
  have hPend0 : (InsReceiptView.readBytes (cpiDelayedChain.acctOrEmpty insReceiptKey).data).pending = 0 := by
    rw [del_rec_acct]
    decide +kernel
  have hReqLe :
      (500 : UInt64) ≤ (InsReceiptView.readBytes (cpiDelayedChain.acctOrEmpty insReceiptKey).data).shares := by
    rw [del_rec_acct]
    decide +kernel
  have hShLe : (InsReceiptView.readBytes (cpiDelayedChain.acctOrEmpty insReceiptKey).data).shares ≤
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).totalShares := by
    rw [del_pool_acct, del_rec_acct]
    decide +kernel
  have hCapFit : floorMulDivNat (500 : UInt64).toNat (insPoolNav cpiDelayedChain insPoolKey insMktKey).toNat
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).totalShares.toNat < 2 ^ 64 := by
    unfold insPoolNav
    rw [del_pool_acct, del_mkt_acct]
    decide +kernel
  have hSlFit : cpiDelayedChain.slot.toNat +
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).delay.toNat < 2 ^ 64 := by
    rw [del_pool_acct]
    decide +kernel
  have hSl2 : cpiDelayedChain.slot +
      (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).delay ≤ 180 := by
    rw [del_pool_acct]
    decide +kernel
  have hCd : 0 < (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).cooldown →
      (InsReceiptView.readBytes (cpiDelayedChain.acctOrEmpty insReceiptKey).data).depositSlot.toNat +
        (InsPoolView.readBytes (cpiDelayedChain.acctOrEmpty insPoolKey).data).cooldown.toNat ≤
      (180 : UInt64).toNat := by
    intro h
    rw [del_pool_acct] at h
    exact absurd h (by decide +kernel)
  have hPayPos : 0 < insWithdrawPayout { runIns cpiDelayedChain insPid
      (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey) [insOwnerKey]
      (requestWithdrawIx 500) with slot := 180 } insPoolKey insReceiptKey insMktKey 500 := by
    rw [del_step1_frame.1]
    decide
  have hFrPos : 0 < (Market.readBytes (cpiDelayedChain.acctOrEmpty insMktKey).data).insFronted := by
    rw [del_mkt_acct]
    decide +kernel
  have hSReq := delayed_setup (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey)
    (requestWithdrawIx 500) (by decide) (by decide) (by decide)
  have hLReq := delayed_live (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey)
  have hSWd := delayed_setup
    (withdrawMetas insPoolKey insReceiptKey insOwnerKey insDexKey insMktKey insUserTokKey insMintKey
      insVaultKey splTokenProgId insCoreProgKey)
    (withdrawIx 500) (by decide) (by decide) (by decide)
  have hLWd := delayed_live
    (withdrawMetas insPoolKey insReceiptKey insOwnerKey insDexKey insMktKey insUserTokKey insMintKey
      insVaultKey splTokenProgId insCoreProgKey)
  have hRes := real_core_delayed_exit_live cpiDelayedChain insPid insPoolKey insReceiptKey insOwnerKey
    insDexKey insMktKey insUserTokKey insMintKey insVaultKey insCoreProgKey 500 180
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hSReq hLReq hSWd hLWd del_poolBound del_recBound
    hDelPos hPend0 (by decide) hReqLe hShLe hCapFit hSlFit hSl2 hCd
    (fun _ => by
      have hO := del_step1_frame.2
      have hNE : NonExec4 { runIns cpiDelayedChain insPid
          (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey) [insOwnerKey]
          (requestWithdrawIx 500) with slot := 180 } insDexKey insMktKey insUserTokKey insVaultKey := by
        unfold NonExec4
        rw [hO insDexKey (by decide), hO insMktKey (by decide),
          hO insUserTokKey (by decide), hO insVaultKey (by decide),
          del_dex_acct, del_mkt_acct, del_dest_acct, del_vault_acct]
        exact ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨hNE, ?_, insPoolKey_offCurve, ?_⟩
      · rw [hO insPoolKey (by decide)]
        exact del_pda
      · rw [del_step1_frame.1]
        exact del_coreWithdrawPre)
  exact ⟨cpiDelayedChain, insPid, insPoolKey, insReceiptKey, insOwnerKey, insDexKey, insMktKey,
    insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500, 180,
    by decide, by decide, by decide,
    hSReq, hLReq, hSWd, hLWd,
    hDelPos, hPend0, by decide, hSl2, hPayPos, hFrPos, hRes.1, hRes.2.1, hRes.2.2⟩

/-- Master bundle proving all 6 `CrossAudit.RealCoreExitPromises`. -/
theorem real_core_exit_complete : RealCoreExitPromises := by
  unfold RealCoreExitPromises
  exact ⟨real_core_satisfies_withdraw_contract, real_core_no_forge_pid,
    real_core_ins_owned_typed_preserved, real_core_withdraw_live,
    real_core_delayed_exit_live, delayed_exit_live_real_core_nv⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."

end Percolator.Insurance.Proofs
