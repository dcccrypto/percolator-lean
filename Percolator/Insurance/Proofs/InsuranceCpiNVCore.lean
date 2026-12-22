import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Core.Proofs.Cash
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceCpiNVCore

Real `Percolator.Core.dispatch` Op 8 (`DepositInsurance`) + real `defaultCpiHandler` SPL Token v1
forward witness on `cpiDepositZeroChain`, backing `DepositZeroDilutionAndBooksNV`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.Core.Impl Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Core.Proofs
open Percolator.Verify.AbstractVaultSpecs
open Percolator.Insurance.Audit Percolator.Insurance.Abi

private theorem core_mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey}
    {a : ChainAcct} (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hMem := List.mem_of_find?_eq_some hFind
  have hMap := List.mem_map.mp hMem
  obtain ⟨orig, hOrig, hPair⟩ := hMap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hEqOrig : orig = a := by
    cases orig
    exact hEq
  exact hEqOrig ▸ hOrig

private abbrev depCoreMs : List TxAccMeta :=
  coreDepositMetas insDexKey insMktKey insOwnerKey insUserTokKey insMintKey
    insVaultKey splTokenProgId

private theorem depCore_localSetup :
    LocalTxSetup cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := core_mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem depCore_vaultLive :
    Percolator.Core.Audit.VaultLive cpiDepositZeroChain depCoreMs := by
  refine ⟨fun k _ a ha => ?_, fun k _ a ha hOwn hSz hNat => ?_⟩
  · have hMem := core_mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]
  · have hMem := core_mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hNat (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)

private theorem depCore_splFacts :
    SplTransferFacts
      (mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
      (mkSplMintAcct insMintKey 6)
      (mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000)
      insMintKey insOwnerKey 5_000 6 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by decide +kernel), ?_, ?_, rfl, rfl⟩
  all_goals decide +kernel

private theorem depCore_dex_acct :
    cpiDepositZeroChain.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000 := rfl

private theorem depCore_mkt_acct :
    cpiDepositZeroChain.acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := rfl

private theorem depCore_src_acct :
    cpiDepositZeroChain.acctOrEmpty insUserTokKey =
      mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl

private theorem depCore_mint_acct :
    cpiDepositZeroChain.acctOrEmpty insMintKey = mkSplMintAcct insMintKey 6 := rfl

private theorem depCore_vault_acct :
    cpiDepositZeroChain.acctOrEmpty insVaultKey =
      mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem depCore_dispatch_ok_gen (c : Chain)
    (S : LocalTxSetup c depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey)
    (hADex0 : c.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000)
    (hASt0 : c.acctOrEmpty insMktKey = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0)
    (hASrc0 : c.acctOrEmpty insUserTokKey = mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
    (hAMint0 : c.acctOrEmpty insMintKey = mkSplMintAcct insMintKey 6)
    (hAVault0 : c.acctOrEmpty insVaultKey = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
      .ok () t := by
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
      handleDepositInsurance ACC_MEM_LO
        (serializeTx c depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) := by
    have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S (by decide)
    change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre =
      handleDepositInsurance ACC_MEM_LO S.slots.sPre
    rw [hR, show byteArrayRead (coreDepositIx 5_000) 0 = IxOp.depositInsurance by decide]
    rfl
  rw [hDisp]
  unfold handleDepositInsurance depositInsuranceHandler
  let idx : VaultSlot → Fin depCoreMs.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs c depCoreMs [insOwnerKey]
    (coreDepositIx 5_000) insCoreProgKey idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hIxFit : (coreDepositIx 5_000).size < 2 ^ 64 := by decide
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat (coreDepositIx 5_000).size).toNat = (coreDepositIx 5_000).size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hBound := depositHandler_bounded Market.size MAGIC_MARKET Market.dexOff
    Market.insuranceOff Dex.totalInsuranceOff true
    (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have hPerf := (depositHandler Market.size MAGIC_MARKET Market.dexOff
    Market.insuranceOff Dex.totalInsuranceOff true).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  have hADex : x.acct .dex = mkCpiDexAcct 10_000 10_000 := hADex0
  have hASt : x.acct .state = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := hASt0
  have hAMint : x.acct .mint = mkSplMintAcct insMintKey 6 := hAMint0
  have hAVault : x.acct .vault = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := hAVault0
  have hEv : (depositHandler Market.size MAGIC_MARKET Market.dexOff
      Market.insuranceOff Dex.totalInsuranceOff true).eval x 0 =
      .ok (⟨5_000, 10_000, 10_000, 10_000, 6⟩, (15_000, 15_000, 15_000),
        [(Market.insuranceOff, 15_000)],
        [(Dex.totalInsuranceOff, 15_000), (Dex.vaultBalanceOff, 15_000)]) := by
    rw [depositHandler_eval_ok_iff]
    rw [hADex, hASt, hAMint, hAVault]
    dsimp only [x, Query.inputs, idx, vaultIndex, vaultSlotFin, depCoreMs, coreDepositMetas]
    refine ⟨by decide, by decide, by decide, by decide,
      fun _ => ⟨by decide, by decide⟩,
      rfl,
      by
        simp only [mkCpiDexAcct, size_patchFieldList]
        decide,
      by
        simp only [mkCpiDexAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
        decide,
      rfl,
      by
        simp only [mkCpiMktAcct, size_patchFieldList]
        decide,
      by
        simp only [mkCpiMktAcct, byteArrayReadU32, byteArrayRead_patchFieldList]
        decide,
      by decide,
      by
        simp only [mkCpiMktAcct, byteArrayReadPubkey, byteArrayReadU64,
          byteArrayReadU32, byteArrayRead_patchFieldList]
        decide,
      Or.inl rfl,
      by
        simp only [mkCpiDexAcct, byteArrayReadPubkey, byteArrayReadU64,
          byteArrayReadU32, byteArrayRead_patchFieldList]
        decide,
      by
        simp only [mkCpiDexAcct, byteArrayReadPubkey, byteArrayReadU64,
          byteArrayReadU32, byteArrayRead_patchFieldList]
        decide,
      rfl, rfl, by decide,
      fun _ => Or.inl (by
        simp only [mkCpiMktAcct, byteArrayRead_patchFieldList]
        decide),
      by
        simp only [DepositRead.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change (5_000 : UInt64) = byteArrayReadU64 (coreDepositIx 5_000) 1
          decide +kernel
        · simp only [mkCpiMktAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide
        · simp only [mkCpiDexAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide
        · simp only [mkCpiDexAcct, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
          decide
        · simp only [mkCpiDexAcct, byteArrayRead_patchFieldList]
          decide,
      by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
  rw [hEv] at hPerf
  have hA0 : S.slots.acct (idx .dex) = mkCpiDexAcct 10_000 10_000 := hADex0
  have hA1 : S.slots.acct (idx .state) = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := hASt0
  have hA3 : S.slots.acct (idx .tok) = mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 :=
    hASrc0
  have hA4 : S.slots.acct (idx .mint) = mkSplMintAcct insMintKey 6 := hAMint0
  have hA5 : S.slots.acct (idx .vault) = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 :=
    hAVault0
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.insuranceOff) 15_000 :=
    ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + Dex.totalInsuranceOff) 15_000 :=
    ⟨_, rfl⟩
  obtain ⟨sMid, hsMid⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 15_000 :=
    ⟨_, rfl⟩
  have hp1 : s1 = { S.slots.sPre with mem := s1.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_plain hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs2, hp1]
  have hp3 : sMid = { S.slots.sPre with mem := sMid.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hsMid, hp2]
  have hDexSz : Dex.size.toNat ≤ (S.slots.acct (idx .dex)).data.size := by
    rw [hA0]
    simp only [mkCpiDexAcct, size_patchFieldList]
    decide
  have hStSz : Market.size.toNat ≤ (S.slots.acct (idx .state)).data.size := by
    rw [hA1]
    simp only [mkCpiMktAcct, size_patchFieldList]
    decide
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [idx .state]) :=
    hs1 ▸ writeU64_dirty_step S (k := idx .state) hStSz (by decide)
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hs2 ▸ writeU64_dirty_step S (k := idx .dex) hDexSz (by decide)
  have hf3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hsMid ▸ writeU64_dirty_step S (k := idx .dex) hDexSz (by decide)
  have hFw : MemStackOr S.slots.sPre sMid (TxCommitFrame.dirtyData S.slots [idx .state, idx .dex]) :=
    LeanSVM.Verify.SlotFrameAuto.writes_join hf1 (hf2.trans_same hf3)
  have hTI := S.transferInputs (tok := idx .tokProg) (src := idx .tok)
    (mint := idx .mint) (dst := idx .vault) (auth := idx .auth)
    (by
      simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
      decide)
    (S.metaWritable (idx .tok) rfl) (S.metaWritable (idx .vault) rfl)
    hA3 hA4 hA5 depCore_splFacts
  have hJ := transferInputs_canonical_after S hTI
    (by
      rw [hA3]
      rfl)
    (by
      rw [hA5]
      rfl)
    hp3 hFw (by
      intro i hi hMem
      simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false]
        at hi hMem
      rcases hi with h | h | h | h | h
      all_goals rcases hMem with hm | hm
      all_goals exact absurd (h.symm.trans hm) (by decide))
  have hAuthSig : SplTokenSpecs.accCallerSigner sMid (S.slots.slotPtr 2) = true := by
    have hPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hp3]
    have hMem2 : sMid.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFw (S.nonDup (idx .auth)))
        (S.slots.slotPtr 2 + ABI.accIsSignerOffset) (by
          have hSpan : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := hJ.authoritySpan.2
          have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    unfold SplTokenSpecs.accCallerSigner
    rw [hPriv, hMem2]
    exact S.accCallerSigner (i := idx .auth) (List.mem_singleton_self _)
  have hRoom : StackRoom sMid 377 := by
    have hR : StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds hJ hRoom hAuthSig
  refine ⟨t, ?_⟩
  unfold runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7)
    fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hRunEq :
      (depositHandler Market.size MAGIC_MARKET Market.dexOff
        Market.insuranceOff Dex.totalInsuranceOff true).run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1
            | .auth => S.slots.slotPtr 2 | .tok => S.slots.slotPtr 3
            | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
      (depositHandler Market.size MAGIC_MARKET Market.dexOff
        Market.insuranceOff Dex.totalInsuranceOff true).run (pure 0) cur S.slots.sPre := by
    congr 2
    dsimp only [cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
    congr 1
    funext i
    cases i
    all_goals rfl
  refine hRunEq.trans ?_
  dsimp only [Query.CpiUpdate2.Performs] at hPerf
  rw [hPerf]
  dsimp only [depositHandler, splAfter, SplTransferCall.after, depositSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil]
  have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
  have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
  rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hsMid]
  exact eXfer.run

private theorem depCore_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cpiDepositZeroChain depCoreMs [insOwnerKey] (coreDepositIx 5_000) insCoreProgKey) =
      .ok () t :=
  depCore_dispatch_ok_gen cpiDepositZeroChain depCore_localSetup
    depCore_dex_acct depCore_mkt_acct depCore_src_acct depCore_mint_acct depCore_vault_acct

private theorem mkt_ins_of_eq {m m0 : Market} {a : UInt64}
    (h : m = { m0 with insurance := m0.insurance + a }) : m.insurance = m0.insurance + a :=
  congrArg Market.insurance h

private theorem dex_ti_of_eq {d d0 : Dex} {a : UInt64}
    (h : d = { d0 with vaultBalance := d0.vaultBalance + a, totalInsurance := d0.totalInsurance + a }) :
    d.totalInsurance = d0.totalInsurance + a :=
  congrArg Dex.totalInsurance h

private theorem dex_vb_of_eq {d d0 : Dex} {a : UInt64}
    (h : d = { d0 with vaultBalance := d0.vaultBalance + a, totalInsurance := d0.totalInsurance + a }) :
    d.vaultBalance = d0.vaultBalance + a :=
  congrArg Dex.vaultBalance h

/-- Real compiled `Percolator.Core.dispatch` runner (kept strictly in cross-program `Proofs/`). -/
abbrev runCoreStd (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Chain :=
  executeChainTxn c corePid Percolator.Core.dispatch ms sg ix

abbrev coreStdOk (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix corePid))

/-- Real `Percolator.Core.dispatch` Op 8 (`DepositInsurance`) + real SPL Token v1 settlement on
    `cpiDepositZeroChain`, mutating `mkt`, `dex`, `srcTok`, and `vault`. -/
theorem depCore_settled :
    coreStdOk cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey] (coreDepositIx 5_000) = true ∧
    ∃ m' d' src' v',
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insMktKey = some m' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insDexKey = some d' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insUserTokKey = some src' ∧
      (runCoreStd cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
        (coreDepositIx 5_000)).accts insVaultKey = some v' ∧
      (Market.readBytes m'.data).insurance =
        (Market.readBytes (cpiDepositZeroChain.acctOrEmpty insMktKey).data).insurance + 5_000 ∧
      (Dex.readBytes d'.data).totalInsurance =
        (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).totalInsurance + 5_000 ∧
      (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes (cpiDepositZeroChain.acctOrEmpty insDexKey).data).vaultBalance + 5_000 ∧
      src'.splAmount = (cpiDepositZeroChain.acctOrEmpty insUserTokKey).splAmount - 5_000 ∧
      v'.splAmount = (cpiDepositZeroChain.acctOrEmpty insVaultKey).splAmount + 5_000 := by
  obtain ⟨tCore, hCoreRun⟩ := depCore_dispatch_ok
  have hCoreOk : coreStdOk cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey]
      (coreDepositIx 5_000) = true := by
    unfold coreStdOk LeanSVM.Verify.HandlerContract.Contract.succeeded
    rw [hCoreRun]
  have hBook := Percolator.Core.Proofs.depositInsuranceBooksAndSolvency_proved
    cpiDepositZeroChain insCoreProgKey depCoreMs [insOwnerKey] (coreDepositIx 5_000)
    depCore_localSetup depCore_vaultLive (by decide) (by decide) (by decide) hCoreOk
  obtain ⟨dex, mkt, depositor, srcTok, mint, vault, tok, rest, d', m', hMs,
    _, _, _, _, _, _, hd', hdRead, _, hm', hmRead, _, hSpl⟩ := hBook
  have hKeys : dex.key = insDexKey ∧ mkt.key = insMktKey ∧ srcTok.key = insUserTokKey ∧
      vault.key = insVaultKey ∧ tok.key = splTokenProgId := by
    simp only [depCoreMs, coreDepositMetas, List.cons.injEq] at hMs
    rcases hMs with ⟨rfl, rfl, _, rfl, _, rfl, rfl, _⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases hKeys with ⟨hDexK, hMktK, hSrcK, hVaultK, hTokK⟩
  rw [hDexK] at hd' hdRead
  rw [hMktK] at hm' hmRead
  obtain ⟨_, ⟨⟨src', hsrc', _, hsrcAmt⟩, ⟨v', hv', _, hvAmt⟩⟩, _⟩ := hSpl hTokK
  simp only [ite_true] at hsrc' hv' hsrcAmt hvAmt
  rw [hSrcK] at hsrc' hsrcAmt
  rw [hVaultK] at hv' hvAmt
  have hAmt5 : byteArrayReadU64 (coreDepositIx 5_000) 1 = 5_000 := by decide +kernel
  simp only [hAmt5] at hdRead hmRead hsrcAmt hvAmt
  exact ⟨hCoreOk, m', d', src', v', hm', hd', hsrc', hv',
    mkt_ins_of_eq hmRead, dex_ti_of_eq hdRead, dex_vb_of_eq hdRead,
    hsrcAmt, hvAmt⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
