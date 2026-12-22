import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.InsuranceCpi
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.CpiCallerTransport
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceCpiNVDepBase

Fixture setup, CPI admissibility, and `cpiDepositInsurance` staging/forward step for `Op 1 Deposit`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.AccountHeaderTactic
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi

/-! ### Fixture Helpers for `cpiDepositZeroChain` and `cpiDepositFrontedChain` -/

private theorem dep_mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey}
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

theorem dep_localSetup (ins fronted userBal vaultBal : UInt64)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (hMsLen : ms.length ≤ 10) (hIxLen : ix.size ≤ 64)
    (hKeys : (ms.map TxAccMeta.key).Nodup) :
    LocalTxSetup (mkInsChain 80 (cpiLiquidityAccts ins fronted userBal vaultBal)) ms sg ix pid := by
  refine LocalTxSetup.ofLookups ?_ (Nat.le_trans hMsLen (by decide))
    (Nat.le_trans hIxLen (by decide)) hKeys
  intro m _ a ha
  have hMem := dep_mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

theorem dep_live (ins fronted userBal vaultBal : UInt64) (ms : List TxAccMeta) :
    InsLive (mkInsChain 80 (cpiLiquidityAccts ins fronted userBal vaultBal)) ms := by
  intro k _ a ha
  have hMem := dep_mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

theorem depZ_pool_acct :
    cpiDepositZeroChain.acctOrEmpty insInstantPoolKey =
      mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl

theorem depZ_rec_acct :
    cpiDepositZeroChain.acctOrEmpty insReceiptKey =
      mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl

theorem depZ_dex_acct :
    cpiDepositZeroChain.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000 := rfl

theorem depZ_mkt_acct :
    cpiDepositZeroChain.acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 0 := rfl

theorem depZ_src_acct :
    cpiDepositZeroChain.acctOrEmpty insUserTokKey =
      mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl

theorem depZ_mint_acct :
    cpiDepositZeroChain.acctOrEmpty insMintKey = mkSplMintAcct insMintKey 6 := rfl

theorem depZ_vault_acct :
    cpiDepositZeroChain.acctOrEmpty insVaultKey =
      mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

theorem depZ_tok_acct :
    cpiDepositZeroChain.acctOrEmpty splTokenProgId = mkSplProgAcct := rfl

theorem depZ_owner_acct :
    cpiDepositZeroChain.acctOrEmpty insOwnerKey = mkSysAcct insOwnerKey 500_000 := rfl

theorem depF_pool_acct :
    cpiDepositFrontedChain.acctOrEmpty insInstantPoolKey =
      mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl

theorem depF_mkt_acct :
    cpiDepositFrontedChain.acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000 := rfl

/-! ### CPI Admissibility for `depositCoreCheckCpi` -/

private theorem memReadU64_of_bytesReady {u : SvmState} {p : Ptr} {op : UInt8} {amount : UInt64}
    (h : BytesReady u p (op :: u64ToLeBytes amount)) :
    u.mem p = op ∧ memReadU64 u.mem (p + 1) = amount := by
  have hAll : memReadBytes u.mem p 9 = op :: u64ToLeBytes amount := h.2
  have hCons : memReadBytes u.mem p 9 = u.mem p :: memReadBytes u.mem (p + 1) 8 := by
    simp only [memReadBytes, u64_add_assoc, UInt64.reduceAdd]
  rw [hCons] at hAll
  obtain ⟨h0, hTail⟩ := List.cons.inj hAll
  have hAmt : memReadU64 u.mem (p + 1) = amount := by
    have h1 := memReadBytes_8_eq_u64ToLeBytes u.mem (p + 1)
    have h2 : u64ToLeBytes (memReadU64 u.mem (p + 1)) = u64ToLeBytes amount := h1.symm.trans hTail
    exact u64ToLeBytes_injective h2
  exact ⟨h0, hAmt⟩

private theorem cpiDataLensValid_refl_of_infos {mem : Ptr → UInt8} {inv : CpiInvocation}
    {infos : List CpiAccountInfo}
    (hAll : ∀ info ∈ infos,
      info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      memReadU64 mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiDataLensValid mem mem inv infos = true := by
  unfold cpiDataLensValid
  rw [List.all_eq_true]
  intro info hMem
  obtain ⟨hSlot, hInfo, hMax⟩ := hAll info hMem
  split
  · rfl
  · have hLeInc : info.dataLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
      Nat.le_add_right _ _
    simp [← hSlot, hInfo, hMax, hLeInc]

private theorem mem_decodeCpiInfos_infoPtr_len (mem : Ptr → UInt8) (p : Ptr) :
    ∀ (n : Nat) (info : CpiAccountInfo), info ∈ decodeCpiInfos mem p n →
      memReadU64 mem (info.infoPtr + 16) = info.dataLen
  | 0, _, h => by simp [decodeCpiInfos] at h
  | n + 1, info, h => by
    unfold decodeCpiInfos at h
    simp only [List.mem_cons] at h
    rcases h with rfl | hRest
    · rfl
    · exact mem_decodeCpiInfos_infoPtr_len mem (p + 56) n info hRest

private theorem mem_expectedCpiInfosList {s : SvmState} {p : Ptr} :
    ∀ {views : List AccountView} {info : CpiAccountInfo},
      info ∈ expectedCpiInfosList s p views →
      ∃ a ∈ views, info.lamportsPtr = a + ABI.accLamportsOffset ∧
        info.dataLen = s.readU64 (a + ABI.accDataLenOffset)
  | [], _, h => by simp [expectedCpiInfosList] at h
  | a :: rest, info, h => by
    unfold expectedCpiInfosList at h
    simp only [List.mem_cons] at h
    rcases h with rfl | hRest
    · exact ⟨a, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨b, hb, hLam, hDL⟩ := mem_expectedCpiInfosList hRest
      exact ⟨b, List.mem_cons_of_mem a hb, hLam, hDL⟩

private theorem infosReady_dataLens {s u : SvmState} {p : Ptr} {views : List AccountView}
    (hIR : InfosReady s u p views)
    (hViews : ∀ a ∈ views,
      u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) :
    ∀ info ∈ decodeCpiInfos u.mem p views.length,
      info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      memReadU64 u.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  intro info hMem
  have hInfoLen : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen :=
    mem_decodeCpiInfos_infoPtr_len u.mem p views.length info hMem
  have hExp : info ∈ expectedCpiInfosList s p views := hIR.2 ▸ hMem
  obtain ⟨a, ha, hLam, hDL⟩ := mem_expectedCpiInfosList hExp
  obtain ⟨hEqLen, hMaxLen⟩ := hViews a ha
  have hLampOff : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  have hSlotLen : memReadU64 u.mem (info.lamportsPtr + 8) = s.readU64 (a + ABI.accDataLenOffset) := by
    rw [hLam, hLampOff, memReadU64_eq_readU64, hEqLen]
  exact ⟨hDL.trans hSlotLen.symm, hInfoLen, hDL.symm ▸ hMaxLen⟩

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ {l : List α} {n : Nat} {x : α} {idx : Nat}, (x, idx) ∈ l.zipIdx n → x ∈ l
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | a :: rest, n, x, idx, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with hEq | hTail
    · cases Prod.mk.inj hEq |>.1
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_zipIdx hTail)

private theorem mem_of_mem_cpiActiveInfos {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (h : info ∈ cpiActiveInfos mem inv) : info ∈ inv.infos := by
  unfold cpiActiveInfos at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨i, idx⟩, hZip, hIf⟩ := h
  dsimp only at hIf
  split at hIf
  · cases Option.some.inj hIf
    exact mem_of_mem_zipIdx hZip
  · cases hIf

private theorem depIns_cpi_admitted {s u : SvmState} {L : CpiBufLayout} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {corePid : Pubkey} {amount : UInt64}
    (hHandler : s.cpiHandler = depositCoreCheckCpi corePid amount)
    (hLinked : u.linkedCalleeProgs = [])
    (hTx0 : s.txDataAllocated = 0)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgHdr : AccountHeader program)
    (wire : CpiInvokeSpec s u L.call program ix L.entries L.views)
    (hVLen : L.views.length < 2 ^ 64)
    (hIR : InfosReady s u L.infosPtr L.views)
    (hProg : readPubkey s program.keyPtr = corePid)
    (hIxLen : ix.len = 9)
    (hIxBytes : BytesReady u ix.ptr (IxOp.depositInsurance :: u64ToLeBytes amount))
    (hViewsLen : ∀ a ∈ L.views,
      u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) :
    Admitted s u L.call := by
  intro _hPriv
  have hAllInfos : ∀ info ∈ (L.call.inv u).infos,
      info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      memReadU64 u.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    have hInvInfos : (L.call.inv u).infos = decodeCpiInfos u.mem L.infosPtr L.views.length := by
      unfold CpiCallArgs.inv CpiBufLayout.call decodeCpiInvocation
      dsimp only
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hVLen]
    rw [hInvInfos]
    exact infosReady_dataLens hIR hViewsLen
  refine ⟨u.mem, ?_, ?_, ?_, ?_⟩
  · exact cpiDataLensValid_active u.mem u.mem (L.call.inv u)
      (cpiDataLensValid_refl_of_infos hAllInfos)
  · rw [hHandler]
    unfold depositCoreCheckCpi
    have hPk : memReadPubkey u.mem (L.call.inv u).progKeyPtr = corePid := by
      have h1 := wire.programKey hProgHdr hSpHi
      simpa [memReadPubkey_eq_readPubkey, accKey, hProg] using h1
    have hDL : (L.call.inv u).dataLen = 9 := wire.dataLen.trans hIxLen
    have hDp : (L.call.inv u).dataPtr = ix.ptr := wire.dataPtr
    obtain ⟨hB0, hAmt⟩ := memReadU64_of_bytesReady hIxBytes
    rw [hPk, hDL, hDp, hB0, hAmt]
    simp
  · dsimp only
    intro hMode
    have hD : cpiModeOf u (L.call.inv u) = .direct := by
      unfold cpiModeOf
      simp [hLinked]
    rw [hD] at hMode
    cases hMode
  · have hInc : cpiTotalDataIncrease u.mem u.mem (L.call.inv u) (cpiActiveInfos u.mem (L.call.inv u)) = 0 :=
      cpiTotalDataIncrease_eq_zero_of_le u.mem u.mem (L.call.inv u) (cpiActiveInfos u.mem (L.call.inv u))
        (fun info hMem _ _ => by
          have hIn : info ∈ (L.call.inv u).infos := mem_of_mem_cpiActiveInfos hMem
          have hEq := (hAllInfos info hIn).2.1
          rw [hEq]
          exact UInt64.le_refl _)
    rw [hInc, hTx0]
    exact ⟨Nat.le_refl _, by decide⟩

/-! ### Polymorphic Transport Helpers (Zero Concrete-Chain `whnf` Unfolding) -/

theorem serializeTxWithCpi_mem (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).mem = (serializeTx c ms sg ix pid).mem := rfl

theorem serializeTxWithCpi_priv (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges =
      (serializeTx c ms sg ix pid).callerSlotPrivileges := rfl

theorem serializeTxWithCpi_origLens (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).callerSlotOrigDataLens =
      (serializeTx c ms sg ix pid).callerSlotOrigDataLens := rfl

theorem serializeTxWithCpi_baseline (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).cpiBaselineMem = none := rfl

theorem serializeTxWithCpi_sp (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).stackSp = STACK_MEM_HI := rfl

theorem serializeTxWithCpi_txAlloc (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).txDataAllocated = 0 := rfl

theorem serializeTxWithCpi_linked (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid cpi).linkedCalleeProgs = [] := rfl

theorem readU64_writeU32_disjoint (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : spansDisjoint a 4 b 8) :
    (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb
    (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU32_outside s a x v ha hx) hd)

theorem pubkeyEq_eq_ok (p1 p2 : Ptr) (s : SvmState) :
    pubkeyEq p1 p2 s = .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
  (pubkeyEq_ok_iff p1 p2 (decide (readPubkey s p1 = readPubkey s p2)) s s).mpr ⟨rfl, rfl⟩

theorem getClockSlot_cfg {s t : SvmState} {slot : UInt64}
    (h : InsuranceModule.getClockSlot s = .ok slot t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.txDataAllocated = s.txDataAllocated ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
    t.cpiBaselineMem = s.cpiBaselineMem := by
  unfold InsuranceModule.getClockSlot at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h1 : stackAlloc 40 s with
  | err _ _ =>
    rw [h1] at h
    cases h
  | ok b s1 =>
    rw [h1] at h
    dsimp only at h
    have hc1 : s1.cpiHandler = s.cpiHandler ∧ s1.linkedCalleeProgs = s.linkedCalleeProgs ∧
        s1.txDataAllocated = s.txDataAllocated ∧ s1.callerSlotPrivileges = s.callerSlotPrivileges ∧
        s1.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ s1.cpiBaselineMem = s.cpiBaselineMem := by
      unfold stackAlloc rawStackAlloc at h1
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases h2 : sysGetClock b s1 with
    | err _ _ =>
      rw [h2] at h
      cases h
    | ok rc s2 =>
      rw [h2] at h
      dsimp only at h
      have hc2 : s2.cpiHandler = s1.cpiHandler ∧ s2.linkedCalleeProgs = s1.linkedCalleeProgs ∧
          s2.txDataAllocated = s1.txDataAllocated ∧ s2.callerSlotPrivileges = s1.callerSlotPrivileges ∧
          s2.callerSlotOrigDataLens = s1.callerSlotOrigDataLens ∧ s2.cpiBaselineMem = s1.cpiBaselineMem := by
        unfold sysGetClock at h2
        split at h2
        · cases h2
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split at h2
          · cases h2
          · cases h2
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      cases h3 : SolanaM.require (rc == 0) Err.invalidAccountData s2 with
      | err _ _ =>
        rw [h3] at h
        cases h
      | ok _ s3 =>
        rw [h3] at h
        have hc3 : s3 = s2 := by
          unfold SolanaM.require at h3
          split at h3
          · cases h3
            rfl
          · cases h3
        subst hc3
        unfold loadU64 rawLoadU64 at h
        cases h
        exact ⟨hc2.1.trans hc1.1, hc2.2.1.trans hc1.2.1, hc2.2.2.1.trans hc1.2.2.1,
          hc2.2.2.2.1.trans hc1.2.2.2.1, hc2.2.2.2.2.1.trans hc1.2.2.2.2.1,
          hc2.2.2.2.2.2.trans hc1.2.2.2.2.2⟩

private theorem callerAccount_of_priv {s t : SvmState} {acc : AccountView}
    (h : CallerAccount s acc) (hp : t.callerSlotPrivileges = s.callerSlotPrivileges) :
    CallerAccount t acc := by
  unfold CallerAccount at h ⊢
  rw [hp]
  exact h

private theorem callerHeaderByte_not_inDirtyDataSlots {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat} {dirty : List Nat}
    (b : TxSlotBundle c ms sg ix pid n) {x : Ptr} (hx : b.inDirtyDataSlots dirty x) :
    ¬ CallerHeaderByte ACC_MEM_LO b.specs x := by
  rcases hx with ⟨i, _, hnd, hIn⟩
  have hiM : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hiS : i.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ hiM
  have hSpecNd : (b.specs[i.val]'hiS).isDup = false := b.hNonDup i hnd
  have hI := b.slot_info hnd
  have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hDL : (b.specs[i.val]'hiS).dataLen.toNat = (b.acct i).data.size := by
    have hF := txAccSpecs_nonDup_fields c ms sg hiM hSpecNd
    have hEq := congrArg UInt64.toNat hF.2.2.2.2.2.2
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ ABI.accStrideRoundAdd.toNat)
      (b.hB.2.1 (ms[i.val]'hiM) (List.getElem_mem hiM))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hEq
    exact hEq
  unfold inSpanNat at hIn
  have hBody : (accPtr ACC_MEM_LO b.specs i.val).toNat + 88 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO b.specs i.val).toNat + 88 +
        (b.specs[i.val]'hiS).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat := by
    change (b.slotPtr i.val).toNat + 88 ≤ x.toNat ∧
      x.toNat < (b.slotPtr i.val).toNat + 88 +
        (b.specs[i.val]'hiS).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat
    rw [hDL]
    omega
  exact CallerHeaderByte.not_body b.validInput hiS hSpecNd (.inr hBody)

/-! ### Forward Execution of REAL `Percolator.InsuranceModule.dispatch` Op 1 (`Deposit`) -/

theorem depIns_cpi_step_ok (c : Chain)
    (S : LocalTxSetup c cpiDepMs [insOwnerKey] (depositIx 5_000) insPid)
    (sMid sA7 : SvmState)
    (hSA7 : sA7 =
      let accs7 : Ptr := (STACK_MEM_HI - 40) - 56
      let sA0 : SvmState := { sMid with stackSp := accs7 }
      let sA1 := sA0.writeU64 (accs7 + 0) (S.slots.slotPtr 3)
      let sA2 := sA1.writeU64 (accs7 + 8) (S.slots.slotPtr 4)
      let sA3 := sA2.writeU64 (accs7 + 16) (S.slots.slotPtr 2)
      let sA4 := sA3.writeU64 (accs7 + 24) (S.slots.slotPtr 5)
      let sA5 := sA4.writeU64 (accs7 + 32) (S.slots.slotPtr 6)
      let sA6 := sA5.writeU64 (accs7 + 40) (S.slots.slotPtr 7)
      sA6.writeU64 (accs7 + 48) (S.slots.slotPtr 8))
    (hMidFrame : MemStackOr S.slots.sPre sMid (S.slots.inDirtyDataSlots [0, 1]))
    (hMidHand : sMid.cpiHandler = depositCoreCheckCpi insCoreProgKey 5_000)
    (hMidLink : sMid.linkedCalleeProgs = [])
    (hMidTx0 : sMid.txDataAllocated = 0)
    (hMidPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hMidOrig : sMid.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hMidBase : sMid.cpiBaselineMem = none)
    (hA2 : S.slots.acct ⟨2, by decide⟩ = mkSysAcct insOwnerKey 500_000)
    (hA3 : S.slots.acct ⟨3, by decide⟩ = mkCpiDexAcct 10_000 10_000)
    (hA4 : S.slots.acct ⟨4, by decide⟩ = mkCpiMktAcct insInstantPoolKey insMktId 10_000 0)
    (hA5 : S.slots.acct ⟨5, by decide⟩ = mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000)
    (hA6 : S.slots.acct ⟨6, by decide⟩ = mkSplMintAcct insMintKey 6)
    (hA7 : S.slots.acct ⟨7, by decide⟩ = mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000)
    (hA8 : S.slots.acct ⟨8, by decide⟩ = mkSplProgAcct) :
    ∃ tCpi,
      cpiDepositInsurance (S.slots.slotPtr 9) ((STACK_MEM_HI - 40) - 56) 5_000 IxOp.depositInsurance sA7 = .ok () tCpi ∧
      ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → tCpi.mem x = sMid.mem x := by
  subst hSA7
  let ms := cpiDepMs
  let accs7 : Ptr := (STACK_MEM_HI - 40) - 56
  let sA0 : SvmState := { sMid with stackSp := accs7 }
  let sA1 := sA0.writeU64 (accs7 + 0) (S.slots.slotPtr 3)
  let sA2 := sA1.writeU64 (accs7 + 8) (S.slots.slotPtr 4)
  let sA3 := sA2.writeU64 (accs7 + 16) (S.slots.slotPtr 2)
  let sA4 := sA3.writeU64 (accs7 + 24) (S.slots.slotPtr 5)
  let sA5 := sA4.writeU64 (accs7 + 32) (S.slots.slotPtr 6)
  let sA6 := sA5.writeU64 (accs7 + 40) (S.slots.slotPtr 7)
  let sA7 := sA6.writeU64 (accs7 + 48) (S.slots.slotPtr 8)
  let buf : Ptr := accs7 - 560
  let entries : List MetaEntry :=
    [ (S.slots.slotPtr 3, 1, 0), (S.slots.slotPtr 4, 1, 0), (S.slots.slotPtr 2, 0, 1),
      (S.slots.slotPtr 5, 1, 0), (S.slots.slotPtr 6, 0, 0), (S.slots.slotPtr 7, 1, 0),
      (S.slots.slotPtr 8, 0, 0) ]
  let views : List AccountView :=
    [ S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 2,
      S.slots.slotPtr 5, S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8 ]
  let L : CpiBufLayout := metasFirstLayout buf entries views 0 0
  have hSpA7 : sA7.stackSp = accs7 := rfl
  have hELen : entries.length = 7 := rfl
  have hVLen7 : views.length = 7 := rfl
  have hLE : L.entries.length = 7 := rfl
  have hLV : L.views.length = 7 := rfl
  have hBg : CpiScratchBudget sA7 560 buf :=
    CpiScratchBudget.of_room (s := sA7) (reserve := 560)
      ⟨by
        rw [hSpA7]
        decide, by
        rw [hSpA7]
        decide⟩
      (by
        rw [hSpA7]
        decide)
  have hFit : L.Fits buf sA7.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _)
      (by
        rw [hELen, hVLen7, hSpA7]
        decide)
      (by
        rw [hSpA7]
        decide)
      (by
        rw [hELen]
        decide)
      (by
        rw [hVLen7]
        decide)
  have hAccHdr (j : Fin ms.length) : AccountHeader (S.slots.slotPtr j.val) := by
    have hI := S.slots.slot_info (S.nonDup j)
    exact ⟨hI.1, by omega⟩
  have hInAcc88 (j : Fin ms.length) : inAccMem (S.slots.slotPtr j.val) 88 := by
    have hI := S.slots.slot_info (S.nonDup j)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hI.1, by omega⟩
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, metasFirstLayout, views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hInAcc88 ⟨3, by decide⟩
    · exact hInAcc88 ⟨4, by decide⟩
    · exact hInAcc88 ⟨2, by decide⟩
    · exact hInAcc88 ⟨5, by decide⟩
    · exact hInAcc88 ⟨6, by decide⟩
    · exact hInAcc88 ⟨7, by decide⟩
    · exact hInAcc88 ⟨8, by decide⟩
  obtain ⟨s2, sM, sI, u, hDataW, hMetasW, hInfosW, hHdrW, wire, scU, cfgU, _, hInfosU, hIxHdrU, hBytesU, _, hFlagsU⟩ :=
    CpiStaging.stageWord (s := sA7) (reserve := 560) (buf := buf) (km := 40) (ki := 152) (kd := 544)
      (L := L) (S.slots.slotPtr 9) IxOp.depositInsurance 5_000 hBg hFit hMems rfl rfl rfl
      (by decide)
      (by
        rw [hLE]
        decide)
      (by
        rw [hLV]
        decide)
      (by decide)
  have hAccs7Nat : accs7.toNat = STACK_MEM_HI.toNat - 96 := by decide
  have hStackHiLt : STACK_MEM_HI.toNat + 100 < 2 ^ 64 := by decide
  have hStackHiGe : 96 ≤ STACK_MEM_HI.toNat := by decide
  have h8Nat : (8 : UInt64).toNat = 8 := rfl
  have hA7Mid : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sA7.mem x = sMid.mem x := by
    intro x hHi
    have hOut (k : UInt64) (hk : k.toNat + 8 ≤ 56) : ¬ inSpan (accs7 + k) 8 x := by
      intro hIn
      have h1 : (accs7 + k).toNat = accs7.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
      have hIn2 := hIn.2
      rw [h1, h8Nat] at hIn2
      omega
    rw [mem_writeU64_outside_span sA6 _ x _ (by decide) (hOut 48 (by decide)),
      mem_writeU64_outside_span sA5 _ x _ (by decide) (hOut 40 (by decide)),
      mem_writeU64_outside_span sA4 _ x _ (by decide) (hOut 32 (by decide)),
      mem_writeU64_outside_span sA3 _ x _ (by decide) (hOut 24 (by decide)),
      mem_writeU64_outside_span sA2 _ x _ (by decide) (hOut 16 (by decide)),
      mem_writeU64_outside_span sA1 _ x _ (by decide) (hOut 8 (by decide)),
      mem_writeU64_outside_span sA0 _ x _ (by decide) (hOut 0 (by decide))]
  have hA7Frame : MemStackOr S.slots.sPre sA7 (S.slots.inDirtyDataSlots [0, 1]) := fun x hNot =>
    (hA7Mid x (Nat.le_of_not_lt (fun h => hNot (.inl h)))).trans (hMidFrame x hNot)
  have hHdrs : AllHeadersPreserved S.slots S.slots.sPre sA7 :=
    AllHeadersPreserved.of_memStackOr_data hA7Frame
  have hPrivA7 : sA7.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hMidPriv
  have hOrigA7 : sA7.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := hMidOrig
  have hBaseU : u.cpiBaselineMem = none := cfgU.1.trans hMidBase
  have hCallerHdr : ∀ x, CallerHeaderByte ACC_MEM_LO S.slots.specs x → sA7.mem x = S.slots.sPre.mem x := by
    intro x hx
    apply hA7Frame x
    rintro (hLo | hDirty)
    · have hIn := CallerHeaderByte.input_le S.slots.validInput hx
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    · exact callerHeaderByte_not_inDirtyDataSlots S.slots hDirty hx
  have hCallerSlot (j : Fin ms.length) :
      CallerAccount sA7 (S.slots.slotPtr j.val) ∧
      accKey sA7 (S.slots.slotPtr j.val) = S.slots.key j ∧
      sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
    have hH := hHdrs.at_slot (S.nonDup j)
    refine ⟨callerAccount_of_priv (S.callerAccount j) hPrivA7, ?_, ?_⟩
    · exact hH.key_eq.symm.trans (S.facts j.val j.isLt).key
    · exact hH.dataLen_eq.symm.trans (S.facts j.val j.isLt).dataLen
  have hAdm : Admitted sA7 u L.call := by
    refine depIns_cpi_admitted hMidHand (cfgU.2.2.trans hMidLink) hMidTx0 (by
      rw [hSpA7]
      decide) (hAccHdr ⟨9, by decide⟩)
      wire (by
        change views.length < 2 ^ 64
        rw [hVLen7]
        decide) hInfosU (hCallerSlot ⟨9, by decide⟩).2.1 rfl hBytesU ?_
    intro a ha
    have hOut (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = sA7.mem x :=
      scU.agreeAbove x (Nat.le_trans (by
        rw [hSpA7]
        decide) hx)
    have hCheck (j : Fin ms.length)
        (hMax : UInt64.ofNat (S.slots.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN) :
        u.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
          sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ∧
        sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
      have hIn := hInAcc88 j
      have hSub := inAccMem_sub hIn (off := ABI.accDataLenOffset) (w := 8) (by decide)
      refine ⟨readU64_eq_of_memEqRange (Nat.le_of_lt hSub.2) (fun x hx => hOut x (Nat.le_trans hSub.1 hx.1)), ?_⟩
      rw [(hCallerSlot j).2.2]
      exact hMax
    simp only [L, metasFirstLayout, views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCheck ⟨3, by decide⟩ (by
        rw [hA3]
        decide +kernel)
    · exact hCheck ⟨4, by decide⟩ (by
        rw [hA4]
        decide +kernel)
    · exact hCheck ⟨2, by decide⟩ (by
        rw [hA2]
        decide +kernel)
    · exact hCheck ⟨5, by decide⟩ (by
        rw [hA5]
        decide +kernel)
    · exact hCheck ⟨6, by decide⟩ (by
        rw [hA6]
        decide +kernel)
    · exact hCheck ⟨7, by decide⟩ (by
        rw [hA7]
        decide +kernel)
    · exact hCheck ⟨8, by decide⟩ (by
        rw [hA8]
        decide +kernel)
  have hWin : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hMems a ha)
  have hNodup : (L.views.map (accKey sA7)).Nodup := by
    simp only [L, metasFirstLayout, views, List.map_cons, List.map_nil,
      (hCallerSlot ⟨3, by decide⟩).2.1, (hCallerSlot ⟨4, by decide⟩).2.1,
      (hCallerSlot ⟨2, by decide⟩).2.1, (hCallerSlot ⟨5, by decide⟩).2.1,
      (hCallerSlot ⟨6, by decide⟩).2.1, (hCallerSlot ⟨7, by decide⟩).2.1,
      (hCallerSlot ⟨8, by decide⟩).2.1]
    change [insDexKey, insMktKey, insOwnerKey, insUserTokKey, insMintKey, insVaultKey, splTokenProgId].Nodup
    decide
  have hCallers : ∀ a ∈ L.views, CallerAccount sA7 a := by
    intro a ha
    simp only [L, metasFirstLayout, views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hCallerSlot ⟨3, by decide⟩).1
    · exact (hCallerSlot ⟨4, by decide⟩).1
    · exact (hCallerSlot ⟨2, by decide⟩).1
    · exact (hCallerSlot ⟨5, by decide⟩).1
    · exact (hCallerSlot ⟨6, by decide⟩).1
    · exact (hCallerSlot ⟨7, by decide⟩).1
    · exact (hCallerSlot ⟨8, by decide⟩).1
  have hPriv : ∀ e ∈ L.entries, ∃ v ∈ L.views, accKey sA7 v = accKey sA7 e.1 ∧
      AgaveAuto.CallerSlotConsistent sA7 v (e.2.1 != 0) ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable sA7 v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner sA7 v = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr L.call.seedsPtr L.call.seedsLen = true) := by
    intro e he
    have hSlotPriv (j : Fin ms.length) (w : Bool) (hExec : (!w || !(S.slots.acct j).executable) = true) :
        AgaveAuto.CallerSlotConsistent sA7 (S.slots.slotPtr j.val) w :=
      (callerSlotCert_of_serialized (b := S.slots) (i := j) (m := w) (S.nonDup j) hExec).of_mem_eq
        hOrigA7 hCallerHdr
    have hWrEq (j : Fin ms.length) (hw : metaIsWritable ms (S.slots.key j) = true) :
        SplTokenSpecs.accCallerWritable sA7 (S.slots.slotPtr j.val) = true := by
      have h0 := S.accCallerWritable (i := j) hw
      have hB : sA7.mem (S.slots.slotPtr j.val + ABI.accIsWritableOffset) =
          S.slots.sPre.mem (S.slots.slotPtr j.val + ABI.accIsWritableOffset) :=
        (hHdrs.at_slot (S.nonDup j)).isWritable_eq.symm
      unfold SplTokenSpecs.accCallerWritable at h0 ⊢
      rw [hPrivA7, hB]
      exact h0
    have hSig2 : SplTokenSpecs.accCallerSigner sA7 (S.slots.slotPtr 2) = true := by
      have h0 := S.accCallerSigner (i := ⟨2, by decide⟩) (List.mem_singleton_self _)
      have hB : sA7.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
          S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
        (hHdrs.at_slot (S.nonDup ⟨2, by decide⟩)).isSigner_eq.symm
      unfold SplTokenSpecs.accCallerSigner at h0 ⊢
      rw [hPrivA7, hB]
      exact h0
    simp only [L, metasFirstLayout, entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨S.slots.slotPtr 3, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨3, by decide⟩ true (by
          rw [hA3]
          decide +kernel),
        fun _ => hWrEq ⟨3, by decide⟩ (by
          change metaIsWritable cpiDepMs insDexKey = true
          decide),
        fun h => absurd rfl h⟩
    · exact ⟨S.slots.slotPtr 4, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨4, by decide⟩ true (by
          rw [hA4]
          decide +kernel),
        fun _ => hWrEq ⟨4, by decide⟩ (by
          change metaIsWritable cpiDepMs insMktKey = true
          decide),
        fun h => absurd rfl h⟩
    · exact ⟨S.slots.slotPtr 2, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨2, by decide⟩ false rfl,
        fun h => absurd rfl h, fun _ => Or.inl hSig2⟩
    · exact ⟨S.slots.slotPtr 5, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨5, by decide⟩ true (by
          rw [hA5]
          decide +kernel),
        fun _ => hWrEq ⟨5, by decide⟩ (by
          change metaIsWritable cpiDepMs insUserTokKey = true
          decide),
        fun h => absurd rfl h⟩
    · exact ⟨S.slots.slotPtr 6, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨6, by decide⟩ false rfl,
        fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨S.slots.slotPtr 7, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨7, by decide⟩ true (by
          rw [hA7]
          decide +kernel),
        fun _ => hWrEq ⟨7, by decide⟩ (by
          change metaIsWritable cpiDepMs insVaultKey = true
          decide),
        fun h => absurd rfl h⟩
    · exact ⟨S.slots.slotPtr 8, by simp [L, metasFirstLayout, views], rfl,
        hSlotPriv ⟨8, by decide⟩ false rfl,
        fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hMetaPtr : (L.call.inv u).metasPtr = buf + 40 := by
    unfold CpiCallArgs.inv CpiBufLayout.call decodeCpiInvocation
    dsimp only
    rw [memReadU64_eq_readU64]
    exact hIxHdrU.2.2.1
  have hMetaLen : (L.call.inv u).metasLen.toNat = L.entries.length := by
    unfold CpiCallArgs.inv CpiBufLayout.call decodeCpiInvocation
    dsimp only
    rw [memReadU64_eq_readU64]
    change (u.readU64 (buf + 16)).toNat = L.entries.length
    rw [hIxHdrU.2.2.2.1, hLE]
    rfl
  obtain ⟨tCpi, hSysOk, hCpiFwd⟩ := CpiMarshalForward.of_wire_forward (err := id) wire hBg.room.2
    scU.sp scU.slot scU.txAlloc hBg.spBounds
    (by
      change buf ≠ 0
      decide)
    (fun _ => by
      rw [hMetaPtr]
      decide)
    (fun _ => by
      change buf + 152 ≠ 0
      decide)
    (cpiSignerSeedsValid_of_zero u.mem (L.call.inv u) rfl)
    (by
      rw [hMetaPtr, hMetaLen]
      exact hFlagsU (by
        intro e he
        simp only [L, metasFirstLayout, entries, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals dsimp only
        all_goals exact ⟨by decide, by decide⟩))
    hFit.metasCount hFit.viewsCount
    (fun e he => by
      have hMem : e.1 ∈ L.views := by
        simp only [L, metasFirstLayout, entries, views, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp
      exact hWin e.1 hMem)
    hWin hNodup hPriv (fun h => by simp [hBaseU] at h) hAdm hCallers
  refine ⟨tCpi, ?_, ?_⟩
  · unfold cpiDepositInsurance
    have hRdAccs (off : UInt64) (v : UInt64) (h : sA7.readU64 (accs7 + off) = v) :
        loadU64 accs7 off sA7 = .ok v sA7 := by
      simp [loadU64, rawLoadU64, h]
    have hDj (a b : UInt64) (h : (accs7 + a).toNat + 8 ≤ (accs7 + b).toNat ∨
        (accs7 + b).toNat + 8 ≤ (accs7 + a).toNat) : spansDisjoint (accs7 + a) 8 (accs7 + b) 8 := h
    have hL6 : sA7.readU64 (accs7 + 48) = S.slots.slotPtr 8 := SvmState.readU64_writeU64_same sA6 _ _
    have hL5 : sA7.readU64 (accs7 + 40) = S.slots.slotPtr 7 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 40 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA5 _ _
    have hL4 : sA7.readU64 (accs7 + 32) = S.slots.slotPtr 6 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 32 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA5 _ _ _ (by decide) (by decide) (hDj 40 32 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA4 _ _
    have hL3 : sA7.readU64 (accs7 + 24) = S.slots.slotPtr 5 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 24 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA5 _ _ _ (by decide) (by decide) (hDj 40 24 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA4 _ _ _ (by decide) (by decide) (hDj 32 24 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA3 _ _
    have hL2 : sA7.readU64 (accs7 + 16) = S.slots.slotPtr 2 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 16 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA5 _ _ _ (by decide) (by decide) (hDj 40 16 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA4 _ _ _ (by decide) (by decide) (hDj 32 16 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA3 _ _ _ (by decide) (by decide) (hDj 24 16 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA2 _ _
    have hL1 : sA7.readU64 (accs7 + 8) = S.slots.slotPtr 4 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 8 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA5 _ _ _ (by decide) (by decide) (hDj 40 8 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA4 _ _ _ (by decide) (by decide) (hDj 32 8 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA3 _ _ _ (by decide) (by decide) (hDj 24 8 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA2 _ _ _ (by decide) (by decide) (hDj 16 8 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA1 _ _
    have hL0 : sA7.readU64 (accs7 + 0) = S.slots.slotPtr 3 := by
      rw [readU64_writeU64_disjoint_span sA6 _ _ _ (by decide) (by decide) (hDj 48 0 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA5 _ _ _ (by decide) (by decide) (hDj 40 0 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA4 _ _ _ (by decide) (by decide) (hDj 32 0 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA3 _ _ _ (by decide) (by decide) (hDj 24 0 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA2 _ _ _ (by decide) (by decide) (hDj 16 0 (.inr (by decide))),
        readU64_writeU64_disjoint_span sA1 _ _ _ (by decide) (by decide) (hDj 8 0 (.inr (by decide)))]
      exact SvmState.readU64_writeU64_same sA0 _ _
    rw [bind_ok (hRdAccs 0 _ hL0), bind_ok (hRdAccs 8 _ hL1), bind_ok (hRdAccs 16 _ hL2),
      bind_ok (hRdAccs 24 _ hL3), bind_ok (hRdAccs 32 _ hL4), bind_ok (hRdAccs 40 _ hL5),
      bind_ok (hRdAccs 48 _ hL6)]
    have hAlloc560 : stackAlloc 560 sA7 = .ok buf { sA7 with stackSp := buf } := by
      unfold stackAlloc rawStackAlloc
      rw [hSpA7]
      rfl
    rw [bind_ok hAlloc560]
    rw [← bind_assoc, bind_ok hDataW]
    simp only [u64_add_assoc, UInt64.reduceAdd]
    have hSeq7 : ∀ {m1 m2 m3 m4 m5 m6 m7 : SolanaM Unit} {k : Unit → SolanaM Unit} {s s' : SvmState},
        (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
          m5 >>= fun _ => m6 >>= fun _ => m7 >>= fun _ => pure ()) s = .ok () s' →
        (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
          m5 >>= fun _ => m6 >>= fun _ => m7 >>= k) s = k () s' := by
      intro m1 m2 m3 m4 m5 m6 m7 k s s' h
      have hA : (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
          m5 >>= fun _ => m6 >>= fun _ => m7 >>= k) =
          ((m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
            m5 >>= fun _ => m6 >>= fun _ => m7 >>= fun _ => pure ()) >>= k) := by
        simp only [bind_assoc, pure_bind]
      rw [hA, bind_ok h]
    have hM7 : writeMetasList (buf + 40) entries s2 = .ok () sM := hMetasW
    simp only [entries, writeMetasList, u64_add_assoc, UInt64.reduceAdd] at hM7
    rw [hSeq7 hM7]
    have hI7 : writeInfosList (buf + 152) views sM = .ok () sI := hInfosW
    simp only [views, writeInfosList, u64_add_assoc, UInt64.reduceAdd] at hI7
    have hHdr7 : CPI.writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr 9))
        (buf + 40) 7 (buf + 544) 9 sI = .ok () u := by
      simpa only [L, metasFirstLayout, hELen, show (UInt64.ofNat 7 : UInt64) = 7 from rfl] using hHdrW
    rw [hSeq7 hI7, bind_ok hHdr7]
    simpa only [L, metasFirstLayout, CpiBufLayout.call, hELen, hVLen7, id,
      show (UInt64.ofNat 7 : UInt64) = 7 from rfl,
      show (UInt64.ofNat (40 + 16 * 7) : UInt64) = 152 from rfl] using hSysOk
  · intro x hHi
    have hPropEq : proposal L.call u = u.mem := by
      have hH := hCpiFwd.ok.success
      have hUHand : u.cpiHandler = depositCoreCheckCpi insCoreProgKey 5_000 := wire.handler.trans hMidHand
      rw [hUHand] at hH
      unfold depositCoreCheckCpi at hH
      split at hH
      · exact (Prod.mk.inj hH).2.symm
      · cases (Prod.mk.inj hH).1
    have hTMemU : tCpi.mem x = u.mem x := by
      rw [hCpiFwd.ok.writeback x, hPropEq, ite_self]
    exact (hTMemU.trans (scU.agreeAbove x (Nat.le_trans (by
      rw [hSpA7]
      decide) hHi))).trans (hA7Mid x hHi)


end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
