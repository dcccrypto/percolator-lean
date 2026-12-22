import Percolator.Vault.Proofs.VaultSettlePre

/-!
# Percolator.Vault.Proofs.VaultSettleFwd

Proves `SettleMaturedWithdrawSettles` (Op 9 `SettleMaturedWithdrawVault` universal permissionless
forward exit liveness, `#253`) on REAL `PercolatorVault.dispatch` linked to REAL
`Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`) with `sg = []`, reusing:
- `op9_to_apply` (`Percolator.Vault.Proofs.VaultSettlePre`)
- `loadBump_after_accs7`, `closedRecWords`, `settleVaultWords`, `settlePartialRecWords`
  (`Percolator.Vault.Proofs.VaultSettleClock`)
- `pvCloseReceipt_fwd`, `closeChain`/`closePrefix`/`closeLedger`, `vault_cpi_transfer7_exec`,
  `withdrawVault_core_effects`, `pvRequireExitGate_zero` (`PromiseVaultPayFwd`).
-/
namespace Percolator.Vault.Proofs.SettleFwd

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiSlotEffect
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels.Specs
open Percolator.Vault.Audit Percolator.Vault.CrossAudit
open Percolator.Vault.Proofs.ExitFwd Percolator.Vault.Proofs.SettleClock Percolator.Vault.Proofs.SettlePre
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd Percolator.Verify.PromiseCoreDebitFwd

/-! ### 1. Shared Helpers -/

private theorem read_bump_of_encodes {c0 : Chain} {pid : Pubkey} {wm : List TxAccMeta}
    {db : AccountDb} {u : SvmState} {vault : Pubkey} {m : Nat}
    (S0 : Prefix (11 + m) c0 wm [] settleMaturedIx pid)
    (hLen : 0 < wm.length) (hK0 : (wm[0]'hLen).key = vault)
    (hWr : metaIsWritable wm vault = true)
    (hNd : ((txAccSpecs c0 wm [])[0]'(by
      rw [txAccSpecs_length]
      exact hLen)).isDup = false)
    (hEnc : Contract.Encodes c0 ⟨pid, wm, []⟩ db u)
    (hDbSz : (db vault).data.size = PvOff.size.toNat)
    (hEq : byteArrayRead (db vault).data PvOff.pdaBump.toNat =
      byteArrayRead (c0.acctOrEmpty vault).data PvOff.pdaBump.toNat) :
    u.readU8 (S0.slots.dataPtr 0 + PvOff.pdaBump) =
      byteArrayRead (c0.acctOrEmpty vault).data PvOff.pdaBump.toNat := by
  have hE0 := hEnc 0 hLen (hK0 ▸ hWr) hNd
  rw [hK0] at hE0
  have hD : readByteArray u (S0.slots.dataPtr 0) (u.readU64 (S0.slots.slotPtr 0 + 80)).toNat = (db vault).data :=
    congrArg ChainAcct.data hE0
  have hSz : (u.readU64 (S0.slots.slotPtr 0 + 80)).toNat = PvOff.size.toNat := by
    have := congrArg ByteArray.size hD
    rw [readByteArray_size, hDbSz] at this
    exact this
  have hB : byteArrayRead (readByteArray u (S0.slots.dataPtr 0)
      (u.readU64 (S0.slots.slotPtr 0 + 80)).toNat) PvOff.pdaBump.toNat =
      u.readU8 (S0.slots.dataPtr 0 + PvOff.pdaBump) := by
    have := byteArrayRead_readByteArray u (S0.slots.dataPtr 0)
      (u.readU64 (S0.slots.slotPtr 0 + 80)).toNat PvOff.pdaBump.toNat (by
        rw [hSz]
        decide)
    simpa [SvmState.readU8, UInt64.ofNat_toNat] using this
  rw [← hB, hD, hEq]

private theorem words_apply_other (k target : Pubkey) (ws : Contract.Words)
    (db : AccountDb) (hne : k ≠ target) :
    (Contract.words target ws).apply db k = db k := by
  induction ws generalizing db with
  | nil => rfl
  | cons w rest ih =>
    dsimp only [Contract.words, Contract.apply]
    rw [ih]
    exact ite_eq_right hne

private theorem coreCollatContract_apply_other {dex pfl mint dexVault destTok : Pubkey}
    {db : AccountDb} {pay : UInt64} (k : Pubkey)
    (hD : k ≠ dex) (hP : k ≠ pfl) (hDV : k ≠ dexVault) (hDT : k ≠ destTok) :
    (coreCollatContract dex pfl mint dexVault destTok db pay).apply db k = db k := by
  dsimp only [coreCollatContract, Contract.apply, Contract.splTransfer]
  rw [ite_eq_right hDT, ite_eq_right hDV, words_apply_other k pfl _ _ hP, words_apply_other k dex _ _ hD]

private theorem coreCollatContract_lamports {dex pfl mint dexVault destTok : Pubkey}
    {db : AccountDb} {pay : UInt64} (k : Pubkey) :
    ((coreCollatContract dex pfl mint dexVault destTok db pay).apply db k).lamports = (db k).lamports := by
  dsimp only [coreCollatContract, Contract.apply, Contract.splTransfer]
  by_cases h1 : k = destTok
  · rw [ite_eq_left h1]
    dsimp only
    by_cases h2 : k = dexVault
    · rw [ite_eq_left h2]
      dsimp only
      rw [Contract.words_lamports, Contract.words_lamports]
    · rw [ite_eq_right h2, Contract.words_lamports, Contract.words_lamports]
  · rw [ite_eq_right h1]
    by_cases h2 : k = dexVault
    · rw [ite_eq_left h2]
      dsimp only
      rw [Contract.words_lamports, Contract.words_lamports]
    · rw [ite_eq_right h2, Contract.words_lamports, Contract.words_lamports]

private theorem encodes_of_cpi_writeback_core {c0 : Chain} {pid corePid dex pfl auth mint dexVault destTok : Pubkey}
    {wm : List TxAccMeta} {trail : List Pubkey} {a : Contract} {pay : UInt64} {mid post : SvmState}
    (hMid : Contract.Encodes c0 ⟨pid, wm, []⟩ (a.apply c0.acctOrEmpty) mid)
    (hWb : CpiUpdate2.CpiWriteback c0 ⟨pid, wm, []⟩
      (coreCollatScope corePid dex pfl auth destTok mint dexVault splTokenProgId trail)
      a (coreCollatContract dex pfl mint dexVault destTok (a.apply c0.acctOrEmpty) pay) mid post) :
    Contract.Encodes c0 ⟨pid, wm, []⟩
      ((Contract.seq a (.invoke (coreCollatScope corePid dex pfl auth destTok mint dexVault splTokenProgId trail)
        (coreCollatContract dex pfl mint dexVault destTok (a.apply c0.acctOrEmpty) pay))).apply
          c0.acctOrEmpty) post := by
  intro j hj _ hWr hNd
  have hScopeWr : ∀ k, k = dex ∨ k = pfl ∨ k = dexVault ∨ k = destTok →
      metaIsWritable (coreCollatScope corePid dex pfl auth destTok mint dexVault splTokenProgId
        trail).metas k = true := by
    intro k hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [coreCollatScope, coreCollatMetas, metaIsWritable]
  rcases hWb j hj hWr hNd with ⟨hNoWr, hEqMid⟩ | hPost
  · have hNe : (wm[j]'hj).key ≠ dex ∧ (wm[j]'hj).key ≠ pfl ∧ (wm[j]'hj).key ≠ dexVault ∧ (wm[j]'hj).key ≠ destTok :=
      ⟨fun h => Bool.false_ne_true (hNoWr ▸ hScopeWr _ (Or.inl h)),
       fun h => Bool.false_ne_true (hNoWr ▸ hScopeWr _ (Or.inr (Or.inl h))),
       fun h => Bool.false_ne_true (hNoWr ▸ hScopeWr _ (Or.inr (Or.inr (Or.inl h)))),
       fun h => Bool.false_ne_true (hNoWr ▸ hScopeWr _ (Or.inr (Or.inr (Or.inr h))))⟩
    change readChainAcctFromSlot post (wm[j]'hj).key _ _ =
      (coreCollatContract dex pfl mint dexVault destTok (a.apply c0.acctOrEmpty) pay).apply
        (a.apply c0.acctOrEmpty) (wm[j]'hj).key
    rw [coreCollatContract_apply_other (mint := mint) _ hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2]
    exact hEqMid.trans (hMid j hj hWr hNd)
  · exact hPost

private theorem op9_pay_zero_gate {c : Chain} {pid : Pubkey} {wm : List TxAccMeta}
    {m : Nat} (S : Prefix (11 + m) c wm [] settleMaturedIx pid)
    {pfl : Pubkey} {db : AccountDb} {u : SvmState}
    (hLen : 5 < wm.length) (hK5 : (wm[5]'hLen).key = pfl)
    (hWrP : metaIsWritable wm pfl = true)
    (hNd5 : ((txAccSpecs c wm [])[5]'(by
      rw [txAccSpecs_length]
      exact hLen)).isDup = false)
    (hB5Lo : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat)
    (hE5 : (S.slots.slotPtr 5).toNat + 88 + (c.acctOrEmpty pfl).data.size < 2 ^ 64)
    (hD5 : (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88)
    (hPflSz : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat < 2 ^ 64)
    (hEnc : Contract.Encodes c ⟨pid, wm, []⟩ db u)
    (hApp5 : db pfl = c.acctOrEmpty pfl) :
    pvRequireExitGate (S.slots.dataPtr 5) 0 u = .ok () u := by
  have hRd5 (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      u.readU64 (S.slots.dataPtr 5 + off) = byteArrayReadU64 (c.acctOrEmpty pfl).data off.toNat := by
    rw [hPflSz] at hE5
    have hEnc5 := hEnc 5 hLen (hK5 ▸ hWrP) hNd5
    rw [hK5, hApp5] at hEnc5
    have hLen5 : (u.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
      have hSz := congrArg (fun a => a.data.size) hEnc5
      simp only [readChainAcctFromSlot, readByteArray_size] at hSz
      exact hSz.trans hPflSz
    have hBytes : ∀ k, k < PflOff.size.toNat →
        byteArrayRead (c.acctOrEmpty pfl).data k = u.mem (S.slots.dataPtr 5 + UInt64.ofNat k) := by
      intro k hk
      have hD := congrArg (fun a => byteArrayRead a.data k) hEnc5
      simp only [readChainAcctFromSlot] at hD
      exact hD.symm.trans (byteArrayRead_readByteArray u (S.slots.dataPtr 5) _ k (hLen5.symm ▸ hk))
    exact (rb_u64_of_mem hBytes ⟨by omega, by omega⟩ ho).symm
  exact pvRequireExitGate_zero (hRd5 PflOff.capital (by decide)) (hRd5 PflOff.totalLockedMm (by decide)) hCapFit

private theorem mem_eq_u64Byte_of_readU64 {s : SvmState} {a v x : UInt64}
    (hLim : a.toNat + 8 ≤ 2 ^ 64) (hRd : s.readU64 a = v)
    (hx : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) :
    s.mem x = u64Byte v (x.toNat - a.toNat) := by
  have hK : x.toNat - a.toNat < 8 := by omega
  have hX : a + UInt64.ofNat (x.toNat - a.toNat) = x := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (k := x.toNat - a.toNat) (by omega)]
    omega
  have hG := HandlerCpiWriteback.u64ToLeBytes_readU64_get s a (x.toNat - a.toNat) hK
  rw [hRd, hX] at hG
  have hByte : (u64ToLeBytes v)[x.toNat - a.toNat]? = some (u64Byte v (x.toNat - a.toNat)) := by
    have hCase : x.toNat - a.toNat = 0 ∨ x.toNat - a.toNat = 1 ∨ x.toNat - a.toNat = 2 ∨
        x.toNat - a.toNat = 3 ∨ x.toNat - a.toNat = 4 ∨ x.toNat - a.toNat = 5 ∨
        x.toNat - a.toNat = 6 ∨ x.toNat - a.toNat = 7 := by omega
    rcases hCase with h | h | h | h | h | h | h | h
    all_goals rw [h]
    all_goals rfl
  exact Option.some.inj (hG.symm.trans hByte)

private theorem u64Byte_zero (k : Nat) (hk : k < 8) : u64Byte 0 k = 0 := by
  have hCase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hCase with h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals rfl

private theorem live_of_size_pos {c : Chain} {k : Pubkey} (hFunds : LedgerFunds c)
    (hPos : 0 < (c.acctOrEmpty k).data.size) : (c.acctOrEmpty k).lamports ≠ 0 := by
  cases hLk : c.accts k with
  | none =>
    unfold Chain.acctOrEmpty at hPos
    rw [hLk] at hPos
    exact absurd hPos (by
      change ¬ (0 < 0)
      omega)
  | some a =>
    unfold Chain.acctOrEmpty
    rw [hLk]
    exact hFunds.1 k a hLk

private theorem commit_live {c c' : Chain} {wm : List TxAccMeta} {db : AccountDb}
    (hAccts : c'.accts = fun k => if metaIsWritable wm k then
      let a := db k
      if a.lamports == 0 then none else some a
    else c.accts k)
    (k : Pubkey) (hWr : metaIsWritable wm k = true) (hLive : (db k).lamports ≠ 0) :
    c'.acctOrEmpty k = db k := by
  have hF : ((db k).lamports == 0) = false :=
    Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
  unfold Chain.acctOrEmpty
  rw [congrFun hAccts k, hWr, ite_eq_left rfl]
  dsimp only
  rw [hF]
  rfl

private theorem commit_same {c c' : Chain} {wm : List TxAccMeta} {db : AccountDb}
    (hFunds : LedgerFunds c)
    (hAccts : c'.accts = fun k => if metaIsWritable wm k then
      let a := db k
      if a.lamports == 0 then none else some a
    else c.accts k)
    (k : Pubkey) (hEq : db k = c.acctOrEmpty k) :
    c'.accts k = c.accts k := by
  rw [congrFun hAccts k]
  by_cases hW : metaIsWritable wm k = true
  · rw [hW, ite_eq_left rfl]
    dsimp only
    rw [hEq]
    cases hLk : c.accts k with
    | none =>
      unfold Chain.acctOrEmpty
      rw [hLk]
      rfl
    | some a =>
      have hF : (a.lamports == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hFunds.1 k a hLk (beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [hLk, hF]
      rfl
  · rw [Bool.eq_false_iff.mpr hW]
    rfl

private theorem ok_of_disp {c : Chain} {pid : Pubkey} {wm : List TxAccMeta}
    {cpiH : VerifyCpiHandler} {linked : List (List UInt8)} {post : SvmState}
    (hDisp : PercolatorVault.dispatch ACC_MEM_LO
      (swapCpi cpiH linked (serializeTx c wm [] settleMaturedIx pid)) = .ok () post) :
    vaultFullOk c pid wm [] settleMaturedIx cpiH linked = true := by
  unfold vaultFullOk vaultDispatchFull Contract.succeeded
  let s0 := serializeTx c wm [] settleMaturedIx pid
  change (match PercolatorVault.dispatch ACC_MEM_LO
      { s0 with cpiHandler := cpiH, linkedCalleeProgs := linked } with
    | .ok _ _ => true
    | .err _ _ => false) = true
  have h1 : PercolatorVault.dispatch ACC_MEM_LO
      { s0 with cpiHandler := cpiH, linkedCalleeProgs := linked } = .ok () post := hDisp
  rw [h1]

private theorem accts_of_disp {c : Chain} {pid : Pubkey} {wm : List TxAccMeta}
    {cpiH : VerifyCpiHandler} {linked : List (List UInt8)}
    {db : AccountDb} {post : SvmState}
    (hDisp : PercolatorVault.dispatch ACC_MEM_LO
      (swapCpi cpiH linked (serializeTx c wm [] settleMaturedIx pid)) = .ok () post)
    (hEnc : Contract.Encodes c ⟨pid, wm, []⟩ db post) :
    (runVaultFull c pid wm [] settleMaturedIx cpiH linked).accts =
      fun k => if metaIsWritable wm k then
        let a := db k
        if a.lamports == 0 then none else some a
      else c.accts k := by
  unfold runVaultFull executeChainTxn
  dsimp only
  let s0 := serializeTx c wm [] settleMaturedIx pid
  change (match PercolatorVault.dispatch ACC_MEM_LO
      { s0 with cpiHandler := cpiH, linkedCalleeProgs := linked } with
    | .ok () s => commitTx c wm [] s
    | .err _ _ => c).accts = _
  have h1 : PercolatorVault.dispatch ACC_MEM_LO
      { s0 with cpiHandler := cpiH, linkedCalleeProgs := linked } = .ok () post := hDisp
  rw [h1]
  funext k
  cases w : metaIsWritable wm k with
  | false => simpa [w] using commitTx_readOnly_eq c wm [] post w
  | true =>
    obtain ⟨j, hj, rfl, nd, eq⟩ := commitTx_writable_slot c wm [] post w
    dsimp only at eq
    rw [hEnc j hj w nd] at eq
    simpa [w] using eq

private theorem cfgEq_vEntry_sPre {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (cpiH : VerifyCpiHandler) (linked : List (List UInt8)) :
    CfgEq (swapCpi cpiH linked (vEntry S STACK_MEM_HI)) (swapCpi cpiH linked S.slots.sPre) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memStackOr_vEntry_sPre {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (cpiH : VerifyCpiHandler) (linked : List (List UInt8)) {u : SvmState} {P : Ptr → Prop}
    (h : MemStackOr (swapCpi cpiH linked S.slots.sPre) u P) :
    MemStackOr (swapCpi cpiH linked (vEntry S STACK_MEM_HI)) u P :=
  fun x hx => h x hx

private theorem mk_cpi_setup
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hSz1856 : ∀ a ∈ withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail, (c.acctOrEmpty a.key).data.size ≤ 1856)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) vault pfl corePid m hLenM)
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (hCS : AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault
      (auditSettleMaturedPayout c vault receipt pfl)) :
    VaultCpiFacts c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) (Nat.le_trans (Nat.le_add_right 11 m) hLenM) ∧
    VaultCoreLedger S hLenM [] [pubkeyToBytes corePid] (auditSettleMaturedPayout c vault receipt pfl) := by
  let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
    splTokenProgId corePid trail
  have hLenM' : 11 + m ≤ wm.length := hLenM
  have hFacts : VaultCpiFacts c wm (Nat.le_trans (Nat.le_add_right 11 m) hLenM') :=
    ⟨hPre.vaultSize, hPre.recSize, hPre.pflOwner, hPre.pflSize, hPre.pflMagic, hPre.capFit⟩
  have hWr (j : Nat) (hj : j < wm.length) (hw : (wm[j]'hj).isWritable = true) :
      metaIsWritable wm (wm[j]'hj).key = true :=
    List.any_eq_true.mpr ⟨wm[j]'hj, List.getElem_mem hj, by simp [hw]⟩
  obtain ⟨hMktEq, hMktLim⟩ := auditPortfolioFresh_mktCount (auditPortfolioFresh_len_le64 hFresh) rfl hFresh
  have hLedger : VaultCoreLedger S hLenM [] [pubkeyToBytes corePid]
      (auditSettleMaturedPayout c vault receipt pfl) :=
    { noReentry := by simp
      directToken := by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
        intro hEq
        exact hPre.coreNotTok (pubkeyToBytes_injective hEq).symm
      tokenProg := rfl
      wrDest := hWr 3 (by omega) rfl
      wrDex := hWr 4 (by omega) rfl
      wrPfl := hWr 5 (by omega) rfl
      wrDexVault := hWr 8 (by omega) rfl
      authMax := Nat.le_trans (hSz1856 ⟨auth, false⟩ (by simp [withdrawVaultMetas])) (by decide)
      tokenMax := Nat.le_trans (hSz1856 ⟨splTokenProgId, false⟩ (by simp [withdrawVaultMetas])) (by decide)
      trailMax := fun k => Nat.le_trans (hSz1856 (wm[11 + k.val]'(by omega)) (List.getElem_mem _)) (by decide)
      authPda := hCS.authPda
      authCurve := hCS.authOffCurve
      dexOwner := hCS.dexOwner
      dexNonExec := hCS.dexNonExec
      dexSize := hCS.dexSize
      dexMagic := hCS.dexMagic
      dexMint := hCS.dexMint
      dexVault := hCS.dexVaultPda
      dexTotalCap := hCS.dexTotalCap
      dexBalance := hCS.dexBalance
      pflNonExec := hCS.pflNonExec
      pflDex := hCS.pflDex
      pflOwner := hCS.pflOwner
      pflCapital := hCS.pflCapital
      pflExitGate := hCS.pflExitGate
      destOwner := hCS.destOwner
      transfer := hCS.transfer
      vaultPda := hCS.vaultPda
      vaultCurve := hCS.vaultOffCurve
      mktCountEq := hMktEq
      mktLimit := hMktLim
      collatFresh := auditPortfolioFresh_to_collatFresh rfl rfl hPre.pflSize hFresh }
  exact ⟨hFacts, hLedger⟩

/-! ### 2. Full-Burn Branch (`burn = r0.shares`) -/

private theorem op9_full_burn
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hSz1856 : ∀ a ∈ withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail, (c.acctOrEmpty a.key).data.size ≤ 1856)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (hDstSz : 165 ≤ (c.acctOrEmpty destTok).data.size)
    (hDexSz : (c.acctOrEmpty dex).data.size = DexOff.size.toNat)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) vault pfl corePid m hLenM)
    (hCoreSpl : 0 < auditSettleMaturedPayout c vault receipt pfl →
      AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault
        (auditSettleMaturedPayout c vault receipt pfl))
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (wClk w0 sTot : SvmState)
    (hP : Op9PreApply (pid := pid) (corePid := corePid) (vault := vault) (receipt := receipt)
      (owner := owner) (destTok := destTok) (dex := dex) (pfl := pfl) (auth := auth) (mint := mint)
      (dexVault := dexVault) (trail := trail)
      (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
        splTokenProgId corePid trail) hLenM S wClk w0 sTot)
    (hFull : (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares =
      (readReceipt (c.acctOrEmpty receipt).data).shares) :
    let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let pay := auditSettleMaturedPayout c vault receipt pfl
    let c' := runVaultCoreSpl c pid corePid wm [] settleMaturedIx
    vaultCoreSplOk c pid corePid wm [] settleMaturedIx = true ∧
    (if 0 < pay then
      WithdrawPayEffects c c' vault receipt owner destTok dex pfl dexVault burn pay (burn == r0.shares)
    else
      WithdrawZeroEffects c c' vault receipt owner burn (burn == r0.shares)) := by
  intro wm r0 burn pay c'
  let v0 := readVault (c.acctOrEmpty vault).data
  let ix := settleMaturedIx
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hWr (j : Nat) (hj : j < wm.length) (hw : (wm[j]'hj).isWritable = true) :
      metaIsWritable wm (wm[j]'hj).key = true :=
    List.any_eq_true.mpr ⟨wm[j]'hj, List.getElem_mem hj, by simp [hw]⟩
  have hWrV : metaIsWritable wm vault = true := hWr 0 (by omega) rfl
  have hWrR : metaIsWritable wm receipt = true := hWr 1 (by omega) rfl
  have hWrO : metaIsWritable wm owner = true := hWr 2 (by omega) rfl
  have hWrDt : metaIsWritable wm destTok = true := hWr 3 (by omega) rfl
  have hWrD : metaIsWritable wm dex = true := hWr 4 (by omega) rfl
  have hWrP : metaIsWritable wm pfl = true := hWr 5 (by omega) rfl
  have hWrDV : metaIsWritable wm dexVault = true := hWr 8 (by omega) rfl
  have hNe (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :=
    prefix_key_ne S hLenM hi hj hne
  have hNeVR : vault ≠ receipt := hNe 0 1 (by omega) (by omega) (by decide)
  have hNeVO : vault ≠ owner := hNe 0 2 (by omega) (by omega) (by decide)
  have hNeRO : receipt ≠ owner := hNe 1 2 (by omega) (by omega) (by decide)
  have hVLive : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_size_pos hPre.ledgerFunds (by
    rw [hPre.vaultSize]
    decide)
  have hRLive : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_size_pos hPre.ledgerFunds (by
    rw [hPre.recSize]
    decide)
  let runtime := coreSplCpiHandler corePid pid
  let linked := [pubkeyToBytes corePid]
  let st := swapCpi runtime linked S.slots.sPre
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hSpLen : S.slots.specs.length = wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hWmLt64 : wm.length < 2 ^ 64 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using S.slots.validInput.lenLt64
  have hImg (j : Nat) (hj : j < 11 + m) := AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨j, hj⟩ rfl
  have hBnd (j : Nat) (hj : j < 11 + m) := slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdSpec j hj)
  have hEnd (j : Nat) (hj : j < 11 + m) :
      (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by
    have h0 := (hBnd j hj).1.2
    have hL : (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[j]'(by omega)).key).data.size := (hImg j hj).2.size
    change (S.slots.slotPtr j).toNat +
      (88 + (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hDPtr (j : Nat) (hj : j < 11 + m) : (S.slots.dataPtr j).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hEnd j hj
      omega)
  have hE0V : (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 0 (by omega)
    change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size < 2 ^ 64 at h
    rw [hPre.vaultSize] at h
    exact h
  have hE1R : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 1 (by omega)
    change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size < 2 ^ 64 at h
    rw [hPre.recSize] at h
    exact h
  have hD0 := hDPtr 0 (by omega)
  have hD1 := hDPtr 1 (by omega)
  have hReg : Registered (wm[10]'(by omega)).key
      (fun k => if k == corePid then some Core.dispatch else none)
      (fun mem inv => (defaultCpiHandler mem inv, none)) pid [] :=
    coreSplRegistered hPre.pidNotTok hPre.pidNotSys hPre.coreNotTok hPre.coreNot22 hPre.coreNotSys
  have hMemLinked : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked := List.mem_singleton.mpr rfl
  have hFull' : burn = r0.shares := hFull
  have hBeqT : (burn == r0.shares) = true := beq_iff_eq.mpr hFull'
  rw [hBeqT]
  have hRem0 : r0.shares - burn = 0 := by
    rw [hFull']
    exact UInt64.sub_self _
  have hLamFit := hPre.fullLamFit hFull
  have hE2 := hEnd 2 (by omega)
  have hDisj01 := slot_disj_of_nonDup S (a := 0) (b := 1) (by omega) (by omega) (by decide)
    (hNdSpec 0 (by omega)) (hNdSpec 1 (by omega))
  have hDisj12 := slot_disj_of_nonDup S (a := 1) (b := 2) (by omega) (by omega) (by decide)
    (hNdSpec 1 (by omega)) (hNdSpec 2 (by omega))
  have hLamSlot (j : Nat) (hj : j < 11 + m) :
      sTot.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) = (c.acctOrEmpty (wm[j]'(by omega)).key).lamports := by
    have hBj := hBnd j hj
    have hEj := hEnd j hj
    have hOff : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hD0' : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := hD0
    have hD1' : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := hD1
    have hEq : sTot.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) =
        st.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) := by
      refine readU64_eq_of_mem_agree (by omega) fun z hz => hP.memStTot z fun bad => ?_
      rcases bad with hLo | h0 | h1
      · have hBj1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat := hBj.1.1
        have := hz.1
        omega
      · by_cases hj0 : j = 0
        · subst hj0
          have := h0.1
          have := hz.2
          omega
        · have hD := slot_disj_of_nonDup S (a := 0) (b := j) (by omega) (by omega) (Ne.symm hj0)
            (hNdSpec 0 (by omega)) (hNdSpec j hj)
          rcases hD with hL | hR
          · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr j).toNat at hL
            rw [hPre.vaultSize] at hL
            have := h0.2
            have := hz.1
            omega
          · change (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size ≤
              (S.slots.slotPtr 0).toNat at hR
            have := h0.1
            have := hz.2
            omega
      · by_cases hj1 : j = 1
        · subst hj1
          have := h1.1
          have := hz.2
          omega
        · have hD := slot_disj_of_nonDup S (a := 1) (b := j) (by omega) (by omega) (Ne.symm hj1)
            (hNdSpec 1 (by omega)) (hNdSpec j hj)
          rcases hD with hL | hR
          · change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size ≤ (S.slots.slotPtr j).toNat at hL
            rw [hPre.recSize] at hL
            have := h1.2
            have := hz.1
            omega
          · change (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size ≤
              (S.slots.slotPtr 1).toNat at hR
            have := h1.1
            have := hz.2
            omega
    have hSv := hValidSt.slotsValid j (by omega)
    have hDj := hNdSpec j hj
    simp only [ValidAccSlot, hDj, Bool.false_eq_true, ↓reduceIte] at hSv
    have hF := (txAccSpecs_nonDup_fields c wm [] (by omega) hDj).2.2.1
    have hSvLam : st.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) =
        (S.slots.specs[j]'(by omega)).lamports := hSv.2.2.2.2.2.2.1
    exact hEq.trans (hSvLam.trans hF)
  obtain ⟨tClose, hCloseRun, hInData, hInOL, hInRL, hOut, hClSp, hClAlloc, hClSlot, hClCfg⟩ :=
    pvCloseReceipt_fwd (rSlot := S.slots.slotPtr 1) (oSlot := S.slots.slotPtr 2) (s := sTot)
      hE1R (by omega)
      (by
        rcases hDisj12 with hL | hR
        · left
          change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size ≤ (S.slots.slotPtr 2).toNat at hL
          rw [hPre.recSize] at hL
          exact hL
        · right
          change (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size ≤ (S.slots.slotPtr 1).toNat at hR
          omega)
      (by
        rw [hLamSlot 1 (by omega), hLamSlot 2 (by omega)]
        exact hLamFit)
  have hApplyClose : pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (r0.shares - burn) burn sTot =
      .ok () tClose := by
    unfold pvApplyWithdrawReceipt
    rw [hRem0]
    exact hCloseRun
  let cClose := closeChain c receipt owner
  let SClose := closePrefix S hLenM
  let aClose := settleCloseDataLocal vault receipt v0 burn
  have hRelCl := closeChain_specs_rel (c := c) hNeRO wm []
  have hPtrCl (j : Nat) (hj : j < 11 + m) : SClose.slots.slotPtr j = S.slots.slotPtr j :=
    accPtr_eq_of_rel hRelCl ACC_MEM_LO j
  have hDPtrCl (j : Nat) (hj : j < 11 + m) : SClose.slots.dataPtr j = S.slots.dataPtr j :=
    congrArg AccountView.dataPtr (hPtrCl j hj)
  have hClLamMem1 (x : Ptr) (hIn1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8) :
      (vEntry SClose STACK_MEM_HI).mem x = 0 := by
    have hL72 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    exact (mem_eq_u64Byte_of_readU64 (by omega) (closeChain_entry_lamports S hLenM STACK_MEM_HI).1 hIn1).trans
      (u64Byte_zero _ (by omega))
  have hClLamMem2 (x : Ptr) (hIn2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8) :
      (vEntry SClose STACK_MEM_HI).mem x =
        u64Byte ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports)
          (x.toNat - (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat) := by
    have hL72 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    exact mem_eq_u64Byte_of_readU64 (by omega) (closeChain_entry_lamports S hLenM STACK_MEM_HI).2 hIn2
  have hCloseMem : MemStackOr (swapCpi runtime linked (vEntry SClose STACK_MEM_HI)) tClose
      (vaultLocalWrites (SClose.slots.slotPtr 0) (SClose.slots.slotPtr 1)) := by
    rw [hPtrCl 0 (by omega), hPtrCl 1 (by omega)]
    intro x hx
    have hOutD1 : ¬ ((S.slots.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + PvRecOff.size.toNat) :=
      fun h => hx (Or.inr (Or.inr h))
    by_cases hIn1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8
    · rw [hInRL x hIn1]
      exact (hClLamMem1 x hIn1).symm
    · by_cases hIn2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8
      · rw [hInOL x hIn2, hLamSlot 1 (by omega), hLamSlot 2 (by omega)]
        exact (hClLamMem2 x hIn2).symm
      · rw [hOut x hOutD1 hIn2 hIn1, hP.memStTot x hx]
        exact (closeChain_mem_eq S hLenM STACK_MEM_HI x hIn1 hIn2).symm
  have hPvPendFit : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hTotFit : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hCumFit : PvRecOff.cumShareSlots.toNat + 8 ≤ PvRecOff.size.toNat := by decide
  have hLastFit : PvRecOff.lastAccrualSlot.toNat + 8 ≤ PvRecOff.size.toNat := by decide
  have hOffP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
      (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
  have hOffS : (S.slots.dataPtr 0 + PvOff.totalShares).toNat =
      (S.slots.dataPtr 0).toNat + PvOff.totalShares.toNat := u64_add_toNat_noWrap (by omega)
  have hOffC : (S.slots.dataPtr 1 + PvRecOff.cumShareSlots).toNat =
      (S.slots.dataPtr 1).toNat + PvRecOff.cumShareSlots.toNat := u64_add_toNat_noWrap (by omega)
  have hOffL : (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot).toNat =
      (S.slots.dataPtr 1).toNat + PvRecOff.lastAccrualSlot.toNat := u64_add_toNat_noWrap (by omega)
  have hLimP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
  have hLimS : (S.slots.dataPtr 0 + PvOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by omega
  have hLimC : (S.slots.dataPtr 1 + PvRecOff.cumShareSlots).toNat + 8 ≤ 2 ^ 64 := by omega
  have hLimL : (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot).toNat + 8 ≤ 2 ^ 64 := by omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hCloseEnc : Contract.Encodes cClose ⟨pid, wm, []⟩ (aClose.apply cClose.acctOrEmpty) tClose := by
    let wClose : SvmState := { w0 with
      mem := fun x =>
        if (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8 then
          SClose.slots.sPre.mem x
        else if (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8 then
          SClose.slots.sPre.mem x
        else w0.mem x }
    have hMemWCl : MemStackOr SClose.slots.sPre wClose (fun _ => False) := by
      intro x hx
      dsimp only [wClose]
      by_cases h1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2, hP.memW0 x hx]
          exact (closeChain_mem_eq S hLenM STACK_MEM_HI x h1 h2).symm
    have hDone : tClose.mem =
        (Contract.writeWords (SClose.slots.dataPtr 1)
          (Contract.writeWords (SClose.slots.dataPtr 0) wClose (settleVaultWords v0 burn))
          closedRecWords).mem := by
      funext x
      rw [hDPtrCl 0 (by omega), hDPtrCl 1 (by omega), writeWords_closedRecWords_mem _ _ (by omega) x]
      by_cases hInD1 : (S.slots.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + PvRecOff.size.toNat
      · rw [ite_eq_left hInD1, hInData x hInD1]
        rfl
      · rw [ite_eq_right hInD1]
        have hDisjLam0 (j : Nat) (hj : j = 1 ∨ j = 2)
            (hLam : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
              x.toNat < (S.slots.slotPtr j + ABI.accLamportsOffset).toNat + 8)
            (off0 : UInt64) (ho0 : off0.toNat + 8 ≤ PvOff.size.toNat)
            (hIn0 : inSpan (S.slots.dataPtr 0 + off0) 8 x) : False := by
          have hA0 : (S.slots.dataPtr 0 + off0).toNat = (S.slots.dataPtr 0).toNat + off0.toNat :=
            u64_add_toNat_noWrap (by omega)
          have hEj := hEnd j (by omega)
          have hL72 : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
            u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
          have hDj := slot_disj_of_nonDup S (a := 0) (b := j) (by omega) (by omega) (by omega)
            (hNdSpec 0 (by omega)) (hNdSpec j (by omega))
          rcases hDj with hL | hR
          · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr j).toNat at hL
            rw [hPre.vaultSize] at hL
            have := hIn0.2
            omega
          · change (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size ≤
              (S.slots.slotPtr 0).toNat at hR
            have := hIn0.1
            omega
        by_cases hIn1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8
        · rw [hInRL x hIn1]
          dsimp only [settleVaultWords, Contract.writeWords]
          rw [mem_writeU64_outside_span _ _ _ _ hLimS (fun h => hDisjLam0 1 (Or.inl rfl) hIn1 _ (by decide) h),
            mem_writeU64_outside_span _ _ _ _ hLimP (fun h => hDisjLam0 1 (Or.inl rfl) hIn1 _ (by decide) h)]
          dsimp only [wClose]
          rw [ite_eq_left hIn1]
          exact (hClLamMem1 x hIn1).symm
        · by_cases hIn2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
              x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8
          · rw [hInOL x hIn2, hLamSlot 1 (by omega), hLamSlot 2 (by omega)]
            dsimp only [settleVaultWords, Contract.writeWords]
            rw [mem_writeU64_outside_span _ _ _ _ hLimS (fun h => hDisjLam0 2 (Or.inr rfl) hIn2 _ (by decide) h),
              mem_writeU64_outside_span _ _ _ _ hLimP (fun h => hDisjLam0 2 (Or.inr rfl) hIn2 _ (by decide) h)]
            dsimp only [wClose]
            rw [ite_eq_right hIn1, ite_eq_left hIn2]
            exact (hClLamMem2 x hIn2).symm
          · rw [hOut x hInD1 hIn2 hIn1, hP.sTotMem x]
            rw [mem_writeU64_outside_span _ _ _ _ hLimL (fun h => hInD1 ⟨by
                have := h.1
                omega, by
                have := h.2
                omega⟩),
              mem_writeU64_outside_span _ _ _ _ hLimC (fun h => hInD1 ⟨by
                have := h.1
                omega, by
                have := h.2
                omega⟩)]
            dsimp only [settleVaultWords, Contract.writeWords]
            by_cases hInS : inSpan (S.slots.dataPtr 0 + PvOff.totalShares) 8 x
            · rw [mem_writeU64_in_span _ _ _ x hLimS hInS, mem_writeU64_in_span _ _ _ x hLimS hInS]
            · rw [mem_writeU64_outside_span _ _ _ _ hLimS hInS, mem_writeU64_outside_span _ _ _ _ hLimS hInS]
              by_cases hInP : inSpan (S.slots.dataPtr 0 + PvOff.totalPendingShares) 8 x
              · rw [mem_writeU64_in_span _ _ _ x hLimP hInP, mem_writeU64_in_span _ _ _ x hLimP hInP]
              · rw [mem_writeU64_outside_span _ _ _ _ hLimP hInP, mem_writeU64_outside_span _ _ _ _ hLimP hInP]
                dsimp only [wClose]
                rw [ite_eq_right hIn1, ite_eq_right hIn2]
    have hSzVCl : (SClose.slots.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat :=
      (congrArg ByteArray.size (closeChain_meta (c := c) hNeRO vault).2.2.1).trans hPre.vaultSize
    have hSzRCl : (SClose.slots.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat :=
      (congrArg ByteArray.size (closeChain_meta (c := c) hNeRO receipt).2.2.1).trans hPre.recSize
    have h0Lt : 0 < wm.length := by omega
    have h1Lt : 1 < wm.length := by omega
    have hNdCl0 : SClose.slots.nonDup ⟨0, h0Lt⟩ = true := SClose.full ⟨0, h0Lt⟩ (show 0 < 11 + m by omega)
    have hNdCl1 : SClose.slots.nonDup ⟨1, h1Lt⟩ = true := SClose.full ⟨1, h1Lt⟩ (show 1 < 11 + m by omega)
    exact Query.Update2.encode_words2 (s := ⟨pid, wm, []⟩) (b := SClose.slots) (i := ⟨0, h0Lt⟩) (j := ⟨1, h1Lt⟩)
      hNdCl0 hNdCl1 hNeVR (hSzVCl.symm ▸ settle_vault_words_fits v0 burn)
      (hSzRCl.symm ▸ closedRecWords_fits) hMemWCl hDone
  have hAppClV : aClose.apply cClose.acctOrEmpty vault =
      (Contract.words vault (settleVaultWords v0 burn)).apply c.acctOrEmpty vault := by
    dsimp only [aClose, settleCloseDataLocal, Contract.apply]
    rw [words_apply_other vault receipt _ _ hNeVR]
    have hV0 : cClose.acctOrEmpty vault = c.acctOrEmpty vault := by
      rw [closeChain_acctOrEmpty hNeRO, ite_eq_right hNeVR, ite_eq_right hNeVO]
    dsimp only [settleVaultWords, Contract.words, Contract.apply]
    simp only [hV0]
  have hAppClOther (k : Pubkey) (hV : k ≠ vault) (hR : k ≠ receipt) :
      aClose.apply cClose.acctOrEmpty k = cClose.acctOrEmpty k := by
    dsimp only [aClose, settleCloseDataLocal, Contract.apply]
    rw [words_apply_other k receipt _ _ hR, words_apply_other k vault _ _ hV]
  have hCloseEncC : Contract.Encodes c ⟨pid, wm, []⟩ (aClose.apply cClose.acctOrEmpty) tClose := by
    intro j hj _ hWrJ hNdJ
    have hNdClJ : ((txAccSpecs cClose wm [])[j]'(by
        rw [txAccSpecs_length]
        exact hj)).isDup = false :=
      (hRelCl.getElem j (by
        rw [txAccSpecs_length]
        exact hj) (by
        rw [txAccSpecs_length]
        exact hj)).1.trans hNdJ
    have hE := hCloseEnc j hj hWrJ hNdClJ
    rw [accPtr_eq_of_rel hRelCl ACC_MEM_LO j,
      (closeChain_meta (c := c) hNeRO (wm[j]'hj).key).2.2.2] at hE
    exact hE
  have hVReadsCl := settleVaultWords_reads c.acctOrEmpty vault v0 burn hPre.vaultSize
  have hTotVCl : byteArrayReadU64 (aClose.apply cClose.acctOrEmpty vault).data PvOff.totalShares.toNat =
      v0.totalShares - burn := by
    rw [hAppClV]
    exact hVReadsCl.1
  have hPendVCl : byteArrayReadU64 (aClose.apply cClose.acctOrEmpty vault).data
      PvOff.totalPendingShares.toNat = v0.totalPendingShares - burn := by
    rw [hAppClV]
    exact hVReadsCl.2
  have hPendDecCl : withdrawPendDec burn burn = burn := by
    unfold withdrawPendDec
    exact ite_eq_left (UInt64.le_refl burn)
  have hRecLam0Cl : (aClose.apply cClose.acctOrEmpty receipt).lamports = 0 := by
    dsimp only [aClose, settleCloseDataLocal, Contract.apply]
    rw [Contract.words_lamports, Contract.words_lamports, closeChain_acctOrEmpty hNeRO, ite_eq_left rfl]
  have hOwnLamCl : (aClose.apply cClose.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
    rw [hAppClOther owner hNeVO.symm hNeRO.symm, closeChain_acctOrEmpty hNeRO,
      ite_eq_right hNeRO.symm, ite_eq_left rfl]
  have hSumPos : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0 := by
    intro h0
    have h1 : ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports).toNat = 0 :=
      congrArg UInt64.toNat h0
    rw [u64_add_toNat_noWrap hLamFit] at h1
    exact hRLive (UInt64.toNat_inj.mp (Nat.eq_zero_of_add_eq_zero_left h1))
  let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
  by_cases hPos : 0 < pay
  · simp only [hPos, ↓reduceIte]
    have hCS := hCoreSpl hPos
    obtain ⟨_, hLedger⟩ := mk_cpi_setup hLenM hSz1856 hPre hFresh S hCS
    have hFactsCl : VaultCpiFacts cClose wm hLen11 :=
      ⟨(congrArg ByteArray.size (closeChain_meta (c := c) hNeRO vault).2.2.1).trans hPre.vaultSize,
       (congrArg ByteArray.size (closeChain_meta (c := c) hNeRO receipt).2.2.1).trans hPre.recSize,
       (closeChain_meta (c := c) hNeRO pfl).2.1.trans hPre.pflOwner,
       (congrArg ByteArray.size (closeChain_meta (c := c) hNeRO pfl).2.2.1).trans hPre.pflSize,
       by
         have hD5 := (closeChain_meta (c := c) hNeRO pfl).2.2.1
         change (PortfolioHeader.readBytes (cClose.acctOrEmpty pfl).data).magic = MAGIC_PORTFOLIO
         rw [hD5]
         exact hPre.pflMagic,
       by
         have hD5 := (closeChain_meta (c := c) hNeRO pfl).2.2.1
         change (PortfolioHeader.readBytes (cClose.acctOrEmpty pfl).data).capital.toNat +
           (PortfolioHeader.readBytes (cClose.acctOrEmpty pfl).data).totalLockedMm.toNat < 2 ^ 64
         rw [hD5]
         exact hPre.capFit⟩
    have hClCore :
        aClose.apply cClose.acctOrEmpty dex = cClose.acctOrEmpty dex ∧
        aClose.apply cClose.acctOrEmpty pfl = cClose.acctOrEmpty pfl ∧
        aClose.apply cClose.acctOrEmpty dexVault = cClose.acctOrEmpty dexVault ∧
        aClose.apply cClose.acctOrEmpty destTok = cClose.acctOrEmpty destTok :=
      ⟨hAppClOther dex (hNe 4 0 (by omega) (by omega) (by decide)) (hNe 4 1 (by omega) (by omega) (by decide)),
       hAppClOther pfl (hNe 5 0 (by omega) (by omega) (by decide)) (hNe 5 1 (by omega) (by omega) (by decide)),
       hAppClOther dexVault (hNe 8 0 (by omega) (by omega) (by decide)) (hNe 8 1 (by omega) (by omega) (by decide)),
       hAppClOther destTok (hNe 3 0 (by omega) (by omega) (by decide)) (hNe 3 1 (by omega) (by omega) (by decide))⟩
    have hRoomCl : StackRoom tClose 1265 := by
      rw [StackRoom, hClSp, hP.sTotSp]
      exact hP.roomW
    have hCfgCl : CfgEq (swapCpi runtime linked (vEntry SClose STACK_MEM_HI)) tClose :=
      (closeChain_cfgEq S hLenM runtime linked STACK_MEM_HI).trans
        ((cfgEq_vEntry_sPre S runtime linked).trans (hP.sTotCfg.trans hClCfg))
    obtain ⟨post, hCpiRun, hWb⟩ := vault_cpi_transfer7_exec (d := 0) (caller := pid) (stack := [])
      SClose hLenM hFactsCl hPos (closeLedger S hLenM hLedger) hReg hMemLinked
      (sp := STACK_MEM_HI) (a := aClose) (mid := tClose) (mktStart := mktStart)
      hRoomCl (hClAlloc.trans hP.sTotAlloc) (hClSlot.trans hP.sTotSlot) hCfgCl
      hCloseMem (fun hm => by
        rw [hPtrCl 11 (by omega)]
        exact ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
          change 11 < wm.length
          omega))) hClCore hCloseEnc
    have hBumpT : tClose.readU8 (S.slots.dataPtr 0 + PvOff.pdaBump) =
        byteArrayRead (cClose.acctOrEmpty vault).data PvOff.pdaBump.toNat := by
      have hVB := settleVaultWords_bump c.acctOrEmpty vault v0 burn hPre.vaultSize
      rw [(closeChain_meta (c := c) hNeRO vault).2.2.1]
      exact read_bump_of_encodes S (by omega) rfl hWrV (hNdSpec 0 (by omega)) hCloseEncC
        (by
          rw [hAppClV]
          exact hVB.1)
        (by
          rw [hAppClV]
          exact hVB.2)
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () post := by
      rw [hP.dispatchToApply, bind_ok hApplyClose, ite_eq_left hPos]
      have hPtrs : SClose.slots.slotPtr 0 = S.slots.slotPtr 0 ∧ SClose.slots.slotPtr 3 = S.slots.slotPtr 3 ∧
          SClose.slots.slotPtr 4 = S.slots.slotPtr 4 ∧ SClose.slots.slotPtr 5 = S.slots.slotPtr 5 ∧
          SClose.slots.slotPtr 6 = S.slots.slotPtr 6 ∧ SClose.slots.slotPtr 7 = S.slots.slotPtr 7 ∧
          SClose.slots.slotPtr 8 = S.slots.slotPtr 8 ∧ SClose.slots.slotPtr 9 = S.slots.slotPtr 9 ∧
          SClose.slots.slotPtr 10 = S.slots.slotPtr 10 :=
        ⟨hPtrCl 0 (by omega), hPtrCl 3 (by omega), hPtrCl 4 (by omega), hPtrCl 5 (by omega),
         hPtrCl 6 (by omega), hPtrCl 7 (by omega), hPtrCl 8 (by omega), hPtrCl 9 (by omega),
         hPtrCl 10 (by omega)⟩
      rw [hPtrs.1, hPtrs.2.1, hPtrs.2.2.1, hPtrs.2.2.2.1, hPtrs.2.2.2.2.1, hPtrs.2.2.2.2.2.1,
        hPtrs.2.2.2.2.2.2.1, hPtrs.2.2.2.2.2.2.2.1, hPtrs.2.2.2.2.2.2.2.2] at hCpiRun
      have hB0 := hBnd 0 (by omega)
      have hB01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
      have hRoom56 : StackRoom tClose 56 := ⟨by
        have := hRoomCl.1
        omega, hRoomCl.2⟩
      exact loadBump_after_accs7 hRoom56 hB01 hE0V hBumpT hCpiRun
    let fullBody := coreCollatContract dex pfl mint dexVault destTok (aClose.apply cClose.acctOrEmpty) pay
    let fullScope := coreCollatScope corePid dex pfl auth destTok mint dexVault splTokenProgId (vaultTrailKeys hLenM)
    have hPostEncCl : Contract.Encodes cClose ⟨pid, wm, []⟩
        ((Contract.seq aClose (.invoke fullScope fullBody)).apply cClose.acctOrEmpty) post :=
      encodes_of_cpi_writeback_core hCloseEnc hWb
    have hPostEncC : Contract.Encodes c ⟨pid, wm, []⟩
        ((Contract.seq aClose (.invoke fullScope fullBody)).apply cClose.acctOrEmpty) post := by
      intro j hj _ hWrJ hNdJ
      have hNdClJ : ((txAccSpecs cClose wm [])[j]'(by
          rw [txAccSpecs_length]
          exact hj)).isDup = false :=
        (hRelCl.getElem j (by
          rw [txAccSpecs_length]
          exact hj) (by
          rw [txAccSpecs_length]
          exact hj)).1.trans hNdJ
      have hE := hPostEncCl j hj hWrJ hNdClJ
      rw [accPtr_eq_of_rel hRelCl ACC_MEM_LO j,
        (closeChain_meta (c := c) hNeRO (wm[j]'hj).key).2.2.2] at hE
      exact hE
    let postDb := (Contract.seq aClose (.invoke fullScope fullBody)).apply cClose.acctOrEmpty
    have hAccts := accts_of_disp hDisp hPostEncC
    have hOk := ok_of_disp hDisp
    have hBodySkip (k : Pubkey) (hD : k ≠ dex) (hP' : k ≠ pfl) (hDV : k ≠ dexVault) (hDT : k ≠ destTok) :
        postDb k = aClose.apply cClose.acctOrEmpty k :=
      coreCollatContract_apply_other (mint := mint) k hD hP' hDV hDT
    have hPostLive (k : Pubkey) (hW : metaIsWritable wm k = true) (hL : (postDb k).lamports ≠ 0) :
        c'.acctOrEmpty k = postDb k := by
      have hF : ((postDb k).lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hL (beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [congrFun hAccts k, hW, ite_eq_left rfl]
      dsimp only
      rw [hF]
      rfl
    have hClC (k : Pubkey) (hR : k ≠ receipt) (hO : k ≠ owner) : cClose.acctOrEmpty k = c.acctOrEmpty k := by
      rw [closeChain_acctOrEmpty hNeRO, ite_eq_right hR, ite_eq_right hO]
    have hLamBody (k : Pubkey) : (postDb k).lamports = (aClose.apply cClose.acctOrEmpty k).lamports :=
      coreCollatContract_lamports (mint := mint) k
    have hLiveAt (k : Pubkey) (hSz : 0 < (c.acctOrEmpty k).data.size)
        (hEq : aClose.apply cClose.acctOrEmpty k = c.acctOrEmpty k) : (postDb k).lamports ≠ 0 := by
      rw [hLamBody, hEq]
      exact live_of_size_pos hPre.ledgerFunds hSz
    have hCoreEq :
        aClose.apply cClose.acctOrEmpty dex = c.acctOrEmpty dex ∧
        aClose.apply cClose.acctOrEmpty pfl = c.acctOrEmpty pfl ∧
        aClose.apply cClose.acctOrEmpty dexVault = c.acctOrEmpty dexVault ∧
        aClose.apply cClose.acctOrEmpty destTok = c.acctOrEmpty destTok :=
      ⟨hClCore.1.trans (hClC dex (hNe 4 1 (by omega) (by omega) (by decide))
        (hNe 4 2 (by omega) (by omega) (by decide))),
       hClCore.2.1.trans (hClC pfl (hNe 5 1 (by omega) (by omega) (by decide))
        (hNe 5 2 (by omega) (by omega) (by decide))),
       hClCore.2.2.1.trans (hClC dexVault (hNe 8 1 (by omega) (by omega) (by decide))
        (hNe 8 2 (by omega) (by omega) (by decide))),
       hClCore.2.2.2.trans (hClC destTok (hNe 3 1 (by omega) (by omega) (by decide))
        (hNe 3 2 (by omega) (by omega) (by decide)))⟩
    have hCoreEff := withdrawVault_core_effects S hLenM hLedger hPre.pflSize hPre.coreNotTok
      hCoreEq.1 hCoreEq.2.1 hCoreEq.2.2.1 hCoreEq.2.2.2
      (hPostLive dex hWrD (hLiveAt dex (by
        rw [hDexSz]
        decide) hCoreEq.1))
      (hPostLive pfl hWrP (hLiveAt pfl (by
        rw [hPre.pflSize]
        decide) hCoreEq.2.1))
      (hPostLive dexVault hWrDV (hLiveAt dexVault (by
        rw [hCS.transfer.srcSize]
        decide) hCoreEq.2.2.1))
      (hPostLive destTok hWrDt (hLiveAt destTok (by omega) hCoreEq.2.2.2))
    refine ⟨hOk, ?_⟩
    unfold WithdrawPayEffects
    dsimp only
    have hPostV : c'.acctOrEmpty vault = aClose.apply cClose.acctOrEmpty vault := by
      have hEq := hBodySkip vault (hNe 0 4 (by omega) (by omega) (by decide))
        (hNe 0 5 (by omega) (by omega) (by decide))
        (hNe 0 8 (by omega) (by omega) (by decide))
        (hNe 0 3 (by omega) (by omega) (by decide))
      exact (hPostLive vault hWrV (by
        rw [hEq, hAppClV, Contract.words_lamports]
        exact hVLive)).trans hEq
    have hRecNone : c'.accts receipt = none := by
      have hEq := hBodySkip receipt (hNe 1 4 (by omega) (by omega) (by decide))
        (hNe 1 5 (by omega) (by omega) (by decide))
        (hNe 1 8 (by omega) (by omega) (by decide))
        (hNe 1 3 (by omega) (by omega) (by decide))
      rw [congrFun hAccts receipt, hWrR, ite_eq_left rfl]
      dsimp only
      change (if ((postDb receipt).lamports == 0) = true then none else some (postDb receipt)) = none
      rw [hEq, hRecLam0Cl]
      rfl
    have hOwnLam : (c'.acctOrEmpty owner).lamports =
        (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
      have hEq := hBodySkip owner (hNe 2 4 (by omega) (by omega) (by decide))
        (hNe 2 5 (by omega) (by omega) (by decide))
        (hNe 2 8 (by omega) (by omega) (by decide))
        (hNe 2 3 (by omega) (by omega) (by decide))
      rw [hPostLive owner hWrO (by
        rw [hEq, hOwnLamCl]
        exact hSumPos), hEq, hOwnLamCl]
    refine ⟨by
      change byteArrayReadU64 _ PvOff.totalShares.toNat = _
      rw [hPostV]
      exact hTotVCl,
      by
      change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
      rw [hPostV, hPendDecCl]
      exact hPendVCl,
      ⟨hRecNone, hOwnLam⟩, hCoreEff.1, hCoreEff.2.2.1, hCoreEff.2.2.2.2.1,
      hCoreEff.2.2.2.2.2.2.1, hCoreEff.2.2.2.2.2.2.2.2.1,
      fun k hV hR hO hDT hD hP' hDV => ?_⟩
    rw [congrFun hAccts k]
    by_cases hW : metaIsWritable wm k = true
    · rw [hW]
      simp only [↓reduceIte]
      have hEq : postDb k = c.acctOrEmpty k := by
        rw [hBodySkip k hD hP' hDV hDT, hAppClOther k hV hR, hClC k hR hO]
      change (if ((postDb k).lamports == 0) = true then none else some (postDb k)) = c.accts k
      rw [hEq]
      cases hLk : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      | some a =>
        have hF : (a.lamports == 0) = false :=
          Bool.eq_false_iff.mpr fun h => hPre.ledgerFunds.1 k a hLk (beq_iff_eq.mp h)
        unfold Chain.acctOrEmpty
        rw [hLk, hF]
        rfl
    · rw [Bool.eq_false_iff.mpr hW]
      rfl
  · simp only [hPos, ↓reduceIte]
    have hPay0 : pay = 0 := UInt64.toNat_inj.mp (by
      have hZ : (0 : UInt64).toNat = 0 := rfl
      have : ¬ (0 < pay.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega)
    have hGate : pvRequireExitGate (S.slots.dataPtr 5) pay tClose = .ok () tClose := by
      rw [hPay0]
      have h51 : pfl ≠ receipt := hNe 5 1 (by omega) (by omega) (by decide)
      have h52 : pfl ≠ owner := hNe 5 2 (by omega) (by omega) (by decide)
      exact op9_pay_zero_gate S (by omega) rfl hWrP (hNdSpec 5 (by omega))
        (hBnd 5 (by omega)).1.1 (hEnd 5 (by omega)) (hDPtr 5 (by omega))
        hPre.pflSize hPre.capFit hCloseEncC
        ((hAppClOther pfl (hNe 5 0 (by omega) (by omega) (by decide)) h51).trans (by
          rw [closeChain_acctOrEmpty hNeRO, ite_eq_right h51, ite_eq_right h52]
          rfl))
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () tClose := by
      rw [hP.dispatchToApply, bind_ok hApplyClose, ite_eq_right hPos]
      exact hGate
    have hAccts := accts_of_disp hDisp hCloseEncC
    have hOk := ok_of_disp hDisp
    have hPostV : c'.acctOrEmpty vault = aClose.apply cClose.acctOrEmpty vault := by
      have hF : ((aClose.apply cClose.acctOrEmpty vault).lamports == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hVLive (by
          rw [hAppClV, Contract.words_lamports] at h
          exact beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [congrFun hAccts vault, hWrV, ite_eq_left rfl]
      dsimp only
      rw [hF]
      rfl
    have hRecNone : c'.accts receipt = none := by
      rw [congrFun hAccts receipt, hWrR, ite_eq_left rfl]
      dsimp only
      rw [hRecLam0Cl]
      rfl
    have hOwnLam : (c'.acctOrEmpty owner).lamports =
        (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
      have hF : ((aClose.apply cClose.acctOrEmpty owner).lamports == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hSumPos (hOwnLamCl ▸ beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [congrFun hAccts owner, hWrO, ite_eq_left rfl]
      dsimp only
      rw [hF]
      exact hOwnLamCl
    refine ⟨hOk, by
      unfold WithdrawZeroEffects
      dsimp only
      refine ⟨by
        change byteArrayReadU64 _ PvOff.totalShares.toNat = _
        rw [hPostV]
        exact hTotVCl,
        by
        change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
        rw [hPostV, hPendDecCl]
        exact hPendVCl,
        ⟨hRecNone, hOwnLam⟩, fun k hV hR hO => ?_⟩
      rw [congrFun hAccts k]
      by_cases hW : metaIsWritable wm k = true
      · rw [hW]
        simp only [↓reduceIte]
        rw [hAppClOther k hV hR, closeChain_acctOrEmpty hNeRO, ite_eq_right hR, ite_eq_right hO]
        cases hLk : c.accts k with
        | none =>
          unfold Chain.acctOrEmpty
          rw [hLk]
          rfl
        | some a =>
          have hF : (a.lamports == 0) = false :=
            Bool.eq_false_iff.mpr fun h => hPre.ledgerFunds.1 k a hLk (beq_iff_eq.mp h)
          unfold Chain.acctOrEmpty
          rw [hLk, hF]
          rfl
      · rw [Bool.eq_false_iff.mpr hW]
        rfl⟩

/-! ### 3. Partial-Burn Branch (`burn < r0.shares`) -/

private theorem op9_partial_burn
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hSz1856 : ∀ a ∈ withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail, (c.acctOrEmpty a.key).data.size ≤ 1856)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (hDstSz : 165 ≤ (c.acctOrEmpty destTok).data.size)
    (hDexSz : (c.acctOrEmpty dex).data.size = DexOff.size.toNat)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) vault pfl corePid m hLenM)
    (hCoreSpl : 0 < auditSettleMaturedPayout c vault receipt pfl →
      AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault
        (auditSettleMaturedPayout c vault receipt pfl))
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (wClk w0 sTot : SvmState)
    (hP : Op9PreApply (pid := pid) (corePid := corePid) (vault := vault) (receipt := receipt)
      (owner := owner) (destTok := destTok) (dex := dex) (pfl := pfl) (auth := auth) (mint := mint)
      (dexVault := dexVault) (trail := trail)
      (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
        splTokenProgId corePid trail) hLenM S wClk w0 sTot)
    (hFull : (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares ≠
      (readReceipt (c.acctOrEmpty receipt).data).shares) :
    let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let pay := auditSettleMaturedPayout c vault receipt pfl
    let c' := runVaultCoreSpl c pid corePid wm [] settleMaturedIx
    vaultCoreSplOk c pid corePid wm [] settleMaturedIx = true ∧
    (if 0 < pay then
      WithdrawPayEffects c c' vault receipt owner destTok dex pfl dexVault burn pay (burn == r0.shares)
    else
      WithdrawZeroEffects c c' vault receipt owner burn (burn == r0.shares)) := by
  intro wm r0 burn pay c'
  let v0 := readVault (c.acctOrEmpty vault).data
  let ix := settleMaturedIx
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hWr (j : Nat) (hj : j < wm.length) (hw : (wm[j]'hj).isWritable = true) :
      metaIsWritable wm (wm[j]'hj).key = true :=
    List.any_eq_true.mpr ⟨wm[j]'hj, List.getElem_mem hj, by simp [hw]⟩
  have hWrV : metaIsWritable wm vault = true := hWr 0 (by omega) rfl
  have hWrR : metaIsWritable wm receipt = true := hWr 1 (by omega) rfl
  have hWrDt : metaIsWritable wm destTok = true := hWr 3 (by omega) rfl
  have hWrD : metaIsWritable wm dex = true := hWr 4 (by omega) rfl
  have hWrP : metaIsWritable wm pfl = true := hWr 5 (by omega) rfl
  have hWrDV : metaIsWritable wm dexVault = true := hWr 8 (by omega) rfl
  have hNe (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :=
    prefix_key_ne S hLenM hi hj hne
  have hNeVR : vault ≠ receipt := hNe 0 1 (by omega) (by omega) (by decide)
  have hNeVO : vault ≠ owner := hNe 0 2 (by omega) (by omega) (by decide)
  have hNeRO : receipt ≠ owner := hNe 1 2 (by omega) (by omega) (by decide)
  have hVLive : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_size_pos hPre.ledgerFunds (by
    rw [hPre.vaultSize]
    decide)
  have hRLive : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_size_pos hPre.ledgerFunds (by
    rw [hPre.recSize]
    decide)
  let runtime := coreSplCpiHandler corePid pid
  let linked := [pubkeyToBytes corePid]
  let st := swapCpi runtime linked S.slots.sPre
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hSpLen : S.slots.specs.length = wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hWmLt64 : wm.length < 2 ^ 64 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using S.slots.validInput.lenLt64
  have hImg (j : Nat) (hj : j < 11 + m) := AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨j, hj⟩ rfl
  have hBnd (j : Nat) (hj : j < 11 + m) := slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdSpec j hj)
  have hEnd (j : Nat) (hj : j < 11 + m) :
      (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by
    have h0 := (hBnd j hj).1.2
    have hL : (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[j]'(by omega)).key).data.size := (hImg j hj).2.size
    change (S.slots.slotPtr j).toNat +
      (88 + (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hDPtr (j : Nat) (hj : j < 11 + m) : (S.slots.dataPtr j).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hEnd j hj
      omega)
  have hE0V : (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 0 (by omega)
    change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size < 2 ^ 64 at h
    rw [hPre.vaultSize] at h
    exact h
  have hE1R : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 1 (by omega)
    change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size < 2 ^ 64 at h
    rw [hPre.recSize] at h
    exact h
  have hD0 := hDPtr 0 (by omega)
  have hD1 := hDPtr 1 (by omega)
  have hDisj01 := slot_disj_of_nonDup S (a := 0) (b := 1) (by omega) (by omega) (by decide)
    (hNdSpec 0 (by omega)) (hNdSpec 1 (by omega))
  have hReg : Registered (wm[10]'(by omega)).key
      (fun k => if k == corePid then some Core.dispatch else none)
      (fun mem inv => (defaultCpiHandler mem inv, none)) pid [] :=
    coreSplRegistered hPre.pidNotTok hPre.pidNotSys hPre.coreNotTok hPre.coreNot22 hPre.coreNotSys
  have hMemLinked : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked := List.mem_singleton.mpr rfl
  have hFull' : burn ≠ r0.shares := hFull
  have hBeqF : (burn == r0.shares) = false := beq_false_of_ne hFull'
  rw [hBeqF]
  let remSh := r0.shares - burn
  let aPart := settlePartialLocal vault receipt v0 r0 c.slot burn
  obtain ⟨tMid, hApplyPart, hMidEnc, hRoomMid, hAllocMid, hSlotMid, hCfgMid, hMidFrame⟩ :=
    op9_partial_mid hLenM hPre S wClk w0 sTot hP hFull
  obtain ⟨hAppPartOther, hPartLam, hAppPartV, hTotVPart, hPendVPart, hRecShPart,
    hRecPendPart, hRecReqPart, hRecUnlPart, hRecCapPart⟩ :=
    settlePartialLocal_effects c vault receipt v0 r0 c.slot burn hNeVR hPre.vaultSize hPre.recSize
  have hPendDecP : withdrawPendDec burn burn = burn := by
    unfold withdrawPendDec
    exact ite_eq_left (UInt64.le_refl burn)
  have hRecPendZero : (if burn ≥ burn then (0 : UInt64) else burn - burn) = 0 :=
    ite_eq_left (UInt64.le_refl burn)
  have hSlotZero (val : UInt64) : pvQueueSlotAfter burn burn val = 0 := by
    unfold pvQueueSlotAfter
    have hPosB : decide (burn > 0) = true := decide_eq_true hPre.burnPos
    have hGeB : decide (burn ≥ burn) = true := decide_eq_true (UInt64.le_refl burn)
    simp only [hPosB, hGeB, Bool.and_self, ↓reduceIte]
  have hCapZero (cap u : UInt64) : pvQueueCapAfter burn burn cap u = 0 := by
    unfold pvQueueCapAfter
    have hNe0 : (burn == 0) = false := beq_false_of_ne fun h =>
      absurd (show (0 : UInt64) < 0 from h ▸ hPre.burnPos) (by decide)
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    exact ite_eq_left (UInt64.le_refl burn)
  let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
  by_cases hPos : 0 < pay
  · simp only [hPos, ↓reduceIte]
    have hCS := hCoreSpl hPos
    obtain ⟨hFacts, hLedger⟩ := mk_cpi_setup hLenM hSz1856 hPre hFresh S hCS
    have hPartCore :
        aPart.apply c.acctOrEmpty dex = c.acctOrEmpty dex ∧
        aPart.apply c.acctOrEmpty pfl = c.acctOrEmpty pfl ∧
        aPart.apply c.acctOrEmpty dexVault = c.acctOrEmpty dexVault ∧
        aPart.apply c.acctOrEmpty destTok = c.acctOrEmpty destTok :=
      ⟨hAppPartOther dex (hNe 4 0 (by omega) (by omega) (by decide)) (hNe 4 1 (by omega) (by omega) (by decide)),
       hAppPartOther pfl (hNe 5 0 (by omega) (by omega) (by decide)) (hNe 5 1 (by omega) (by omega) (by decide)),
       hAppPartOther dexVault (hNe 8 0 (by omega) (by omega) (by decide)) (hNe 8 1 (by omega) (by omega) (by decide)),
       hAppPartOther destTok (hNe 3 0 (by omega) (by omega) (by decide)) (hNe 3 1 (by omega) (by omega) (by decide))⟩
    obtain ⟨post, hCpiRun, hWb⟩ := vault_cpi_transfer7_exec (d := 0) (caller := pid) (stack := [])
      S hLenM hFacts hPos hLedger hReg hMemLinked
      (sp := STACK_MEM_HI) (a := aPart) (mid := tMid) (mktStart := mktStart)
      hRoomMid hAllocMid hSlotMid hCfgMid (memStackOr_vEntry_sPre S runtime linked hMidFrame)
      (fun hm => ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
        change 11 < wm.length
        omega))) hPartCore hMidEnc
    have hBumpMid : tMid.readU8 (S.slots.dataPtr 0 + PvOff.pdaBump) =
        byteArrayRead (c.acctOrEmpty vault).data PvOff.pdaBump.toNat := by
      have hVB := settleVaultWords_bump c.acctOrEmpty vault v0 burn hPre.vaultSize
      have hPartSz : (aPart.apply c.acctOrEmpty vault).data.size = PvOff.size.toNat := by
        rw [hAppPartV]
        exact hVB.1
      have hPartBump : byteArrayRead (aPart.apply c.acctOrEmpty vault).data PvOff.pdaBump.toNat =
          byteArrayRead (c.acctOrEmpty vault).data PvOff.pdaBump.toNat := by
        rw [hAppPartV]
        exact hVB.2
      exact read_bump_of_encodes (db := aPart.apply c.acctOrEmpty) S (by omega) rfl hWrV
        (hNdSpec 0 (by omega)) hMidEnc hPartSz hPartBump
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () post := by
      rw [hP.dispatchToApply, bind_ok hApplyPart, ite_eq_left hPos]
      have hB0 := hBnd 0 (by omega)
      have hB01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
      have hRoom56 : StackRoom tMid 56 := ⟨by
        have := hRoomMid.1
        omega, hRoomMid.2⟩
      exact loadBump_after_accs7 hRoom56 hB01 hE0V hBumpMid hCpiRun
    let fullBody := coreCollatContract dex pfl mint dexVault destTok (aPart.apply c.acctOrEmpty) pay
    let fullScope := coreCollatScope corePid dex pfl auth destTok mint dexVault splTokenProgId (vaultTrailKeys hLenM)
    let postDb := (Contract.seq aPart (.invoke fullScope fullBody)).apply c.acctOrEmpty
    have hPostEnc : Contract.Encodes c ⟨pid, wm, []⟩ postDb post :=
      encodes_of_cpi_writeback_core hMidEnc hWb
    have hAccts := accts_of_disp hDisp hPostEnc
    have hOk := ok_of_disp hDisp
    have hPostLive (k : Pubkey) (hW : metaIsWritable wm k = true) (hL : (postDb k).lamports ≠ 0) :
        c'.acctOrEmpty k = postDb k :=
      commit_live hAccts k hW hL
    have hPostSame (k : Pubkey) (hEq : postDb k = c.acctOrEmpty k) : c'.accts k = c.accts k :=
      commit_same hPre.ledgerFunds hAccts k hEq
    have hBodySkip (k : Pubkey) (hD : k ≠ dex) (hP' : k ≠ pfl) (hDV : k ≠ dexVault) (hDT : k ≠ destTok) :
        postDb k = aPart.apply c.acctOrEmpty k :=
      coreCollatContract_apply_other (mint := mint) k hD hP' hDV hDT
    have hLamBody (k : Pubkey) : (postDb k).lamports = (c.acctOrEmpty k).lamports :=
      (coreCollatContract_lamports (mint := mint) k).trans (hPartLam k)
    have hLiveBody (k : Pubkey) (hL : (c.acctOrEmpty k).lamports ≠ 0) :
        (postDb k).lamports ≠ 0 := by
      rw [hLamBody k]
      exact hL
    have hDexLive : (postDb dex).lamports ≠ 0 := hLiveBody dex (live_of_size_pos hPre.ledgerFunds (by
      rw [hDexSz]
      decide))
    have hPflLive : (postDb pfl).lamports ≠ 0 := hLiveBody pfl (live_of_size_pos hPre.ledgerFunds (by
      rw [hPre.pflSize]
      decide))
    have hDVLive : (postDb dexVault).lamports ≠ 0 := hLiveBody dexVault (live_of_size_pos hPre.ledgerFunds (by
      rw [hCS.transfer.srcSize]
      decide))
    have hDtLive : (postDb destTok).lamports ≠ 0 := hLiveBody destTok (live_of_size_pos hPre.ledgerFunds (by omega))
    have hCoreEff := withdrawVault_core_effects (c' := c') S hLenM hLedger hPre.pflSize hPre.coreNotTok
      hPartCore.1 hPartCore.2.1 hPartCore.2.2.1 hPartCore.2.2.2
      (hPostLive dex hWrD hDexLive) (hPostLive pfl hWrP hPflLive)
      (hPostLive dexVault hWrDV hDVLive) (hPostLive destTok hWrDt hDtLive)
    have hPostV : c'.acctOrEmpty vault = aPart.apply c.acctOrEmpty vault :=
      (hPostLive vault hWrV (hLiveBody vault hVLive)).trans
        (hBodySkip vault (hNe 0 4 (by omega) (by omega) (by decide))
          (hNe 0 5 (by omega) (by omega) (by decide))
          (hNe 0 8 (by omega) (by omega) (by decide))
          (hNe 0 3 (by omega) (by omega) (by decide)))
    have hPostR : c'.acctOrEmpty receipt = aPart.apply c.acctOrEmpty receipt :=
      (hPostLive receipt hWrR (hLiveBody receipt hRLive)).trans
        (hBodySkip receipt (hNe 1 4 (by omega) (by omega) (by decide))
          (hNe 1 5 (by omega) (by omega) (by decide))
          (hNe 1 8 (by omega) (by omega) (by decide))
          (hNe 1 3 (by omega) (by omega) (by decide)))
    refine ⟨hOk, ?_⟩
    unfold WithdrawPayEffects
    dsimp only
    refine ⟨by
      change byteArrayReadU64 _ PvOff.totalShares.toNat = _
      rw [hPostV]
      exact hTotVPart,
      by
      change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
      rw [hPostV, hPendDecP]
      exact hPendVPart,
      ⟨by
        change byteArrayReadU64 _ PvRecOff.shares.toNat = _
        rw [hPostR]
        exact hRecShPart,
       by
        change byteArrayReadU64 _ PvRecOff.pendingWithdrawShares.toNat = _
        rw [hPostR, hRecPendZero]
        exact hRecPendPart,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
        rw [hPostR, hSlotZero]
        exact hRecReqPart,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
        rw [hPostR, hSlotZero]
        exact hRecUnlPart,
       by
        change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
        rw [hPostR, hCapZero]
        exact hRecCapPart,
       by
        rw [hPostR, hPartLam receipt],
       hPostSame owner ((hBodySkip owner
         (hNe 2 4 (by omega) (by omega) (by decide))
         (hNe 2 5 (by omega) (by omega) (by decide))
         (hNe 2 8 (by omega) (by omega) (by decide))
         (hNe 2 3 (by omega) (by omega) (by decide))).trans
         (hAppPartOther owner hNeVO.symm hNeRO.symm))⟩,
      hCoreEff.1, hCoreEff.2.2.1, hCoreEff.2.2.2.2.1,
      hCoreEff.2.2.2.2.2.2.1, hCoreEff.2.2.2.2.2.2.2.2.1,
      fun k hV hR _ hDT hD hP' hDV => hPostSame k
        ((hBodySkip k hD hP' hDV hDT).trans (hAppPartOther k hV hR))⟩
  · simp only [hPos, ↓reduceIte]
    have hPay0 : pay = 0 := UInt64.toNat_inj.mp (by
      have hZ : (0 : UInt64).toNat = 0 := rfl
      have : ¬ (0 < pay.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega)
    have hGate : pvRequireExitGate (S.slots.dataPtr 5) pay tMid = .ok () tMid := by
      rw [hPay0]
      exact op9_pay_zero_gate S (by omega) rfl hWrP (hNdSpec 5 (by omega))
        (hBnd 5 (by omega)).1.1 (hEnd 5 (by omega)) (hDPtr 5 (by omega))
        hPre.pflSize hPre.capFit hMidEnc
        (hAppPartOther pfl (hNe 5 0 (by omega) (by omega) (by decide))
          (hNe 5 1 (by omega) (by omega) (by decide)))
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () tMid := by
      rw [hP.dispatchToApply, bind_ok hApplyPart, ite_eq_right hPos]
      exact hGate
    have hAccts := accts_of_disp hDisp hMidEnc
    have hOk := ok_of_disp hDisp
    have hPostV := commit_live hAccts vault hWrV (by
      rw [hPartLam vault]
      exact hVLive)
    have hPostR := commit_live hAccts receipt hWrR (by
      rw [hPartLam receipt]
      exact hRLive)
    refine ⟨hOk, ?_⟩
    unfold WithdrawZeroEffects
    dsimp only
    refine ⟨by
      change byteArrayReadU64 _ PvOff.totalShares.toNat = _
      rw [hPostV]
      exact hTotVPart,
      by
      change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
      rw [hPostV, hPendDecP]
      exact hPendVPart,
      ⟨by
        change byteArrayReadU64 _ PvRecOff.shares.toNat = _
        rw [hPostR]
        exact hRecShPart,
       by
        change byteArrayReadU64 _ PvRecOff.pendingWithdrawShares.toNat = _
        rw [hPostR, hRecPendZero]
        exact hRecPendPart,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
        rw [hPostR, hSlotZero]
        exact hRecReqPart,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
        rw [hPostR, hSlotZero]
        exact hRecUnlPart,
       by
        change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
        rw [hPostR, hCapZero]
        exact hRecCapPart,
       commit_same hPre.ledgerFunds hAccts owner (hAppPartOther owner hNeVO.symm hNeRO.symm)⟩,
      fun k hV hR _ => commit_same hPre.ledgerFunds hAccts k (hAppPartOther k hV hR)⟩

/-! ### 4. Proof of `SettleMaturedWithdrawSettles` (Op 9 Universal Permissionless Liveness) -/

theorem settleMaturedWithdrawSettles_proved : SettleMaturedWithdrawSettles := by
  intro c pid corePid vault receipt owner destTok dex pfl auth mint dexVault trail m
    ms ix r0 burn pay hLenM hSetup hSz1856 hPre hUnlock hDstOwn hDstSz hDstState hDstHolder
    hDexSz hDstMint hFresh hCoreSpl
  obtain ⟨wClk, w0, sTot, hP⟩ := op9_to_apply hLenM hSetup hSz1856 hPre hUnlock hDstOwn hDstSz
    hDstState hDstHolder hDexSz hDstMint hFresh
  by_cases hFull : (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares =
      (readReceipt (c.acctOrEmpty receipt).data).shares
  · exact op9_full_burn hLenM hSz1856 hPre hDstSz hDexSz hFresh hCoreSpl _ wClk w0 sTot hP hFull
  · exact op9_partial_burn hLenM hSz1856 hPre hDstSz hDexSz hFresh hCoreSpl _ wClk w0 sTot hP hFull

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SettleFwd."

end Percolator.Vault.Proofs.SettleFwd
