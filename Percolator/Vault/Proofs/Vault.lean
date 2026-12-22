import Percolator.Vault.Audit.Vault
import Percolator.Vault.Abi.Vault
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseVaultWithdrawStack
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Vault.Proofs.Vault

Kernel-pure proofs of all Half 1 user-facing promises and concrete existential (`∃`)
non-vacuity witnesses in `Percolator.Vault.Audit` directly over REAL compiled
`Percolator.PercolatorVault.dispatch`, reusing:
- `Percolator.Verify.PromiseVaultDelayedExitFwd` (`requestWithdrawVault_safe`/`bounded`,
  `cancelWithdrawVault_safe`/`bounded`, `vault_request_amm_exit_*`, `vault_cancel_amm_exit_*`)
- `Percolator.Verify.PromiseVaultWithdrawStack` (`navUses`)
- `Percolator.Verify.TypedCertifiedPercolatorVault` (`dispatch_eq_of_opcode`)
-/
namespace Percolator.Vault.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.SvmPeel
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit Percolator.Vault.Abi
open Percolator.Verify Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseVaultWithdrawStack
open scoped LeanSVM.Verify.Query

/-! ### 1. Full 8-Field Vault Typed View & View Bridges -/

svm_struct FullPvVault where
  | magic : u32 @ 0
  | pdaBump : u8 @ 4
  | percProg : pubkey @ 8
  | vaultPortfolio : pubkey @ 72
  | totalShares : u64 @ 152
  | allowedMatcherProg : pubkey @ 168
  | withdrawDelaySlots : u64 @ 264
  | totalPendingShares : u64 @ 296

view_write wr_full_total FullPvVault.read FullPvVault.size PvOff.totalPendingShares
  totalPendingShares FullPvVault.set_totalPendingShares_succeeds

private def toVaultView (v : FullPvVault) : VaultView :=
  ⟨v.magic, v.pdaBump, v.percProg, v.vaultPortfolio, v.totalShares,
   v.allowedMatcherProg, v.withdrawDelaySlots, v.totalPendingShares⟩

private def toReceiptView (r : PvRec) : ReceiptView :=
  ⟨r.magic, r.vault, r.owner, r.shares, r.lastDeposit, r.pending, r.unlock,
   r.startSlot, r.requestSlot, r.exitCap, r.minShares, r.cum, r.lastAccrual⟩

private theorem toVaultView_readBytes (b : ByteArray) :
    toVaultView (FullPvVault.readBytes b) = readVault b := rfl

private theorem toReceiptView_readBytes (b : ByteArray) :
    toReceiptView (PvRec.readBytes b) = readReceipt b := rfl

private def trivPolicy : AgavePolicy :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

private theorem exec_err_accts {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts := by
  simp [vaultOk, runVault, Contract.succeeded, executeChainTxn, hErr]

private theorem dispatch_op_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (op : UInt8) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = op) :
    CheckedDispatch.OpcodeInput op ACC_MEM_LO S.slots.sPre :=
  ⟨_, _, _, _, TxBuilderAuto.parseIxOnly_ok S.slots, S.ixLen ▸ hIx,
    (u64_add_0 _ ▸ S.ixByte 0 hIx).trans hTag⟩

private theorem sPre_sp_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    S.slots.sPre.stackSp = STACK_MEM_HI := rfl

private theorem sPre_with_sp {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl

private theorem stack_aligned_sPre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    S.slots.sPre.stackSp.toNat % 8 = 0 := by
  rw [sPre_sp_eq S]
  decide

private theorem some_of_data_size_pos {c : Chain} {k : Pubkey} {n : Nat}
    (hPos : 0 < n) (hSz : (c.acctOrEmpty k).data.size = n) :
    ∃ a, c.accts k = some a := by
  cases h : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, h] at hSz
    omega
  | some a => exact ⟨a, rfl⟩

private theorem isWritable_of_metaIsWritable {ms : List TxAccMeta}
    (hNodup : (ms.map TxAccMeta.key).Nodup) {i : Fin ms.length}
    (hWr : metaIsWritable ms (ms[i.val]).key = true) :
    (ms[i.val]).isWritable = true := by
  induction ms with
  | nil => exact Fin.elim0 i
  | cons m rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    cases i with
    | mk idx hlt =>
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, metaIsWritable, List.any_cons, Bool.or_eq_true,
          Bool.and_eq_true, beq_self_eq_true, true_and] at hWr
        rcases hWr with hM | hRest
        · exact hM
        · obtain ⟨m', hm', hEq⟩ := List.any_eq_true.mp hRest
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          exact False.elim (hNodup.1 (List.mem_map.mpr ⟨m', hm', hEq.1⟩))
      | succ j =>
        simp only [List.getElem_cons_succ, metaIsWritable, List.any_cons, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hWr
        rcases hWr with ⟨hEq, _⟩ | hRest
        · exact False.elim (hNodup.1 (List.mem_map.mpr ⟨rest[j]'(Nat.lt_of_succ_lt_succ hlt),
            List.getElem_mem _, hEq.symm⟩))
        · exact ih hNodup.2 (i := ⟨j, Nat.lt_of_succ_lt_succ hlt⟩) hRest

private theorem ixLen_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    (UInt64.ofNat ix.size).toNat = ix.size := by
  have hP := S.packet
  have hMod : ix.size < 2 ^ 64 := Nat.lt_of_le_of_lt hP (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

private theorem msLen_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) :
    (UInt64.ofNat ms.length).toNat = ms.length := by
  have hC := S.count
  have hMod : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hC (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

private theorem acctSize_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {m : TxAccMeta} (hm : m ∈ ms) :
    (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
  have hSz := S.sizes m hm
  have hMod : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt hSz (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod]

private theorem byteArrayReadU64_requestWithdrawIx (v : UInt64) :
    byteArrayReadU64 (requestWithdrawIx v) 1 = v := by
  let st : SvmState := SvmState.empty.writeU64 1 v
  have hRead : st.readU64 1 = v := readU64_writeU64_same' SvmState.empty 1 v
  have hBytes : ∀ j : Nat, j < 8 →
      byteArrayRead (requestWithdrawIx v) (1 + j) = byteArrayRead (readByteArray st 0 9) (1 + j) := by
    intro j hj
    have hRd : byteArrayRead (readByteArray st 0 9) (1 + j) = st.mem (0 + UInt64.ofNat (1 + j)) :=
      byteArrayRead_readByteArray st 0 9 (1 + j) (by omega)
    rw [hRd, UInt64.zero_add]
    have hG := HandlerCpiWriteback.u64ToLeBytes_readU64_get st 1 j hj
    rw [hRead] at hG
    have hAdd : (1 : UInt64) + UInt64.ofNat j = UInt64.ofNat (1 + j) := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1]
      simp only [UInt64.toNat_ofNat', Nat.reducePow]
      omega
    have hLen : (u64ToLeBytes v).length = 8 := rfl
    have hG' : (u64ToLeBytes v)[j]'(by omega) = st.mem (1 + UInt64.ofNat j) := by
      have hOpt : (u64ToLeBytes v)[j]? = some ((u64ToLeBytes v)[j]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      exact Option.some.inj (hOpt.symm.trans hG)
    rw [← hAdd, ← hG']
    unfold byteArrayRead requestWithdrawIx
    have hSz : ({ data := #[5] ++ (u64ToLeBytes v).toArray } : ByteArray).size = 9 := by
      simp [ByteArray.size, hLen]
    have hLt : 1 + j < ({ data := #[5] ++ (u64ToLeBytes v).toArray } : ByteArray).size := by omega
    simp only [hLt, ↓reduceDIte]
    change (#[5] ++ (u64ToLeBytes v).toArray)[1 + j]'(by simpa [ByteArray.size] using hLt) =
      (u64ToLeBytes v)[j]'(by omega)
    rw [Array.getElem_append_right (by simp)]
    simp [Nat.add_sub_cancel_left]
  have hEq := byteArrayReadU64_eq_of_bytes hBytes
  have hRb := byteArrayReadU64_readByteArray st 0 9 1 (by decide) (by decide)
  rw [hEq, hRb, show (0 : UInt64) + UInt64.ofNat 1 = 1 from rfl]
  exact hRead

/-! ### 2. Op 5 (`RequestWithdrawVault`) & Op 6 (`CancelWithdrawVault`) Indexing and Routing -/

private def reqIdx {ms : List TxAccMeta} (h5 : 5 ≤ ms.length) : RequestPos → Fin ms.length
  | .vault    => ⟨0, by omega⟩
  | .receipt  => ⟨1, by omega⟩
  | .owner    => ⟨2, by omega⟩
  | .vaultPfl => ⟨3, by omega⟩
  | .percProg => ⟨4, by omega⟩

private def canIdx {ms : List TxAccMeta} (h3 : 3 ≤ ms.length) : CancelPos → Fin ms.length
  | .vault   => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner   => ⟨2, by omega⟩

private theorem parseVault5_route {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 5) :
    PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      PercolatorVault.requestAction.run
        (requestClock (UInt64.ofNat ms.length)
          (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        (Query.cursor S (reqIdx h5)) S.slots.sPre := by
  refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (dispatch_op_eq S 5 hIx hTag)).trans ?_
  change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = _
  unfold handleRequestWithdrawVault
  rw [CheckedDispatch.bind_ok (TxBuilderAuto.parseIxOnly_ok S.slots)]
  dsimp only
  have hGe : decide (UInt64.ofNat ms.length ≥ 5) = true := by
    refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
    rw [msLen_toNat_eq S]
    exact h5
  have hReqOk : (SolanaM.require (decide (UInt64.ofNat ms.length ≥ 5)) Err.invalidInstructionData) S.slots.sPre =
      .ok () S.slots.sPre := by
    simp only [SolanaM.require, hGe, ↓reduceIte]
    rfl
  rw [CheckedDispatch.bind_ok hReqOk]
  rw [CheckedDispatch.bind_ok (S.slots.nextCursor_at (by omega))]
  rw [CheckedDispatch.bind_ok (S.slots.nextCursor_at (by omega))]
  rw [CheckedDispatch.bind_ok (S.slots.nextCursor_at (by omega))]
  rw [CheckedDispatch.bind_ok (S.slots.nextCursor_at (by omega))]
  have hNd : ∀ k (hk : k < ms.length),
      PercolatorVault.requireNonDup (S.slots.slotPtr k) S.slots.sPre = .ok () S.slots.sPre := by
    intro k hk
    unfold PercolatorVault.requireNonDup
    change (rawLoadU8 (S.slots.slotPtr k) >>= fun b =>
      SolanaM.require (b == ABI.nonDupMarker) PErr.aliasedAccounts) S.slots.sPre = .ok () S.slots.sPre
    have hLd : rawLoadU8 (S.slots.slotPtr k) S.slots.sPre = .ok ABI.nonDupMarker S.slots.sPre := by
      simp only [rawLoadU8, SvmState.readU8]
      rw [(S.facts k hk).marker]
    rw [CheckedDispatch.bind_ok hLd]
    simp only [BEq.rfl, SolanaM.require, ↓reduceIte]
    rfl
  rw [CheckedDispatch.bind_ok (hNd 0 (by omega))]
  rw [CheckedDispatch.bind_ok (hNd 1 (by omega))]
  rw [CheckedDispatch.bind_ok (hNd 2 (by omega))]
  rw [CheckedDispatch.bind_ok (hNd 3 (by omega))]
  rw [CheckedDispatch.bind_ok (hNd 4 (by omega))]
  exact congrArg (fun cur => PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length)
        (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4)) cur S.slots.sPre) (by
    congr 1
    funext i
    cases i
    all_goals rfl)

private theorem parseCancel3_route {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h3 : 3 ≤ ms.length)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 6) :
    PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      PercolatorVault.cancelAction.run PercolatorVault.getClockSlot
        (Query.cursor S (canIdx h3)) S.slots.sPre := by
  refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (dispatch_op_eq S 6 hIx hTag)).trans ?_
  change handleCancelWithdrawVault ACC_MEM_LO S.slots.sPre = _
  unfold handleCancelWithdrawVault
  rw [CheckedDispatch.bind_ok
    (TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts h3 (fun j _ => S.nonDup j)).run]
  dsimp only
  exact congrArg (fun cur => PercolatorVault.cancelAction.run PercolatorVault.getClockSlot cur S.slots.sPre) (by
    congr 1
    funext i
    cases i
    all_goals rfl)

/-! ### 3. `requestClock` Read-Only / Stack-Only Soundness -/

local macro "meta_step" : tactic => `(tactic| with_reducible first
  | exact SvmMetaPres.of_pureM PureOp.pureM
  | exact SvmMetaPres.md _ _ _
  | exact SvmMetaPres.mdc _ _ _
  | apply SvmMetaPres.bind
  | apply SvmMetaPres.ite
  | apply SvmMetaPres.dite
  | intro _ | dsimp only | split)

private theorem leg_metaPres (lp key cur : UInt64) (mode : UInt8) (m rem : UInt64) :
    SvmMetaPres (verifyLegMarketEntryKLoop m lp key cur rem mode) := by
  induction m, rem using verifyLegMarketEntryKLoop.induct with
  | case1 m rem _ ih =>
    rw [verifyLegMarketEntryKLoop]
    unfold pvComputeMarginWithAdlFloor
    repeat' with_reducible first | exact ih _ | meta_step
  | case2 m rem h =>
    rw [verifyLegMarketEntryKLoop, dite_eq_right h]
    exact SvmMetaPres.of_pureM PureOp.pureM

private theorem scan_metaPres (f mCtx cur : UInt64) (mode : UInt8) (idx acc : UInt64) :
    SvmMetaPres (scanPvPflPosPnlLoop f mCtx cur idx acc mode) := by
  induction idx, acc using scanPvPflPosPnlLoop.induct f with
  | case1 idx acc _ ih ih' =>
    rw [scanPvPflPosPnlLoop]
    repeat' with_reducible first | exact ih _ | exact ih' _ | exact leg_metaPres _ _ _ _ _ _ | meta_step
  | case2 idx acc h =>
    rw [scanPvPflPosPnlLoop, dite_eq_right h]
    exact SvmMetaPres.of_pureM PureOp.pureM

private theorem nav_metaPres (v : Ptr) (pfl perc : AccountView) (mCtx : Ptr) (cur : UInt64) (mode : UInt8) :
    SvmMetaPres (loadFreshPvNav v pfl perc mCtx cur mode) := by
  unfold loadFreshPvNav
  repeat' with_reducible first | exact scan_metaPres _ _ _ _ _ _ | meta_step

theorem requestClock_step_ok {s₀ sClk wClk : SvmState} {n : UInt64}
    {v p q : AccountView} {mktStart slot : UInt64}
    (hSp0 : s₀.stackSp = STACK_MEM_HI) (hRoom : 320 ≤ STACK_MEM_HI.toNat)
    (hCk : TxExecState (fun _ => False) PercolatorVault.getClockSlot s₀ s₀.slot sClk)
    (hCkSp : sClk.stackSp = s₀.stackSp - 40)
    (hMkt : TxExecState (fun _ => False)
      (if n - 5 > 0 then AccountView.nextCursor q else pure 0) sClk mktStart sClk)
    (hClk : requestClock n v p q s₀ = .ok slot wClk) :
    slot = s₀.slot ∧ TxExecState (fun _ => False) (requestClock n v p q) s₀ s₀.slot wClk := by
  have hClkOrig := hClk
  unfold requestClock at hClk
  rw [CheckedDispatch.bind_ok hCk.run] at hClk
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana] at hClk
  rw [CheckedDispatch.bind_ok hMkt.run] at hClk
  obtain ⟨m, s1, hAlloc, hClk⟩ := (bind_ok_iff ..).mp hClk
  have hS1 : s1.stackSp = STACK_MEM_HI - 40 - 24 ∧ m = s1.stackSp ∧
      MemStackOr s₀ s1 (fun _ => False) ∧
      s1.slot = s₀.slot ∧ s1.unixTimestamp = s₀.unixTimestamp ∧ s1.epoch = s₀.epoch := by
    simp only [stackAlloc] at hAlloc
    obtain ⟨hM, hEq⟩ := SvmStep.ok.inj hAlloc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hEq]
      exact congrArg (· - 24) (hCkSp.trans (congrArg (· - 40) hSp0))
    · rw [← hM, ← hEq]
    · rw [← hEq]
      exact hCk.mem
    · rw [← hEq]
      exact hCk.slotEq
    · rw [← hEq]
      exact hCk.clockUnixTs
    · rw [← hEq]
      exact hCk.clockEpoch
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hSub40 : (STACK_MEM_HI - 40).toNat = STACK_MEM_HI.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
  have hSp1 : s1.stackSp.toNat = STACK_MEM_HI.toNat - 64 := by
    rw [hS1.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hSub40, h24]
    omega
  have hMNat : m.toNat = STACK_MEM_HI.toNat - 64 := hS1.2.1 ▸ hSp1
  have hNoWrap : ∀ off : UInt64, off.toNat + 8 ≤ 24 →
      (m + off).toNat + 8 ≤ 2 ^ 64 ∧ m.toNat + off.toNat < 2 ^ 64 := by
    intro off hoff
    have hLt := STACK_MEM_HI.toNat_lt
    have hSum : m.toNat + off.toNat < 2 ^ 64 := by omega
    refine ⟨?_, hSum⟩
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hSum]
    omega
  obtain ⟨⟨⟩, s2, hSt0, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨⟨⟩, s3, hSt1, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨⟨⟩, s4, hSt2, hClk⟩ := (bind_ok_iff ..).mp hClk
  have hStackWrite : ∀ {sa sb : SvmState} (off val : UInt64),
      off.toNat + 8 ≤ 24 → storeU64 m off val sa = .ok () sb →
      sb.stackSp = sa.stackSp ∧ MemStackOr sa sb (fun _ => False) ∧
      sb.slot = sa.slot ∧ sb.unixTimestamp = sa.unixTimestamp ∧ sb.epoch = sa.epoch := by
    intro sa sb off val hoff hSt
    have hNw := hNoWrap off hoff
    have hFwd := TxForward.fwd_storeU64 m off val sa hNw.1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj (hSt.symm.trans hFwd.run)
    refine ⟨rfl, fun x hx => ?_, rfl, rfl, rfl⟩
    have hNotIn : ¬inSpan (m + off) 8 x := by
      intro hin
      have hAdd : (m + off).toNat = m.toNat + off.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNw.2]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hHiX : x.toNat < STACK_MEM_HI.toNat := by
        have h2 := hin.2
        rw [hAdd, h8] at h2
        omega
      exact hx (Or.inl hHiX)
    exact hFwd.mem x (fun h => h.elim (fun hS => hx (Or.inl hS)) hNotIn)
  obtain ⟨hSp2, hM2, hSl2, hTs2, hEp2⟩ := hStackWrite 0 _ (by decide) hSt0
  obtain ⟨hSp3, hM3, hSl3, hTs3, hEp3⟩ := hStackWrite 8 _ (by decide) hSt1
  obtain ⟨hSp4, hM4, hSl4, hTs4, hEp4⟩ := hStackWrite 16 _ (by decide) hSt2
  have hMem4 : MemStackOr s₀ s4 (fun _ => False) :=
    fun x hx => (hM4 x hx).trans ((hM3 x hx).trans ((hM2 x hx).trans (hS1.2.2.1 x hx)))
  obtain ⟨resNav, sNav, hNav, hPure⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hPure
  have hS4Sp : s4.stackSp = s1.stackSp := hSp4.trans (hSp3.trans hSp2)
  have hS4Nat : s4.stackSp.toNat = STACK_MEM_HI.toNat - 64 := hS4Sp ▸ hSp1
  have hNavAct := navUses (AccountView.dataPtr v) p q m s₀.slot 2 s4 resNav sNav (by omega) hNav
  have hNavMeta := nav_metaPres (AccountView.dataPtr v) p q m s₀.slot 2 s4 resNav sNav hNav
  have hMemNav : MemStackOr s₀ sNav (fun _ => False) := by
    intro x hx
    have hNotLt : ¬(x.toNat < s4.stackSp.toNat ∨ False) := by
      intro h
      rcases h with hLt | hF
      · exact hx (Or.inl (by omega))
      · exact hF
    exact (hNavAct.toStepFrame.mem x hNotLt).trans (hMem4 x hx)
  refine ⟨rfl, ?_⟩
  exact
    { run := hClkOrig
      mem := hMemNav
      spGe := by
        have hLe := hNavAct.toStepFrame.spLe
        rw [hSp0]
        omega
      slotEq := hNavMeta.1.trans (hSl4.trans (hSl3.trans (hSl2.trans hS1.2.2.2.1)))
      clockUnixTs := hNavMeta.2.2.2.2.1.trans (hTs4.trans (hTs3.trans (hTs2.trans hS1.2.2.2.2.1)))
      clockEpoch := hNavMeta.2.2.1.trans (hEp4.trans (hEp3.trans (hEp2.trans hS1.2.2.2.2.2))) }

private theorem requestClock_ok_exec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    {slot : UInt64} {wClk : SvmState}
    (hClk : requestClock (UInt64.ofNat ms.length)
      (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4) S.slots.sPre = .ok slot wClk) :
    slot = c.slot ∧
    TxExecState (fun _ => False)
      (requestClock (UInt64.ofNat ms.length)
        (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre c.slot wClk := by
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (stack_aligned_sPre S)
  have hMkt := fwd_mktStart S (i := 4) (by omega) ck.1.mem (UInt64.ofNat ms.length - 5)
  have hRoom : 320 ≤ STACK_MEM_HI.toNat := (sPre_sp_eq S) ▸ (S.room (k := 320) (by decide)).1
  exact requestClock_step_ok (sPre_sp_eq S) hRoom ck.1 ck.2 hMkt hClk

/-! ### 4. Two-Account `Update2` Post-State Readback & Frame Helper -/

private theorem apply_words_ne (k : Pubkey) (fs : Contract.Words) (db : AccountDb) {x : Pubkey}
    (hNe : x ≠ k) : (Contract.words k fs).apply db x = db x := by
  induction fs generalizing db with
  | nil => rfl
  | cons f rest ih =>
    change (Contract.words k rest).apply ((Contract.store k f.1.toNat (u64ToLeBytes f.2)).apply db) x = db x
    rw [ih]
    simp [Contract.apply, hNe]

private theorem commit_twoWords_frame {k₁ k₂ : Pubkey} {fs₁ fs₂ : Contract.Words}
    {s : Scope} {c : Chain} (hLive : VaultLive c s.metas)
    {k : Pubkey} (hk1 : k ≠ k₁) (hk2 : k ≠ k₂) :
    ((Contract.words k₁ fs₁).seq (Contract.words k₂ fs₂)).commit s c k = c.accts k := by
  have hApp : ((Contract.words k₁ fs₁).seq (Contract.words k₂ fs₂)).apply c.acctOrEmpty k =
      c.acctOrEmpty k := by
    change (Contract.words k₂ fs₂).apply ((Contract.words k₁ fs₁).apply c.acctOrEmpty) k = c.acctOrEmpty k
    rw [apply_words_ne k₂ fs₂ _ hk2, apply_words_ne k₁ fs₁ _ hk1]
  simp only [Contract.commit, hApp]
  by_cases hWr : metaIsWritable s.metas k = true
  · simp only [hWr, ↓reduceIte]
    cases h : c.accts k with
    | none => simp [Chain.acctOrEmpty, h]
    | some a =>
      have hLam : a.lamports ≠ 0 := hLive k hWr a h
      simp [Chain.acctOrEmpty, h, hLam]
  · simp [hWr]

private theorem twoAcct_readback {ι α β : Type} {len : UInt64} {u : Query.Update2 ι len α β}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h2 : 2 ≤ ms.length)
    (index : ι → Fin ms.length) (hi : index u.first = ⟨0, by omega⟩) (hj : index u.second = ⟨1, by omega⟩)
    (safe : u.Safe) (hLive : VaultLive c ms) {newPend : UInt64} {fs₂ : Contract.Words}
    {resRec : PvRec} {t : SvmState}
    (hRun : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .ok () t)
    (ver : Verified (u.model (Query.inputs c ms sg ix pid index) c.slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c S.slots.sPre
      (PercolatorVault.dispatch ACC_MEM_LO)
      (dirtyData S.slots [index u.first, index u.second])
      (u.Written (Query.inputs c ms sg ix pid index) c.slot
        (S.slots.dataPtr (index u.first)) (S.slots.dataPtr (index u.second)) S.slots.sPre))
    (hEval : u.eval (Query.inputs c ms sg ix pid index) c.slot =
      .ok ([(PvOff.totalPendingShares, newPend)], fs₂))
    (hVSize : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hRSize : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = PvRecOff.size.toNat)
    (hRec : ∀ st : SvmState, SpanValid (AccountView.dataPtr (S.slots.slotPtr 1)) PvRec.size →
      PvRec.read st (AccountView.dataPtr (S.slots.slotPtr 1)) =
        PvRec.readBytes (c.acctOrEmpty (ms[1]'(by omega)).key).data →
      PvRec.read (Contract.writeWords (AccountView.dataPtr (S.slots.slotPtr 1)) st fs₂)
        (AccountView.dataPtr (S.slots.slotPtr 1)) = resRec) :
    ∃ v' r',
      (runVault c pid ms sg ix).accts (ms[0]'(by omega)).key = some v' ∧
      readVault v'.data =
        { readVault (c.acctOrEmpty (ms[0]'(by omega)).key).data with totalPendingShares := newPend } ∧
      (runVault c pid ms sg ix).accts (ms[1]'(by omega)).key = some r' ∧
      readReceipt r'.data = toReceiptView resRec ∧
      (∀ k, k ≠ (ms[0]'(by omega)).key → k ≠ (ms[1]'(by omega)).key →
        (runVault c pid ms sg ix).accts k = c.accts k) := by
  have hSafe := safe _ _ _ _ hEval
  have hWrMeta0 : metaIsWritable ms (ms[0]'(by omega)).key = true := by
    simpa [Query.inputs, hi] using hSafe.2.1
  have hWrMeta1 : metaIsWritable ms (ms[1]'(by omega)).key = true := by
    simpa [Query.inputs, hj] using hSafe.2.2.2.2.1
  have hFit₂ : ∀ f ∈ fs₂, f.1.toNat + 8 ≤ PvRec.size.toNat := by
    intro f hf
    have hf' := hSafe.2.2.2.2.2.2 f hf
    simpa [Query.inputs, hj, hRSize, PvRec.size, PvRecOff.size] using hf'
  have hOk := (u.enabled safe index c.slot).mpr ⟨_, hEval⟩
  obtain ⟨⟨⟩, t', hExecStep, wr⟩ := ver.forward hOk
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj (hRun.symm.trans hExecStep.run)
  obtain ⟨fs₁, fs₂', w, eqW, memW, postMem⟩ := wr
  rw [hEval, Except.ok.injEq, Prod.mk.injEq] at eqW
  obtain ⟨rfl, rfl⟩ := eqW
  rw [hi, hj] at postMem
  dsimp only [TxSlotBundle.dataPtr] at postMem
  let vd := AccountView.dataPtr (S.slots.slotPtr 0)
  let rd := AccountView.dataPtr (S.slots.slotPtr 1)
  have ⟨fv, fr⟩ : _ ∧ _ := ⟨S.facts 0 (by omega), S.facts 1 (by omega)⟩
  have vfit : FullPvVault.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    change 304 ≤ (c.acctOrEmpty (ms[0]'(by omega)).key).data.size
    exact Nat.le_of_eq hVSize.symm
  have rfit : PvRec.size.toNat ≤ (S.slots.acct ⟨1, by omega⟩).data.size := by
    change 152 ≤ (c.acctOrEmpty (ms[1]'(by omega)).key).data.size
    exact Nat.le_of_eq hRSize.symm
  have vSpan := fv.spanValid vfit
  have rSpan := fr.spanValid rfit
  have dDisj : spansDisjoint (rd + 0) PvRec.size (vd + 0) FullPvVault.size :=
    S.dataDisjoint (i := ⟨1, by omega⟩) (j := ⟨0, by omega⟩)
      (Fin.ne_of_val_ne Nat.one_ne_zero)
      (Nat.le_trans rfit (Nat.le_add_right _ _))
      (Nat.le_trans vfit (Nat.le_add_right _ _))
  rw [u64_add_0, u64_add_0] at dDisj
  have cross : ∀ x, inSpan rd PvRec.size x → ¬inSpan vd FullPvVault.size x :=
    fun _ => not_inSpan_of_spansDisjoint (spansDisjoint_symm dDisj)
  have eV : FullPvVault.read S.slots.sPre vd =
      FullPvVault.readBytes (c.acctOrEmpty (ms[0]'(by omega)).key).data :=
    pre_view S ⟨0, by omega⟩ (ms[0]'(by omega)).key (svm_codec FullPvVault) vfit
  have eR : PvRec.read S.slots.sPre rd =
      PvRec.readBytes (c.acctOrEmpty (ms[1]'(by omega)).key).data :=
    pre_view S ⟨1, by omega⟩ (ms[1]'(by omega)).key (svm_codec PvRec) rfit
  have keepV : ∀ (st : SvmState) (fs : Contract.Words), (∀ f ∈ fs, f.1.toNat + 8 ≤ PvRec.size.toNat) →
      FullPvVault.read (Contract.writeWords rd st fs) vd = FullPvVault.read st vd := by
    intro st fs hfs
    induction fs generalizing st with
    | nil => rfl
    | cons f rest ih =>
      refine (ih _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg))).trans ?_
      have fn := rSpan.field_noWrap (off := f.1) (w := 8) (hfs f List.mem_cons_self)
      exact FullPvVault.read_eq_of_memStackOr vSpan
        (TxForward.fwd_storeU64 rd f.1 f.2 st fn.2.1).mem
        fun x hv hr => cross x ⟨Nat.le_trans (fn.1 ▸ Nat.le_add_right _ _) hr.1,
          Nat.lt_of_lt_of_le hr.2 (fn.1 ▸ Nat.add_assoc rd.toNat f.1.toNat 8 ▸
            Nat.add_le_add_left (hfs f List.mem_cons_self) _)⟩ hv
  have rV : FullPvVault.read t vd =
      { FullPvVault.readBytes (c.acctOrEmpty (ms[0]'(by omega)).key).data with
        totalPendingShares := newPend } := by
    refine (FullPvVault.read_eq_of_memStackOr vSpan (fun x _ => congrFun postMem x)
      (fun _ _ h => h)).trans ?_
    rw [keepV _ fs₂ hFit₂]
    dsimp only [Contract.writeWords]
    rw [wr_full_total vSpan, FullPvVault.read_eq_of_memStackOr vSpan memW (fun _ _ h => h), eV]
  have rR : PvRec.read t rd = resRec := by
    refine (PvRec.read_eq_of_memStackOr rSpan (fun x _ => congrFun postMem x)
      (fun _ _ h => h)).trans ?_
    apply hRec _ rSpan
    dsimp only [Contract.writeWords]
    have fn := vSpan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)
    have hKeep : PvRec.read (w.writeU64 (vd + PvOff.totalPendingShares) newPend) rd = PvRec.read w rd :=
      PvRec.read_eq_of_memStackOr rSpan
        (TxForward.fwd_storeU64 vd PvOff.totalPendingShares newPend w fn.2.1).mem
        fun x hr hv => cross x hr ⟨Nat.le_trans (fn.1 ▸ Nat.le_add_right _ _) hv.1,
          Nat.lt_of_lt_of_le hv.2 (fn.1 ▸ Nat.add_assoc vd.toNat PvOff.totalPendingShares.toNat 8 ▸
            Nat.add_le_add_left (by decide) _)⟩
    exact hKeep.trans ((PvRec.read_eq_of_memStackOr rSpan memW (fun _ _ h => h)).trans eR)
  obtain ⟨va0, hva0⟩ := some_of_data_size_pos (by decide : 0 < PvOff.size.toNat) hVSize
  obtain ⟨ra0, hra0⟩ := some_of_data_size_pos (by decide : 0 < PvRecOff.size.toNat) hRSize
  have hLam0 : (S.slots.acct ⟨0, by omega⟩).lamports ≠ 0 := by
    change (c.acctOrEmpty (ms[0]'(by omega)).key).lamports ≠ 0
    simpa [Chain.acctOrEmpty, hva0] using hLive (ms[0]'(by omega)).key hWrMeta0 va0 hva0
  have hLam1 : (S.slots.acct ⟨1, by omega⟩).lamports ≠ 0 := by
    change (c.acctOrEmpty (ms[1]'(by omega)).key).lamports ≠ 0
    simpa [Chain.acctOrEmpty, hra0] using hLive (ms[1]'(by omega)).key hWrMeta1 ra0 hra0
  have hFrameMem : MemStackOr (serializeTx c ms sg ix pid) t
      (dirtyData S.slots [⟨0, by omega⟩, ⟨1, by omega⟩]) := by
    have hM := hExecStep.mem
    rw [hi, hj] at hM
    exact hM
  have hLifted := WireAuto.lift_data_open (b := S.slots) rfl hFrameMem
    (fun j hjMem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjMem
      rcases hjMem with rfl | rfl
      · exact S.writableSlot hWrMeta0
      · exact S.writableSlot hWrMeta1)
    (fun j hjMem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjMem
      rcases hjMem with rfl | rfl
      · exact hLam0
      · exact hLam1)
    hLive
  have hRb0 := hLifted.2 ⟨0, by omega⟩ (by simp)
  have hRb1 := hLifted.2 ⟨1, by omega⟩ (by simp)
  have hExec : runVault c pid ms sg ix = commitTx c ms sg t :=
    ChainLiveness.executeChainTxn_of_ok c pid PercolatorVault.dispatch ms sg ix hRun
  have hvFound : (runVault c pid ms sg ix).accts (ms[0]'(by omega)).key =
      some ((commitTx c ms sg t).acctOrEmpty (ms[0]'(by omega)).key) := by
    rw [hExec]
    exact hRb0.lookup
  have hrFound : (runVault c pid ms sg ix).accts (ms[1]'(by omega)).key =
      some ((commitTx c ms sg t).acctOrEmpty (ms[1]'(by omega)).key) := by
    rw [hExec]
    exact hRb1.lookup
  refine ⟨_, _, hvFound, ?_, hrFound, ?_, fun k hk0 hk1 => ?_⟩
  · have hVRead : FullPvVault.readBytes ((commitTx c ms sg t).acctOrEmpty (ms[0]'(by omega)).key).data =
        FullPvVault.read t vd := hRb0.readStruct (svm_codec FullPvVault) vfit
    rw [← toVaultView_readBytes, hVRead, rV]
    rfl
  · have hRRead : PvRec.readBytes ((commitTx c ms sg t).acctOrEmpty (ms[1]'(by omega)).key).data =
        PvRec.read t rd := hRb1.readStruct (svm_codec PvRec) rfit
    rw [← toReceiptView_readBytes, hRRead, rR]
  · have hRef := Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid
    have hOkBool : Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true := by
      change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
      rw [hRun]
      rfl
    have hAccts := hRef.2
    rw [hOkBool] at hAccts
    simp only [↓reduceIte] at hAccts
    have hMod : u.model (Query.inputs c ms sg ix pid index) c.slot =
        (Contract.words (ms[0]'(by omega)).key [(PvOff.totalPendingShares, newPend)]).seq
          (Contract.words (ms[1]'(by omega)).key fs₂) := by
      unfold Query.Update2.model Query.Update2.contract
      rw [hEval]
      simp only [Query.inputs, hi, hj]
    rw [hMod] at hAccts
    change (executeChainTxn c pid PercolatorVault.dispatch ms sg ix).accts k = c.accts k
    rw [hAccts]
    exact commit_twoWords_frame (s := ⟨pid, ms, sg⟩) hLive hk0 hk1

/-! ### 5. Promise 1 & Promise 2: Op 5 (`RequestWithdrawVault`) -/

private theorem request_eval_eq_res {v : VaultView} {p : PortfolioHeader} {r : ReceiptView}
    {req : UInt64} (hPos : 0 < req) (hLe : req ≤ r.shares) (hTot : r.shares ≤ v.totalShares) :
    let cap := if realizedEquity p = 0 then 0 else floorMulDivU64 req (realizedEquity p) v.totalShares
    (if realizedEquity p == 0 then Pure.pure (f := Query.Scalar) 0 else
      Query.Scalar.mulDiv req (realizedEquity p) v.totalShares).eval = .ok cap := by
  dsimp only
  by_cases hz : realizedEquity p = 0
  · simp [hz]
    rfl
  · have hne : v.totalShares ≠ 0 := fun h =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hPos)
        (h ▸ UInt64.le_iff_toNat_le.mp (UInt64.le_trans hLe hTot)))
    have hq : req.toNat * (realizedEquity p).toNat / v.totalShares.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _
        (UInt64.le_iff_toNat_le.mp (UInt64.le_trans hLe hTot)))) (UInt64.toNat_lt _)
    simp only [beq_iff_eq, hz, ↓reduceIte, Query.Scalar.mulDiv, hne, hq, ne_eq,
      not_false_eq_true, and_self, floorMulDivU64]

private theorem request_write_rec {r0 : PvRec} {v0 : VaultView} {p0 : PortfolioHeader}
    {slot req : UInt64} {st : SvmState} {rd : Ptr} (rSpan : SpanValid rd PvRec.size)
    (hSt : PvRec.read st rd = r0) :
    let rr := requestedReceipt v0 p0 (toReceiptView r0) slot req
    PvRec.read (Contract.writeWords rd st
      [(PvRecOff.cumShareSlots, rr.cumShareSlots), (PvRecOff.lastAccrualSlot, rr.lastAccrualSlot),
       (PvRecOff.pendingWithdrawShares, rr.pendingWithdrawShares),
       (PvRecOff.withdrawRequestSlot, rr.withdrawRequestSlot),
       (PvRecOff.withdrawUnlockSlot, rr.withdrawUnlockSlot),
       (PvRecOff.exitCapPayout, rr.exitCapPayout)]) rd =
      { r0 with
        cum := rr.cumShareSlots, lastAccrual := rr.lastAccrualSlot,
        pending := rr.pendingWithdrawShares, requestSlot := rr.withdrawRequestSlot,
        unlock := rr.withdrawUnlockSlot, exitCap := rr.exitCapPayout } := by
  simp only [Contract.writeWords, wr_cap rSpan, wr_unlock rSpan, wr_request rSpan,
    wr_pending rSpan, wr_last rSpan, wr_cum rSpan, hSt]

theorem requestWithdrawBooksAndAuth_proved : RequestWithdrawBooksAndAuth := by
  constructor
  · -- Forward liveness on idle (0-active-leg) portfolio
    intro c pid vaultKey receiptKey ownerKey pflKey percKey reqShares vA rA pA
      ms ix v0 r0 p0 S hLive hvA hvOwn hvSz hvMag hrA hrOwn hrSz hrMag hrVault hrOwner
      hpA hPerc hPfl hpOwn hpSz hpMag hpFit hIdleLegs hPos hLe hTot hDead hPend0 hDue hFitPend
    have h5 : 5 ≤ ms.length := by simp [ms, requestWithdrawMetas]
    have hIxLen : 9 ≤ ix.size := by
      simp [ix, requestWithdrawIx, u64ToLeBytes, ByteArray.size]
    have hIxPos : 0 < ix.size := by omega
    have hTag : byteArrayRead ix 0 = 5 := rfl
    have hReqByte : byteArrayReadU64 ix 1 = reqShares := byteArrayReadU64_requestWithdrawIx reqShares
    have hRoute := parseVault5_route S h5 hIxPos hTag
    have hPin : Pinned vaultKey pflKey percKey c :=
      ⟨by simpa [vaultOf, PvVault.readBytes, PvVault.percProgOff, PvOff.percProg,
          Chain.acctOrEmpty, hvA, v0, readVault] using hPerc,
       by simpa [vaultOf, PvVault.readBytes, PvVault.portfolioOff, PvOff.vaultPortfolio,
          Chain.acctOrEmpty, hvA, v0, readVault] using hPfl,
       by simpa [Chain.acctOrEmpty, hpA] using hpOwn,
       by simpa [Chain.acctOrEmpty, hpA] using hpSz,
       by simpa [pflOf, Chain.acctOrEmpty, hpA] using hpMag,
       by simpa [pflOf, Chain.acctOrEmpty, hpA] using hpFit⟩
    have hVSzE : (c.acctOrEmpty vaultKey).data.size = PvOff.size.toNat := by
      simpa [Chain.acctOrEmpty, hvA] using hvSz
    have hRSzE : (c.acctOrEmpty receiptKey).data.size = PvRecOff.size.toNat := by
      simpa [Chain.acctOrEmpty, hrA] using hrSz
    have hClockExec : TxForward.TxExecution (fun _ => False)
        (requestClock (UInt64.ofNat ms.length)
          (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        S.slots.sPre fun r _ => r = c.slot := by
      have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre
        (S.room (by decide)) (stack_aligned_sPre S)
      have room64 := S.room (by decide : 264 ≤ STACK_MEM_HI.toNat)
      unfold requestClock
      show TxForward.TxExecution _ _ _ _
      svm_fwd_step using [ck.1]
      have hmem := ck.1.mem
      simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
      show TxForward.TxExecution _ _ _ _
      svm_fwd_step using [fwd_mktStart S (i := 4) (by omega) hmem (UInt64.ofNat ms.length - 5)]
      refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
      have acc5 := hmem.trans_same fS
      have hFresh := fresh_of_idle S (ip := 3) (by omega)
        (mode := 2) (start := if (UInt64.ofNat ms.length - 5) > 0 then S.slots.slotPtr 5 else 0)
        (key := AccountView.keyPtr (S.slots.slotPtr 4)) (k := UInt64.ofNat ms.length - 5)
        (by
          change (c.acctOrEmpty pflKey).data.size = PflOff.size.toNat
          simpa [Chain.acctOrEmpty, hpA] using hpSz)
        (fun i => by
          change byteArrayRead (c.acctOrEmpty pflKey).data (legActive i.val).toNat = 0
          simpa [Chain.acctOrEmpty, hpA, legActive] using hIdleLegs i.val i.isLt)
      have hNavFit : (PromiseVaultDelayedExitFwd.equity (pflOf c pflKey)).toNat + (0 : UInt64).toNat < 2 ^ 64 :=
        UInt64.toNat_lt _
      show TxForward.TxExecution _ _ _ _
      svm_fwd_step using [fwd_nav S (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega)
        rfl rfl rfl hPin (Nat.le_of_eq hVSzE.symm) hFresh hNavFit acc5 top ctx room5]
      exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩
    obtain ⟨_, wClk, hTime, rfl⟩ := hClockExec
    have ver := PercolatorVault.requestAction.verify requestWithdrawVault_safe
      requestWithdrawVault_bounded S (reqIdx h5) STACK_MEM_HI c.slot hTime hRoute
    rw [sPre_with_sp S] at ver
    have hNe : vaultKey ≠ receiptKey :=
      S.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
    let rr := requestedReceipt v0 p0 r0 c.slot reqShares
    have hEqCap := request_eval_eq_res (v := v0) (p := p0) (r := r0) hPos hLe hTot
    have hAct : (if r0.shares ≥ r0.pendingWithdrawShares then
        r0.shares - r0.pendingWithdrawShares else 0) = r0.shares := by
      simp [hPend0]
    have hEval : PercolatorVault.requestAction.eval
        (Query.inputs c ms [ownerKey] ix pid (reqIdx h5)) c.slot =
        .ok ([(PvOff.totalPendingShares, v0.totalPendingShares + reqShares)],
          [(PvRecOff.cumShareSlots, rr.cumShareSlots), (PvRecOff.lastAccrualSlot, rr.lastAccrualSlot),
           (PvRecOff.pendingWithdrawShares, rr.pendingWithdrawShares),
           (PvRecOff.withdrawRequestSlot, rr.withdrawRequestSlot),
           (PvRecOff.withdrawUnlockSlot, rr.withdrawUnlockSlot),
           (PvRecOff.exitCapPayout, rr.exitCapPayout)]) := by
      refine (Query.Update2.eval_ok ..).mpr ⟨hIxLen,
        ⟨reqShares, r0.shares, v0.totalShares, v0.withdrawDelaySlots,
         v0.totalPendingShares, r0.lastAccrualSlot, r0.cumShareSlots,
         p0.capital, p0.totalLockedMm⟩, ?_,
        ⟨c.slot + v0.withdrawDelaySlots, rr.exitCapPayout,
         v0.totalPendingShares + reqShares, rr.cumShareSlots⟩, ?_, rfl, ?_⟩
      · svm_query_ok [PercolatorVault.requestAction, requestQuery]
        simp only [Query.inputs, reqIdx, ms, requestWithdrawMetas, List.map_nil, List.append_nil,
          List.getElem_cons_zero, List.getElem_cons_succ, Chain.acctOrEmpty, hvA, hrA, hpA]
        rw [show (1 : UInt64).toNat = 1 from rfl, hReqByte]
        refine ⟨by simp [hNe], S.metaWritable ⟨0, by omega⟩ rfl, S.metaWritable ⟨1, by omega⟩ rfl,
          decide_eq_true (List.mem_singleton_self _),
          ⟨decide_eq_true hvOwn, congrArg UInt64.ofNat hvSz, hvMag⟩,
          decide_eq_true hPerc.symm, decide_eq_true hrOwn, congrArg UInt64.ofNat hrSz, hrMag,
          decide_eq_true hrVault, decide_eq_true hrOwner, ?_, hPend0,
          decide_eq_true hPfl.symm, decide_eq_true hpOwn, congrArg UInt64.ofNat hpSz, hpMag, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hPos, hLe⟩, hTot⟩, hDead⟩
      · simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
          Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure,
          Query.Scalar.add, hDue, hpFit, hFitPend, ↓reduceIte, Except.ok.injEq]
        refine ⟨c.slot + v0.withdrawDelaySlots, rfl, realizedEquity p0, rfl, rr.exitCapPayout, ?_,
          v0.totalPendingShares + reqShares, rfl, ?_⟩
        · by_cases hz : realizedEquity p0 = 0
          · exact Or.inl ⟨beq_iff_eq.mpr hz, by simp [rr, requestedReceipt, hz]⟩
          · refine Or.inr ⟨beq_eq_false_iff_ne.mpr hz, ?_⟩
            simpa [rr, requestedReceipt, hz] using hEqCap
        · simp [rr, requestedReceipt, accrueReceipt, hAct]
      · rfl
    have hEn := (PercolatorVault.requestAction.enabled requestWithdrawVault_safe (reqIdx h5) c.slot).mpr ⟨_, hEval⟩
    obtain ⟨⟨⟩, t, hExecRun, _⟩ := ver.forward hEn
    have hRun : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := hExecRun.run
    have hOk : vaultOk c pid ms [ownerKey] ix = true := by
      change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
      rw [hRun]
      rfl
    obtain ⟨v', r', hv', hReadV, hr', hReadR, hFrame⟩ :=
      twoAcct_readback S (by omega) (reqIdx h5) rfl rfl requestWithdrawVault_safe hLive hRun ver
        hEval hVSzE hRSzE (fun st rSpan hSt => by
          have h := request_write_rec (v0 := v0) (p0 := p0) (slot := c.slot) (req := reqShares) rSpan hSt
          simpa [ms, requestWithdrawMetas, List.map_nil, List.append_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, Chain.acctOrEmpty, hrA,
            toReceiptView_readBytes, rr] using h)
    refine ⟨hOk, ⟨v', r', hv', ?_, hr', ?_⟩, hFrame⟩
    · simpa [ms, requestWithdrawMetas, List.map_nil, List.append_nil,
        List.getElem_cons_zero, Chain.acctOrEmpty, hvA] using hReadV
    · exact hReadR
  · -- Backward soundness (any portfolio, flat or open!)
    intro c pid ms sg ix S hLive hIx hTag hOkBool
    have hOkStep : ∃ t, PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := by
      cases h : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre with
      | ok u t => exact ⟨t, rfl⟩
      | err e t =>
        change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true at hOkBool
        rw [h] at hOkBool
        cases hOkBool
    obtain ⟨t, hRun⟩ := hOkStep
    have hLen5 : 5 ≤ ms.length := by
      have hRun' := (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (dispatch_op_eq S 5 hIx hTag)).symm.trans hRun
      change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = .ok () t at hRun'
      unfold handleRequestWithdrawVault at hRun'
      rw [CheckedDispatch.bind_ok (TxBuilderAuto.parseIxOnly_ok S.slots)] at hRun'
      obtain ⟨_, _, hGe, _⟩ := (bind_ok_iff ..).mp hRun'
      simp only [SolanaM.require] at hGe
      split at hGe
      · rename_i hG
        simp only [ge_iff_le, UInt64.le_iff_toNat_le, msLen_toNat_eq S] at hG
        exact of_decide_eq_true hG
      · cases hGe
    rcases ms with _ | ⟨vault, _ | ⟨receipt, _ | ⟨owner, _ | ⟨vaultPfl, _ | ⟨percProg, rest⟩⟩⟩⟩⟩
    · simp at hLen5
    · simp at hLen5
    · simp at hLen5
    · simp at hLen5
    · simp at hLen5
    · have hRoute := parseVault5_route S hLen5 hIx hTag
      have hRunAct := hRoute.symm.trans hRun
      dsimp only [Query.Update2.run] at hRunAct
      obtain ⟨_, wReq, hIxReq, hRunAct⟩ := (bind_ok_iff ..).mp hRunAct
      have hReqPair : 9 ≤ ix.size ∧ wReq = S.slots.sPre := by
        simp only [SolanaM.require] at hIxReq
        split at hIxReq
        · rename_i hG
          obtain ⟨_, hW⟩ := SvmStep.ok.inj hIxReq
          simp only [ge_iff_le, UInt64.le_iff_toNat_le, Query.cursor,
            Query.slotCursor, S.ixLen] at hG
          exact ⟨of_decide_eq_true hG, hW.symm⟩
        · cases hIxReq
      obtain ⟨hLen9, rfl⟩ := hReqPair
      obtain ⟨a, sQ, hQRun, hRunAct⟩ := (bind_ok_iff ..).mp hRunAct
      have hDec := Query.decodeSlots S.slots (reqIdx hLen5) (fun _ => S.nonDup _)
        (MemStackOr.refl _ _) hLen9
      have hQEq := PercolatorVault.requestAction.read.valid hDec
        (requestWithdrawVault_bounded (Query.inputs c _ sg ix pid (reqIdx hLen5)) hLen9)
      rw [hQEq] at hQRun
      cases hQEval : PercolatorVault.requestAction.read.eval (Query.inputs c _ sg ix pid (reqIdx hLen5)) with
      | error e => simp [hQEval, Query.result] at hQRun
      | ok a' =>
        simp only [hQEval, Query.result, SvmStep.ok.injEq] at hQRun
        obtain ⟨rfl, rfl⟩ := hQRun
        obtain ⟨slot, wClk, hClk, hRunAct⟩ := (bind_ok_iff ..).mp hRunAct
        obtain ⟨rfl, hTime⟩ := requestClock_ok_exec S hLen5 hClk
        have ver := PercolatorVault.requestAction.verify requestWithdrawVault_safe
          requestWithdrawVault_bounded S (reqIdx hLen5) STACK_MEM_HI c.slot hTime hRoute
        rw [sPre_with_sp S] at ver
        have hEn := (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid).1.mp
          (by
            change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
            rw [hRun]
            rfl)
        obtain ⟨⟨fs₁, fs₂⟩, hEval⟩ := (PercolatorVault.requestAction.enabled
          requestWithdrawVault_safe (reqIdx hLen5) c.slot).mp hEn
        obtain ⟨_, a0, hQ0, b0, hC0, hF1, hF2⟩ := (Query.Update2.eval_ok ..).mp hEval
        rw [hQEval, Except.ok.injEq] at hQ0
        subst hQ0
        svm_query_ok [PercolatorVault.requestAction, requestQuery] at hQEval
        obtain ⟨hNe, hWrV, hWrR, hSg, ⟨hOwnV, hSzV, hMagV⟩, hPercK, hOwnR, hSzR, hMagR,
          hRVault, hROwn, hBounds, hPend0, hPflK, hPflOwn, hPflSz, hPflMag, hA0⟩ := hQEval
        subst hA0
        simp only [Query.inputs, reqIdx, List.getElem_cons_zero, List.getElem_cons_succ,
          Bool.not_eq_true'] at hNe hWrV hWrR hSg hOwnV hSzV hMagV hPercK
        simp only [Query.inputs, reqIdx, List.getElem_cons_zero, List.getElem_cons_succ,
          Bool.and_eq_true] at hOwnR hSzR hMagR hRVault hROwn hBounds hPend0
        simp only [Query.inputs, reqIdx, List.getElem_cons_zero, List.getElem_cons_succ]
          at hPflK hPflOwn hPflSz hPflMag
        have hNe' : vault.key ≠ receipt.key := of_decide_eq_false hNe
        have hSg' : owner.key ∈ sg := of_decide_eq_true hSg
        have hOwnV' : (c.acctOrEmpty vault.key).owner = pid := of_decide_eq_true hOwnV
        have hPercK' : percProg.key = (readVault (c.acctOrEmpty vault.key).data).percProg :=
          of_decide_eq_true hPercK
        have hOwnR' : (c.acctOrEmpty receipt.key).owner = pid := of_decide_eq_true hOwnR
        have hRVault' : (readReceipt (c.acctOrEmpty receipt.key).data).vault = vault.key :=
          of_decide_eq_true hRVault
        have hROwn' : (readReceipt (c.acctOrEmpty receipt.key).data).owner = owner.key :=
          of_decide_eq_true hROwn
        have hPflK' : vaultPfl.key = (readVault (c.acctOrEmpty vault.key).data).vaultPortfolio :=
          of_decide_eq_true hPflK
        have hPflOwn' : (c.acctOrEmpty vaultPfl.key).owner = percProg.key := of_decide_eq_true hPflOwn
        have hPos : 0 < byteArrayReadU64 ix 1 := of_decide_eq_true hBounds.1.1.1
        have hLe : byteArrayReadU64 ix 1 ≤ (readReceipt (c.acctOrEmpty receipt.key).data).shares :=
          of_decide_eq_true hBounds.1.1.2
        have hTot : (readReceipt (c.acctOrEmpty receipt.key).data).shares ≤
            (readVault (c.acctOrEmpty vault.key).data).totalShares := of_decide_eq_true hBounds.1.2
        have hDead : DEAD_PV_SHARES ≤
            (readVault (c.acctOrEmpty vault.key).data).totalShares - byteArrayReadU64 ix 1 :=
          of_decide_eq_true hBounds.2
        have hWrV' : vault.isWritable = true :=
          isWritable_of_metaIsWritable S.keys (i := ⟨0, by omega⟩) hWrV
        have hWrR' : receipt.isWritable = true :=
          isWritable_of_metaIsWritable S.keys (i := ⟨1, by omega⟩) hWrR
        simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
          Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure,
          Query.Scalar.add] at hC0
        obtain ⟨uSlot, hUSlot, totCap, hTotCap, capPay, hCapPay, newPend, hNewPend, hB0⟩ := hC0
        split at hUSlot
        · rename_i hDue
          obtain rfl := Except.ok.inj hUSlot
          split at hTotCap
          · rename_i hCapFit
            obtain rfl := Except.ok.inj hTotCap
            split at hNewPend
            · rename_i hPendFit
              obtain rfl := Except.ok.inj hNewPend
              subst hB0
              have hVSizeNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
                have := congrArg UInt64.toNat hSzV
                rw [acctSize_toNat_eq S (by simp)] at this
                exact this
              have hRSizeNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
                have := congrArg UInt64.toNat hSzR
                rw [acctSize_toNat_eq S (by simp)] at this
                exact this
              have hCapEq : capPay =
                  (requestedReceipt (readVault (c.acctOrEmpty vault.key).data)
                    (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data)
                    (readReceipt (c.acctOrEmpty receipt.key).data)
                    c.slot (byteArrayReadU64 ix 1)).exitCapPayout := by
                have hEv := request_eval_eq_res (v := readVault (c.acctOrEmpty vault.key).data)
                  (p := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data)
                  (r := readReceipt (c.acctOrEmpty receipt.key).data) hPos hLe hTot
                rcases hCapPay with ⟨hz, hEq⟩ | ⟨hnz, hMd⟩
                · have hz' : realizedEquity (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data) = 0 :=
                    beq_iff_eq.mp hz
                  simp [requestedReceipt, hz', hEq]
                · have hnz' : realizedEquity (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data) ≠ 0 :=
                    beq_eq_false_iff_ne.mp hnz
                  simp only [beq_iff_eq, hnz', ↓reduceIte] at hEv
                  have := Except.ok.inj (hMd.symm.trans hEv)
                  simp [requestedReceipt, hnz', this]
              have hActEq : (if (readReceipt (c.acctOrEmpty receipt.key).data).shares ≥
                  (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares then
                  (readReceipt (c.acctOrEmpty receipt.key).data).shares -
                    (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares else 0) =
                  (readReceipt (c.acctOrEmpty receipt.key).data).shares := by
                have hP0 : (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares = 0 := hPend0
                rw [hP0]
                simp only [ge_iff_le, UInt64.zero_le, ↓reduceIte, UInt64.sub_zero]
              let rr := requestedReceipt (readVault (c.acctOrEmpty vault.key).data)
                (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data)
                (readReceipt (c.acctOrEmpty receipt.key).data)
                c.slot (byteArrayReadU64 ix 1)
              have hF1' : fs₁ = [(PvOff.totalPendingShares,
                  (readVault (c.acctOrEmpty vault.key).data).totalPendingShares + byteArrayReadU64 ix 1)] := by
                rw [← hF1]
                rfl
              have hF2' : fs₂ =
                  [(PvRecOff.cumShareSlots, rr.cumShareSlots), (PvRecOff.lastAccrualSlot, rr.lastAccrualSlot),
                   (PvRecOff.pendingWithdrawShares, rr.pendingWithdrawShares),
                   (PvRecOff.withdrawRequestSlot, rr.withdrawRequestSlot),
                   (PvRecOff.withdrawUnlockSlot, rr.withdrawUnlockSlot),
                   (PvRecOff.exitCapPayout, rr.exitCapPayout)] := by
                rw [← hF2]
                dsimp only [PercolatorVault.requestAction, Writes.put, Writes.nil, rr, requestedReceipt,
                  accrueReceipt]
                rw [hActEq, hCapEq]
                rfl
              rw [hF1', hF2'] at hEval
              obtain ⟨v', r', hv', hReadV, hr', hReadR, hFrame⟩ :=
                twoAcct_readback S (by omega) (reqIdx hLen5) rfl rfl requestWithdrawVault_safe hLive hRun ver
                  hEval hVSizeNat hRSizeNat
                  (fun st rSpan hSt => by
                    have h := request_write_rec (v0 := readVault (c.acctOrEmpty vault.key).data)
                      (p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data)
                      (slot := c.slot) (req := byteArrayReadU64 ix 1) rSpan hSt
                    rw [toReceiptView_readBytes] at h
                    exact h)
              refine ⟨vault, receipt, owner, vaultPfl, percProg, rest, v', r', rfl,
                hLen9, hNe', hWrV', hWrR', hSg', hOwnV', hMagV, hPercK', hOwnR', hMagR,
                hRVault', hROwn', hPflK', hPflOwn', hPflMag,
                hPos, hLe, hTot, hDead, hPend0, hDue, hCapFit, hPendFit,
                hv', hReadV, hr', ?_, hFrame⟩
              exact hReadR
            · simp at hNewPend
          · simp at hTotCap
        · simp at hUSlot

theorem requestWithdrawRejectsUnauthorizedOrInvalid_proved :
    RequestWithdrawRejectsUnauthorizedOrInvalid := by
  intro c pid vault receipt owner vaultPfl percProg rest sg ix ms v0 r0 S hIx hTag hBad
  have h5 : 5 ≤ ms.length := by simp [ms]
  have hRoute := parseVault5_route S h5 hIx hTag
  by_cases hLen9 : 9 ≤ ix.size
  · have hErrQ : ∃ e, PercolatorVault.requestAction.read.eval (Query.inputs c ms sg ix pid (reqIdx h5)) = .error e := by
      cases hEv : PercolatorVault.requestAction.read.eval (Query.inputs c ms sg ix pid (reqIdx h5)) with
      | error e => exact ⟨e, rfl⟩
      | ok a =>
        exfalso
        svm_query_ok [PercolatorVault.requestAction, requestQuery] at hEv
        obtain ⟨_, _, _, hSg, _, _, _, _, _, _, _, hBounds, hPend0, _⟩ := hEv
        simp only [Query.inputs, reqIdx, ms, List.getElem_cons_zero, List.getElem_cons_succ,
          Bool.and_eq_true] at hSg hBounds hPend0
        rcases hBad with hNoSg | hPendNe | ⟨_, hZero | hGtSh | hGtTot | hLtDead⟩
        · exact hNoSg (of_decide_eq_true hSg)
        · exact hPendNe hPend0
        · have hPos := of_decide_eq_true hBounds.1.1.1
          rw [show (1 : UInt64).toNat = 1 from rfl, hZero] at hPos
          exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hPos)
        · exact Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp hGtSh)
            (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBounds.1.1.2))
        · exact Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp hGtTot)
            (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBounds.1.2))
        · exact Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp hLtDead)
            (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBounds.2))
    obtain ⟨e, hErrQ⟩ := hErrQ
    have hGe9 : decide ((Query.cursor S (reqIdx h5)).ix.len ≥ 9) = true := by
      refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
      simp only [Query.cursor, Query.slotCursor, S.ixLen]
      exact hLen9
    have hDec := Query.decodeSlots S.slots (reqIdx h5) (fun _ => S.nonDup _)
      (MemStackOr.refl _ _) hLen9
    have hQRun := PercolatorVault.requestAction.read.valid hDec
      (requestWithdrawVault_bounded (Query.inputs c ms sg ix pid (reqIdx h5)) hLen9)
    have hErr : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .err e S.slots.sPre := by
      rw [hRoute]
      dsimp only [Query.Update2.run]
      have hReq : SolanaM.require (decide ((Query.cursor S (reqIdx h5)).ix.len ≥ 9))
          Err.invalidInstructionData S.slots.sPre = .ok () S.slots.sPre := by
        simp only [SolanaM.require, hGe9, ↓reduceIte]
        rfl
      rw [CheckedDispatch.bind_ok hReq]
      simp only [Bind.bind, SolanaM.bind, hQRun, hErrQ, Query.result]
    exact exec_err_accts hErr
  · have hGe9False : decide ((Query.cursor S (reqIdx h5)).ix.len ≥ 9) = false := by
      refine decide_eq_false (fun h => hLen9 ?_)
      have hNat := UInt64.le_iff_toNat_le.mp h
      simp only [Query.cursor, Query.slotCursor, S.ixLen] at hNat
      exact hNat
    have hErr : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
        .err Err.invalidInstructionData S.slots.sPre := by
      rw [hRoute]
      dsimp only [Query.Update2.run]
      simp only [SolanaM.require, hGe9False, Bind.bind, SolanaM.bind]
      rfl
    exact exec_err_accts hErr

/-! ### 6. Promise 3 & Promise 4: Op 6 (`CancelWithdrawVault`) -/

private theorem cancel_write_rec {r0 : PvRec} {slot : UInt64} {st : SvmState} {rd : Ptr}
    (rSpan : SpanValid rd PvRec.size) (hSt : PvRec.read st rd = r0) :
    let cr := cancelledReceipt (toReceiptView r0) slot
    PvRec.read (Contract.writeWords rd st
      [(PvRecOff.cumShareSlots, cr.cumShareSlots), (PvRecOff.lastAccrualSlot, cr.lastAccrualSlot),
       (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0),
       (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
       (PvRecOff.startSlot, slot)]) rd =
      { r0 with
        cum := cr.cumShareSlots, lastAccrual := cr.lastAccrualSlot,
        pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot } := by
  simp only [Contract.writeWords, wr_start rSpan, wr_cap rSpan, wr_unlock rSpan, wr_request rSpan,
    wr_pending rSpan, wr_last rSpan, wr_cum rSpan, hSt]

theorem cancelWithdrawBooksAndAuth_proved : CancelWithdrawBooksAndAuth := by
  constructor
  · -- Forward liveness (unconditional on portfolio state!)
    intro c pid vaultKey receiptKey ownerKey ix vA rA ms v0 r0 S hLive hIx hTag
      hvA hvOwn hvSz hvMag hrA hrOwn hrSz hrMag hrVault hrOwner hPendLe
    have h3 : 3 ≤ ms.length := by simp [ms, cancelWithdrawMetas]
    have hRoute := parseCancel3_route S h3 hIx hTag
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (stack_aligned_sPre S)
    have ver := PercolatorVault.cancelAction.verify cancelWithdrawVault_safe cancelWithdrawVault_bounded
      S (canIdx h3) STACK_MEM_HI c.slot ck.1 hRoute
    rw [sPre_with_sp S] at ver
    have hNe : vaultKey ≠ receiptKey :=
      S.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
    let cr := cancelledReceipt r0 c.slot
    have hEval : PercolatorVault.cancelAction.eval (Query.inputs c ms [ownerKey] ix pid (canIdx h3)) c.slot =
        .ok ([(PvOff.totalPendingShares, v0.totalPendingShares - r0.pendingWithdrawShares)],
          [(PvRecOff.cumShareSlots, cr.cumShareSlots), (PvRecOff.lastAccrualSlot, cr.lastAccrualSlot),
           (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0),
           (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
           (PvRecOff.startSlot, c.slot)]) := by
      refine (Query.Update2.eval_ok ..).mpr ⟨hIx,
        ⟨r0.pendingWithdrawShares, v0.totalPendingShares, r0.shares, r0.lastAccrualSlot, r0.cumShareSlots⟩, ?_,
        ⟨v0.totalPendingShares - r0.pendingWithdrawShares, cr.cumShareSlots⟩, ?_, rfl, rfl⟩
      · svm_query_ok [PercolatorVault.cancelAction, cancelQuery]
        simp only [Query.inputs, canIdx, ms, cancelWithdrawMetas, List.getElem_cons_zero,
          List.getElem_cons_succ, Chain.acctOrEmpty, hvA, hrA]
        exact ⟨by simp [hNe], S.metaWritable ⟨0, by omega⟩ rfl, S.metaWritable ⟨1, by omega⟩ rfl,
          decide_eq_true (List.mem_singleton_self _),
          ⟨decide_eq_true hvOwn, congrArg UInt64.ofNat hvSz, hvMag⟩,
          decide_eq_true hrOwn, congrArg UInt64.ofNat hrSz, hrMag,
          decide_eq_true hrVault, decide_eq_true hrOwner, rfl⟩
      · simp only [PercolatorVault.cancelAction, cancelCompute, Query.Scalar.bind, Query.Scalar.sub,
          Pure.pure, Query.Scalar.pure, Bind.bind, Except.bind, hPendLe, ↓reduceIte]
        rfl
    have hEn := (PercolatorVault.cancelAction.enabled cancelWithdrawVault_safe (canIdx h3) c.slot).mpr ⟨_, hEval⟩
    obtain ⟨⟨⟩, t, hExecRun, _⟩ := ver.forward hEn
    have hRun : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := hExecRun.run
    have hOk : vaultOk c pid ms [ownerKey] ix = true := by
      change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
      rw [hRun]
      rfl
    have hVSz' : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size.toNat := by
      simp [ms, cancelWithdrawMetas, Chain.acctOrEmpty, hvA, hvSz]
    have hRSz' : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = PvRecOff.size.toNat := by
      simp [ms, cancelWithdrawMetas, Chain.acctOrEmpty, hrA, hrSz]
    obtain ⟨v', r', hv', hReadV, hr', hReadR, hFrame⟩ :=
      twoAcct_readback S (by omega) (canIdx h3) rfl rfl cancelWithdrawVault_safe hLive hRun ver
        hEval hVSz' hRSz' (fun st rSpan hSt => by
          have h := cancel_write_rec (slot := c.slot) rSpan hSt
          simpa [ms, cancelWithdrawMetas, List.getElem_cons_succ, List.getElem_cons_zero,
            Chain.acctOrEmpty, hrA, toReceiptView_readBytes, cr] using h)
    refine ⟨hOk, ⟨v', r', hv', ?_, hr', ?_⟩, hFrame⟩
    · simpa [ms, cancelWithdrawMetas, List.getElem_cons_zero, Chain.acctOrEmpty, hvA] using hReadV
    · exact hReadR
  · -- Backward soundness
    intro c pid ms sg ix S hLive hIx hTag hOkBool
    have hOkStep : ∃ t, PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := by
      cases h : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre with
      | ok u t => exact ⟨t, rfl⟩
      | err e t =>
        change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true at hOkBool
        rw [h] at hOkBool
        cases hOkBool
    obtain ⟨t, hRun⟩ := hOkStep
    have hLen3 : 3 ≤ ms.length := by
      have hRun' := (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (dispatch_op_eq S 6 hIx hTag)).symm.trans hRun
      change handleCancelWithdrawVault ACC_MEM_LO S.slots.sPre = .ok () t at hRun'
      unfold handleCancelWithdrawVault at hRun'
      obtain ⟨_, _, hP3, _⟩ := (bind_ok_iff ..).mp hRun'
      unfold LeanSVM.Input.parseStrict3 LeanSVM.Input.parse3 at hP3
      obtain ⟨_, _, hP3', _⟩ := (bind_ok_iff ..).mp hP3
      have hNum : LeanSVM.Input.numAccounts ACC_MEM_LO S.slots.sPre =
          .ok (UInt64.ofNat ms.length) S.slots.sPre := by
        have hPx := TxBuilderAuto.parseIxOnly_ok S.slots
        unfold LeanSVM.Input.parseIxOnly at hPx
        obtain ⟨n, sN, hN, hRest⟩ := (bind_ok_iff ..).mp hPx
        have hNS : sN = S.slots.sPre := by
          unfold LeanSVM.Input.numAccounts rawLoadU64 at hN
          exact (SvmStep.ok.inj hN).2.symm
        subst hNS
        obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
        obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
        have hEqN : n = UInt64.ofNat ms.length := by
          have hT := (SvmStep.ok.inj hRest).1
          exact congrArg Prod.fst hT
        rwa [hEqN] at hN
      rw [CheckedDispatch.bind_ok hNum] at hP3'
      dsimp only at hP3'
      obtain ⟨_, _, hGe, _⟩ := (bind_ok_iff ..).mp hP3'
      simp only [SolanaM.require] at hGe
      split at hGe
      · rename_i hG
        simp only [ge_iff_le, UInt64.le_iff_toNat_le, msLen_toNat_eq S] at hG
        exact of_decide_eq_true hG
      · cases hGe
    rcases ms with _ | ⟨vault, _ | ⟨receipt, _ | ⟨owner, rest⟩⟩⟩
    · simp at hLen3
    · simp at hLen3
    · simp at hLen3
    · have hRoute := parseCancel3_route S hLen3 hIx hTag
      have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (stack_aligned_sPre S)
      have ver := PercolatorVault.cancelAction.verify cancelWithdrawVault_safe cancelWithdrawVault_bounded
        S (canIdx hLen3) STACK_MEM_HI c.slot ck.1 hRoute
      rw [sPre_with_sp S] at ver
      have hEn := (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid).1.mp
        (by
          change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
          rw [hRun]
          rfl)
      obtain ⟨⟨fs₁, fs₂⟩, hEval⟩ := (PercolatorVault.cancelAction.enabled
        cancelWithdrawVault_safe (canIdx hLen3) c.slot).mp hEn
      obtain ⟨_, a0, hQ0, b0, hC0, hF1, hF2⟩ := (Query.Update2.eval_ok ..).mp hEval
      svm_query_ok [PercolatorVault.cancelAction, cancelQuery] at hQ0
      obtain ⟨hNe, hWrV, hWrR, hSg, ⟨hOwnV, hSzV, hMagV⟩, hOwnR, hSzR, hMagR, hRVault, hROwn, hA0⟩ := hQ0
      subst hA0
      simp only [Query.inputs, canIdx, List.getElem_cons_zero, List.getElem_cons_succ,
        Bool.not_eq_true'] at hNe hWrV hWrR hSg hOwnV hSzV hMagV hOwnR hSzR hMagR hRVault hROwn
      have hNe' : vault.key ≠ receipt.key := of_decide_eq_false hNe
      have hSg' : owner.key ∈ sg := of_decide_eq_true hSg
      have hOwnV' : (c.acctOrEmpty vault.key).owner = pid := of_decide_eq_true hOwnV
      have hOwnR' : (c.acctOrEmpty receipt.key).owner = pid := of_decide_eq_true hOwnR
      have hRVault' : (readReceipt (c.acctOrEmpty receipt.key).data).vault = vault.key :=
        of_decide_eq_true hRVault
      have hROwn' : (readReceipt (c.acctOrEmpty receipt.key).data).owner = owner.key :=
        of_decide_eq_true hROwn
      have hWrV' : vault.isWritable = true :=
        isWritable_of_metaIsWritable S.keys (i := ⟨0, by omega⟩) hWrV
      have hWrR' : receipt.isWritable = true :=
        isWritable_of_metaIsWritable S.keys (i := ⟨1, by omega⟩) hWrR
      simp only [PercolatorVault.cancelAction, cancelCompute, Query.Scalar.bind, Query.Scalar.sub,
        Pure.pure, Query.Scalar.pure] at hC0
      split at hC0
      · rename_i hPendLe
        have hB0Eq := Except.ok.inj hC0
        subst hB0Eq
        have hVSizeNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
          have := congrArg UInt64.toNat hSzV
          rw [acctSize_toNat_eq S (by simp)] at this
          exact this
        have hRSizeNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
          have := congrArg UInt64.toNat hSzR
          rw [acctSize_toNat_eq S (by simp)] at this
          exact this
        let cr := cancelledReceipt (readReceipt (c.acctOrEmpty receipt.key).data) c.slot
        have hF1' : fs₁ = [(PvOff.totalPendingShares,
            (readVault (c.acctOrEmpty vault.key).data).totalPendingShares -
              (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares)] := by
          rw [← hF1]
          rfl
        have hF2' : fs₂ =
            [(PvRecOff.cumShareSlots, cr.cumShareSlots), (PvRecOff.lastAccrualSlot, cr.lastAccrualSlot),
             (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0),
             (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
             (PvRecOff.startSlot, c.slot)] := by
          rw [← hF2]
          rfl
        rw [hF1', hF2'] at hEval
        obtain ⟨v', r', hv', hReadV, hr', hReadR, hFrame⟩ :=
          twoAcct_readback S (by omega) (canIdx hLen3) rfl rfl cancelWithdrawVault_safe hLive hRun ver
            hEval hVSizeNat hRSizeNat (fun st rSpan hSt => by
              have h := cancel_write_rec (slot := c.slot) rSpan hSt
              rw [toReceiptView_readBytes] at h
              exact h)
        refine ⟨vault, receipt, owner, rest, v', r', rfl,
          hNe', hWrV', hWrR', hSg', hOwnV', hMagV, hOwnR', hMagR, hRVault', hROwn', hPendLe,
          hv', hReadV, hr', hReadR, hFrame⟩
      · cases hC0

theorem cancelWithdrawRejectsUnauthorized_proved : CancelWithdrawRejectsUnauthorized := by
  intro c pid vault receipt owner rest sg ix ms r0 S hIx hTag hBad
  have h3 : 3 ≤ ms.length := by simp [ms]
  have hRoute := parseCancel3_route S h3 hIx hTag
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (stack_aligned_sPre S)
  have ver := PercolatorVault.cancelAction.verify cancelWithdrawVault_safe cancelWithdrawVault_bounded
    S (canIdx h3) STACK_MEM_HI c.slot ck.1 hRoute
  rw [sPre_with_sp S] at ver
  have hDis : ¬(PercolatorVault.cancelAction.model (Query.inputs c ms sg ix pid (canIdx h3)) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
    intro hEn
    obtain ⟨_, hEval⟩ := (PercolatorVault.cancelAction.enabled cancelWithdrawVault_safe (canIdx h3) c.slot).mp hEn
    obtain ⟨_, a0, hQ0, _⟩ := (Query.Update2.eval_ok ..).mp hEval
    svm_query_ok [PercolatorVault.cancelAction, cancelQuery] at hQ0
    obtain ⟨_, _, _, hSg, _, _, _, _, _, hROwn, _⟩ := hQ0
    simp only [Query.inputs, canIdx, ms, List.getElem_cons_zero, List.getElem_cons_succ] at hSg hROwn
    rcases hBad with hNoSg | hNeOwn
    · exact hNoSg (of_decide_eq_true hSg)
    · exact hNeOwn (of_decide_eq_true hROwn)
  exact Query.Update.outcome_rollback_of_disabled hDis
    (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)

/-! ### 7. Promise 5, 6, 7 & 8: Ops 7 & 8 (`RequestVaultAmmExit` & `CancelVaultAmmExit`) -/

private theorem ammExitAccountsOk_to_isolation {c : Chain} {pid : Pubkey}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hNodup : ((vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest).map TxAccMeta.key).Nodup)
    (h : AmmExitAccountsOk (Query.inputs c (vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest)
      sg ix pid (ammExitIndex (by simp)))) :
    AmmExitIsolation c pid vault vaultPfl vaultAuthPda matcherProg ammCtx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  exact isWritable_of_metaIsWritable hNodup (i := ⟨4, by simp⟩) h11

private theorem requestAmmExitOk_to_audit {c : Chain} {pid : Pubkey}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hNodup : ((vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest).map TxAccMeta.key).Nodup)
    (h : RequestAmmExitOk (Query.inputs c (vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest)
      sg ix pid (ammExitIndex (by simp)))) :
    AmmExitIsolation c pid vault vaultPfl vaultAuthPda matcherProg ammCtx ∧
    AmmExitLiquidityShortfall
      (readVault (c.acctOrEmpty vault.key).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data) := by
  refine ⟨ammExitAccountsOk_to_isolation hNodup h.1, h.2⟩

private theorem ammExit_len5 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (op : UInt8) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = op) (hOp78 : op = 7 ∨ op = 8)
    {post : SvmState} (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    5 ≤ ms.length := by
  have hv := validSerializedInput_of_mem_eq (s1 := S.slots.sPre) (s2 := sPreCpi S cpiH) rfl S.slots.validInput
  have hInj := SvmStep.ok.inj (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  have hOp : CheckedDispatch.OpcodeInput op ACC_MEM_LO (sPreCpi S cpiH) :=
    ⟨_, _, _, _, hInj.1 ▸ hv.parseIxOnly_valid, S.ixLen ▸ hIx, (u64_add_0 _ ▸ S.ixByte 0 hIx).trans hTag⟩
  have hRun := (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk
  have hParseOk := hInj.1 ▸ hv.parseIxOnly_valid
  have hCheck : ∀ {u : Unit} {w : SvmState},
      SolanaM.require (decide (UInt64.ofNat ms.length ≥ 5)) Err.invalidInstructionData
        (sPreCpi S cpiH) = .ok u w → 5 ≤ ms.length := by
    intro u w hGe
    simp only [SolanaM.require] at hGe
    split at hGe
    · rename_i hG
      simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, msLen_toNat_eq S] at hG
      exact hG
    · cases hGe
  rcases hOp78 with rfl | rfl
  · change handleRequestVaultAmmExit ACC_MEM_LO (sPreCpi S cpiH) = .ok () post at hRun
    unfold handleRequestVaultAmmExit runVaultAmmExit at hRun
    rw [CheckedDispatch.bind_ok hParseOk] at hRun
    obtain ⟨_, _, hGe, _⟩ := (bind_ok_iff ..).mp hRun
    exact hCheck hGe
  · change handleCancelVaultAmmExit ACC_MEM_LO (sPreCpi S cpiH) = .ok () post at hRun
    unfold handleCancelVaultAmmExit runVaultAmmExit at hRun
    rw [CheckedDispatch.bind_ok hParseOk] at hRun
    obtain ⟨_, _, hGe, _⟩ := (bind_ok_iff ..).mp hRun
    exact hCheck hGe

theorem requestVaultAmmExitGuardAndIsolation_proved : RequestVaultAmmExitGuardAndIsolation := by
  intro c pid ms sg ix cpiH post S hIx hTag hOk
  have h5 := ammExit_len5 S cpiH 7 hIx hTag (Or.inl rfl) hOk
  rcases ms with _ | ⟨vault, _ | ⟨vaultPfl, _ | ⟨vaultAuthPda, _ | ⟨matcherProg, _ | ⟨ammCtx, rest⟩⟩⟩⟩⟩
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · have hSound := vault_request_amm_exit_ok_sound S h5 cpiH hTag hIx hOk
    exact ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, rest, rfl,
      requestAmmExitOk_to_audit S.keys hSound⟩

theorem requestVaultAmmExitRejectsNoShortfall_proved : RequestVaultAmmExitRejectsNoShortfall := by
  intro c pid vault vaultPfl vaultAuthPda matcherProg ammCtx rest sg ix cpiH ms v0 p0 S hIx hTag hNo
  have h5 : 5 ≤ ms.length := by simp [ms]
  have hErrQ : ∃ e, PercolatorVault.requestAmmExitQuery.eval
      (Query.inputs c ms sg ix pid (ammExitIndex h5)) = .error e := by
    cases hEv : PercolatorVault.requestAmmExitQuery.eval
        (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
    | error e => exact ⟨e, rfl⟩
    | ok bump =>
      exfalso
      exact hNo (requestAmmExitOk_to_audit S.keys (requestVaultAmmExit_sound hEv).1).2
  obtain ⟨e, hErrQ⟩ := hErrQ
  have hDisp := vault_request_amm_exit_dispatch S h5 cpiH hTag hIx
  rw [hErrQ] at hDisp
  have hDef := vault_request_amm_exit_dispatch S h5 defaultCpiHandler hTag hIx
  rw [hErrQ] at hDef
  have hEqDef : sPreCpi S defaultCpiHandler = serializeTx c ms sg ix pid := rfl
  rw [hEqDef] at hDef
  exact ⟨⟨e, hDisp⟩, exec_err_accts hDef⟩

theorem cancelVaultAmmExitRequiresZeroPending_proved : CancelVaultAmmExitRequiresZeroPending := by
  intro c pid ms sg ix cpiH post S hIx hTag hOk
  have h5 := ammExit_len5 S cpiH 8 hIx hTag (Or.inr rfl) hOk
  rcases ms with _ | ⟨vault, _ | ⟨vaultPfl, _ | ⟨vaultAuthPda, _ | ⟨matcherProg, _ | ⟨ammCtx, rest⟩⟩⟩⟩⟩
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · simp at h5
  · have hSound := vault_cancel_amm_exit_ok_sound S h5 cpiH hTag hIx hOk
    exact ⟨vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx, rest, rfl,
      ammExitAccountsOk_to_isolation S.keys hSound.1, hSound.2⟩

theorem cancelVaultAmmExitRejectsPendingWithdraw_proved : CancelVaultAmmExitRejectsPendingWithdraw := by
  intro c pid vault vaultPfl vaultAuthPda matcherProg ammCtx rest sg ix cpiH ms S hIx hTag hNe
  have h5 : 5 ≤ ms.length := by simp [ms]
  have hErrQ : ∃ e, PercolatorVault.cancelAmmExitQuery.eval
      (Query.inputs c ms sg ix pid (ammExitIndex h5)) = .error e := by
    cases hEv : PercolatorVault.cancelAmmExitQuery.eval
        (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
    | error e => exact ⟨e, rfl⟩
    | ok bump =>
      exfalso
      exact hNe (cancelVaultAmmExit_sound hEv).2.1
  obtain ⟨e, hErrQ⟩ := hErrQ
  have hDisp := vault_cancel_amm_exit_dispatch S h5 cpiH hTag hIx
  rw [hErrQ] at hDisp
  have hDef := vault_cancel_amm_exit_dispatch S h5 defaultCpiHandler hTag hIx
  rw [hErrQ] at hDef
  have hEqDef : sPreCpi S defaultCpiHandler = serializeTx c ms sg ix pid := rfl
  rw [hEqDef] at hDef
  exact ⟨⟨e, hDisp⟩, exec_err_accts hDef⟩

/-! ### 8. Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses (1-to-1 Paired) -/

private def witReqChain : Chain := WitnessAuto.mkChain 20 reqHappyAccts
private def witCancelChain : Chain := WitnessAuto.mkChain 35 cancelHappyAccts
private def witAmmShortfallChain : Chain := WitnessAuto.mkChain 50 ammShortfallAccts
private def witAmmZeroChain : Chain := WitnessAuto.mkChain 50 ammZeroPendingAccts

private theorem witReqChain_live : VaultLive witReqChain reqMetas := by
  intro k _ a ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [reqHappyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl
  all_goals decide

private theorem witCancelChain_live : VaultLive witCancelChain cancelMetas := by
  intro k _ a ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [cancelHappyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  all_goals decide

private theorem witReqSetupSigned :
    LocalTxSetup witReqChain reqMetas [pvOwnerKey] (requestWithdrawIx 200_000) pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witReqSetupUnsigned :
    LocalTxSetup witReqChain reqMetas [] (requestWithdrawIx 200_000) pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witCancelSetupSigned :
    LocalTxSetup witCancelChain cancelMetas [pvOwnerKey] cancelWithdrawIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witCancelSetupUnsigned :
    LocalTxSetup witCancelChain cancelMetas [] cancelWithdrawIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witAmmReqSetupGood :
    LocalTxSetup witAmmShortfallChain ammExitTestMetas [] requestAmmExitIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witAmmReqSetupBad :
    LocalTxSetup witAmmZeroChain ammExitTestMetas [] requestAmmExitIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witAmmCanSetupGood :
    LocalTxSetup witAmmZeroChain ammExitTestMetas [] cancelAmmExitIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem witAmmCanSetupBad :
    LocalTxSetup witAmmShortfallChain ammExitTestMetas [] cancelAmmExitIx pvPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem requestWithdrawBooksAndAuthNV_proved : RequestWithdrawBooksAndAuthNV := by
  have hvA : witReqChain.accts pvVaultKey = some (mkVaultAcct 1_000_000 100 0) := rfl
  have hrA : witReqChain.accts pvRecKey = some (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10) := rfl
  have hpA : witReqChain.accts pvPflKey = some (mkVaultPflAcct 1_000_000 0 0) := rfl
  have hProps :
      (mkVaultAcct 1_000_000 100 0).data.size = PvOff.size.toNat ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).magic = MAGIC_PVAULT ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).percProg = pvPercKey ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).vaultPortfolio = pvPflKey ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).totalShares = 1_000_000 ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).withdrawDelaySlots = 100 ∧
      (readVault (mkVaultAcct 1_000_000 100 0).data).totalPendingShares = 0 ∧
      (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data.size = PvRecOff.size.toNat ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).magic = MAGIC_PVREC ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).vault = pvVaultKey ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).owner = pvOwnerKey ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).shares = 500_000 ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).pendingWithdrawShares = 0 ∧
      (mkVaultPflAcct 1_000_000 0 0).data.size = PflOff.size.toNat ∧
      (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).capital = 1_000_000 ∧
      (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).totalLockedMm = 0 := by
    decide +kernel
  obtain ⟨hvSz, hvMag, hPerc, hPfl, hTotSh, hDel, hPendV, hrSz, hrMag, hrV, hrO, hrSh, hrP,
    hpSz, hpMag, hpCap, hpMm⟩ := hProps
  have hIdle : ∀ j : Nat, j < MAX_LEGS.toNat →
      byteArrayRead (mkVaultPflAcct 1_000_000 0 0).data
        (PflOff.headerSize + UInt64.ofNat j * PflOff.legStride + LegOff.active).toNat = 0 := by
    intro j hj
    have hM8 : MAX_LEGS.toNat = 8 := rfl
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    all_goals first | decide +kernel | omega
  obtain ⟨hOk, ⟨v', r', hv', hReadV, hr', hReadR⟩, _⟩ :=
    requestWithdrawBooksAndAuth_proved.1 witReqChain pvPid pvVaultKey pvRecKey pvOwnerKey
      pvPflKey pvPercKey 200_000 _ _ _ witReqSetupSigned witReqChain_live
      hvA rfl hvSz hvMag hrA rfl hrSz hrMag hrV hrO hpA hPerc hPfl rfl hpSz hpMag
      (by
        rw [hpCap, hpMm]
        decide)
      hIdle (by decide)
      (by
        rw [hrSh]
        decide)
      (by
        rw [hrSh, hTotSh]
        decide)
      (by
        rw [hTotSh]
        decide)
      hrP
      (by
        rw [hDel]
        decide)
      (by
        rw [hPendV]
        decide)
  refine ⟨witReqChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, pvPflKey, pvPercKey, 200_000,
    _, _, _, v', r', witReqSetupSigned, witReqChain_live, by decide, rfl, by decide,
    hvA, hrA, hpA, hPendV, hrP, hOk, hv', hr', ?_, ?_, ?_, ?_⟩
  · rw [hReadV, hPendV]
    rfl
  · rw [hReadR]
    rfl
  · rw [hReadR]
    rfl
  · rw [hReadR]
    simp only [requestedReceipt, realizedEquity, floorMulDivU64, hpCap, hpMm, hTotSh]
    decide

theorem requestWithdrawRejectsUnauthorizedOrInvalidNV_proved :
    RequestWithdrawRejectsUnauthorizedOrInvalidNV := by
  have hvA : witReqChain.accts pvVaultKey = some (mkVaultAcct 1_000_000 100 0) := rfl
  have hrA : witReqChain.accts pvRecKey = some (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10) := rfl
  have hrOwn : (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).owner = pvOwnerKey := by
    decide +kernel
  have hFail := requestWithdrawRejectsUnauthorizedOrInvalid_proved witReqChain pvPid
    ⟨pvVaultKey, true⟩ ⟨pvRecKey, true⟩ ⟨pvOwnerKey, false⟩ ⟨pvPflKey, false⟩ ⟨pvPercKey, false⟩ []
    [] (requestWithdrawIx 200_000) witReqSetupUnsigned (by decide) rfl (Or.inl (by simp))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPass, _⟩ :=
    requestWithdrawBooksAndAuthNV_proved
  -- Use our exact same fixture for pass:
  have hPassHere : vaultOk witReqChain pvPid reqMetas [pvOwnerKey] (requestWithdrawIx 200_000) = true := by
    have hvProps :
        (mkVaultAcct 1_000_000 100 0).data.size = PvOff.size.toNat ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).magic = MAGIC_PVAULT ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).percProg = pvPercKey ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).vaultPortfolio = pvPflKey ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).totalShares = 1_000_000 ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).withdrawDelaySlots = 100 ∧
        (readVault (mkVaultAcct 1_000_000 100 0).data).totalPendingShares = 0 ∧
        (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data.size = PvRecOff.size.toNat ∧
        (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).magic = MAGIC_PVREC ∧
        (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).vault = pvVaultKey ∧
        (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).shares = 500_000 ∧
        (readReceipt (mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10).data).pendingWithdrawShares = 0 ∧
        (mkVaultPflAcct 1_000_000 0 0).data.size = PflOff.size.toNat ∧
        (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).capital = 1_000_000 ∧
        (PortfolioHeader.readBytes (mkVaultPflAcct 1_000_000 0 0).data).totalLockedMm = 0 := by
      decide +kernel
    obtain ⟨hvSz, hvMag, hPerc, hPfl, hTotSh, hDel, hPendV, hrSz, hrMag, hrV, hrSh, hrP,
      hpSz, hpMag, hpCap, hpMm⟩ := hvProps
    have hIdle : ∀ j : Nat, j < MAX_LEGS.toNat →
        byteArrayRead (mkVaultPflAcct 1_000_000 0 0).data
          (PflOff.headerSize + UInt64.ofNat j * PflOff.legStride + LegOff.active).toNat = 0 := by
      intro j hj
      have hM8 : MAX_LEGS.toNat = 8 := rfl
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
      all_goals first | decide +kernel | omega
    exact (requestWithdrawBooksAndAuth_proved.1 witReqChain pvPid pvVaultKey pvRecKey pvOwnerKey
      pvPflKey pvPercKey 200_000 _ _ _ witReqSetupSigned witReqChain_live
      hvA rfl hvSz hvMag hrA rfl hrSz hrMag hrV hrOwn rfl hPerc hPfl rfl hpSz hpMag
      (by
        rw [hpCap, hpMm]
        decide)
      hIdle (by decide)
      (by
        rw [hrSh]
        decide)
      (by
        rw [hrSh, hTotSh]
        decide)
      (by
        rw [hTotSh]
        decide)
      hrP
      (by
        rw [hDel]
        decide)
      (by
        rw [hPendV]
        decide)).1
  exact ⟨witReqChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, pvPflKey, pvPercKey, 200_000,
    _, _, witReqSetupUnsigned, witReqSetupSigned, by decide, rfl, by decide,
    hvA, hrA, hrOwn, hFail.1, hFail.2, hPassHere⟩

theorem cancelWithdrawBooksAndAuthNV_proved : CancelWithdrawBooksAndAuthNV := by
  have hvA : witCancelChain.accts pvVaultKey = some (mkVaultAcct 1_000_000 100 200_000) := rfl
  have hrA : witCancelChain.accts pvRecKey =
      some (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20) := rfl
  have hProps :
      (mkVaultAcct 1_000_000 100 200_000).data.size = PvOff.size.toNat ∧
      (readVault (mkVaultAcct 1_000_000 100 200_000).data).magic = MAGIC_PVAULT ∧
      (readVault (mkVaultAcct 1_000_000 100 200_000).data).totalPendingShares = 200_000 ∧
      (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data.size = PvRecOff.size.toNat ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).magic = MAGIC_PVREC ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).vault = pvVaultKey ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).owner = pvOwnerKey ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).pendingWithdrawShares =
        200_000 := by
    decide +kernel
  obtain ⟨hvSz, hvMag, hVPend, hrSz, hrMag, hrV, hrO, hrPend⟩ := hProps
  obtain ⟨hOk, ⟨v', r', hv', hReadV, hr', hReadR⟩, _⟩ :=
    cancelWithdrawBooksAndAuth_proved.1 witCancelChain pvPid pvVaultKey pvRecKey pvOwnerKey
      cancelWithdrawIx _ _ witCancelSetupSigned witCancelChain_live (by decide) rfl
      hvA rfl hvSz hvMag hrA rfl hrSz hrMag hrV hrO
      (by
        rw [hrPend, hVPend]
        exact UInt64.le_refl _)
  refine ⟨witCancelChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, _, _, v', r',
    witCancelSetupSigned, witCancelChain_live, by decide, rfl, hvA, hrA,
    by
      rw [hrPend]
      decide,
    by rw [hVPend, hrPend], hOk, hv', hr', ?_, ?_, ?_⟩
  · rw [hReadV, hVPend, hrPend]
    rfl
  · rw [hReadR]
    rfl
  · rw [hReadR]
    rfl

theorem cancelWithdrawRejectsUnauthorizedNV_proved : CancelWithdrawRejectsUnauthorizedNV := by
  have hvA : witCancelChain.accts pvVaultKey = some (mkVaultAcct 1_000_000 100 200_000) := rfl
  have hrA : witCancelChain.accts pvRecKey =
      some (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20) := rfl
  have hrOwn : (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).owner =
      pvOwnerKey := by decide +kernel
  have hFail := cancelWithdrawRejectsUnauthorized_proved witCancelChain pvPid
    ⟨pvVaultKey, true⟩ ⟨pvRecKey, true⟩ ⟨pvOwnerKey, false⟩ [] [] cancelWithdrawIx
    witCancelSetupUnsigned (by decide) rfl (Or.inl (by simp))
  have hProps :
      (mkVaultAcct 1_000_000 100 200_000).data.size = PvOff.size.toNat ∧
      (readVault (mkVaultAcct 1_000_000 100 200_000).data).magic = MAGIC_PVAULT ∧
      (readVault (mkVaultAcct 1_000_000 100 200_000).data).totalPendingShares = 200_000 ∧
      (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data.size = PvRecOff.size.toNat ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).magic = MAGIC_PVREC ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).vault = pvVaultKey ∧
      (readReceipt (mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20).data).pendingWithdrawShares =
        200_000 := by
    decide +kernel
  obtain ⟨hvSz, hvMag, hVPend, hrSz, hrMag, hrV, hrPend⟩ := hProps
  have hPass := (cancelWithdrawBooksAndAuth_proved.1 witCancelChain pvPid pvVaultKey pvRecKey pvOwnerKey
    cancelWithdrawIx _ _ witCancelSetupSigned witCancelChain_live (by decide) rfl
    hvA rfl hvSz hvMag hrA rfl hrSz hrMag hrV hrOwn
    (by
      rw [hrPend, hVPend]
      exact UInt64.le_refl _)).1
  exact ⟨witCancelChain, pvPid, pvVaultKey, pvRecKey, pvOwnerKey, _, _,
    witCancelSetupUnsigned, witCancelSetupSigned, by decide, rfl,
    hvA, hrA, hrOwn, hFail.1, hFail.2, hPass⟩

private theorem step_ok_of_succeeded {step : SvmStep Unit} (h : Contract.succeeded step = true) :
    ∃ post, step = .ok () post := by
  cases step with
  | ok u post => exact ⟨post, rfl⟩
  | err e post => cases h

private theorem witAmmReq_ok :
    ∃ post, vaultDispatchWith witAmmShortfallChain pvPid ammExitTestMetas []
      requestAmmExitIx acceptMatcherCpi = .ok () post :=
  step_ok_of_succeeded (by decide +kernel)

private theorem witAmmCan_ok :
    ∃ post, vaultDispatchWith witAmmZeroChain pvPid ammExitTestMetas []
      cancelAmmExitIx acceptMatcherCpi = .ok () post :=
  step_ok_of_succeeded (by decide +kernel)

theorem requestVaultAmmExitGuardAndIsolationNV_proved : RequestVaultAmmExitGuardAndIsolationNV := by
  obtain ⟨post, hOk⟩ := witAmmReq_ok
  have hSound := requestVaultAmmExitGuardAndIsolation_proved witAmmShortfallChain pvPid
    ammExitTestMetas [] requestAmmExitIx acceptMatcherCpi post witAmmReqSetupGood (by decide) rfl hOk
  obtain ⟨_, _, _, _, _, _, hEq, hIso, hShort⟩ := hSound
  simp only [ammExitTestMetas, ammExitMetas, List.cons.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
  exact ⟨witAmmShortfallChain, pvPid, pvVaultKey, pvPflKey, pvAuthKey, pvMatcherKey, pvAmmCtxKey,
    acceptMatcherCpi, post, witAmmReqSetupGood, by decide, rfl, hIso, hShort, hOk⟩

theorem requestVaultAmmExitRejectsNoShortfallNV_proved : RequestVaultAmmExitRejectsNoShortfallNV := by
  obtain ⟨post, hGood⟩ := witAmmReq_ok
  have hNoBad : ¬AmmExitLiquidityShortfall
      (readVault (witAmmZeroChain.acctOrEmpty pvVaultKey).data)
      (PortfolioHeader.readBytes (witAmmZeroChain.acctOrEmpty pvPflKey).data) := by
    intro h
    have hZ : (readVault (witAmmZeroChain.acctOrEmpty pvVaultKey).data).totalPendingShares = 0 := by
      decide +kernel
    have hPos := h.2.1
    rw [hZ] at hPos
    exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hPos)
  have hShortGood : AmmExitLiquidityShortfall
      (readVault (witAmmShortfallChain.acctOrEmpty pvVaultKey).data)
      (PortfolioHeader.readBytes (witAmmShortfallChain.acctOrEmpty pvPflKey).data) := by
    have hSound := requestVaultAmmExitGuardAndIsolation_proved witAmmShortfallChain pvPid
      ammExitTestMetas [] requestAmmExitIx acceptMatcherCpi post witAmmReqSetupGood (by decide) rfl hGood
    obtain ⟨_, _, _, _, _, _, hEq, _, hS⟩ := hSound
    simp only [ammExitTestMetas, ammExitMetas, List.cons.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
    exact hS
  obtain ⟨⟨e, hErr⟩, hDefF, hDefAccts⟩ :=
    requestVaultAmmExitRejectsNoShortfall_proved witAmmZeroChain pvPid
      ⟨pvVaultKey, false⟩ ⟨pvPflKey, false⟩ ⟨pvAuthKey, false⟩ ⟨pvMatcherKey, false⟩ ⟨pvAmmCtxKey, true⟩
      [] [] requestAmmExitIx acceptMatcherCpi witAmmReqSetupBad (by decide) rfl hNoBad
  exact ⟨witAmmZeroChain, witAmmShortfallChain, pvPid, pvVaultKey, pvPflKey, pvAuthKey,
    pvMatcherKey, pvAmmCtxKey, acceptMatcherCpi, e, post,
    witAmmReqSetupBad, witAmmReqSetupGood, by decide, rfl, hNoBad, hShortGood,
    hErr, hDefF, hDefAccts, hGood⟩

theorem cancelVaultAmmExitRequiresZeroPendingNV_proved : CancelVaultAmmExitRequiresZeroPendingNV := by
  obtain ⟨post, hOk⟩ := witAmmCan_ok
  have hSound := cancelVaultAmmExitRequiresZeroPending_proved witAmmZeroChain pvPid
    ammExitTestMetas [] cancelAmmExitIx acceptMatcherCpi post witAmmCanSetupGood (by decide) rfl hOk
  obtain ⟨_, _, _, _, _, _, hEq, hIso, hZero⟩ := hSound
  simp only [ammExitTestMetas, ammExitMetas, List.cons.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEq
  exact ⟨witAmmZeroChain, pvPid, pvVaultKey, pvPflKey, pvAuthKey, pvMatcherKey, pvAmmCtxKey,
    acceptMatcherCpi, post, witAmmCanSetupGood, by decide, rfl, hIso, hZero, hOk⟩

theorem cancelVaultAmmExitRejectsPendingWithdrawNV_proved : CancelVaultAmmExitRejectsPendingWithdrawNV := by
  obtain ⟨post, hGood⟩ := witAmmCan_ok
  have hNeBad : (readVault (witAmmShortfallChain.acctOrEmpty pvVaultKey).data).totalPendingShares ≠ 0 := by
    decide +kernel
  have hZeroGood : (readVault (witAmmZeroChain.acctOrEmpty pvVaultKey).data).totalPendingShares = 0 := by
    decide +kernel
  obtain ⟨⟨e, hErr⟩, hDefF, hDefAccts⟩ :=
    cancelVaultAmmExitRejectsPendingWithdraw_proved witAmmShortfallChain pvPid
      ⟨pvVaultKey, false⟩ ⟨pvPflKey, false⟩ ⟨pvAuthKey, false⟩ ⟨pvMatcherKey, false⟩ ⟨pvAmmCtxKey, true⟩
      [] [] cancelAmmExitIx acceptMatcherCpi witAmmCanSetupBad (by decide) rfl hNeBad
  exact ⟨witAmmShortfallChain, witAmmZeroChain, pvPid, pvVaultKey, pvPflKey, pvAuthKey,
    pvMatcherKey, pvAmmCtxKey, acceptMatcherCpi, e, post,
    witAmmCanSetupBad, witAmmCanSetupGood, by decide, rfl, hNeBad, hZeroGood,
    hErr, hDefF, hDefAccts, hGood⟩

/-! ### 9. Master Bundle Proof & Namespace Axiom/Hygiene Audit -/

theorem vault_complete : VaultPromises :=
  ⟨requestWithdrawBooksAndAuth_proved,
   requestWithdrawRejectsUnauthorizedOrInvalid_proved,
   cancelWithdrawBooksAndAuth_proved,
   cancelWithdrawRejectsUnauthorized_proved,
   requestVaultAmmExitGuardAndIsolation_proved,
   requestVaultAmmExitRejectsNoShortfall_proved,
   cancelVaultAmmExitRequiresZeroPending_proved,
   cancelVaultAmmExitRejectsPendingWithdraw_proved,
   requestWithdrawBooksAndAuthNV_proved,
   requestWithdrawRejectsUnauthorizedOrInvalidNV_proved,
   cancelWithdrawBooksAndAuthNV_proved,
   cancelWithdrawRejectsUnauthorizedNV_proved,
   requestVaultAmmExitGuardAndIsolationNV_proved,
   requestVaultAmmExitRejectsNoShortfallNV_proved,
   cancelVaultAmmExitRequiresZeroPendingNV_proved,
   cancelVaultAmmExitRejectsPendingWithdrawNV_proved⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.")

end Percolator.Vault.Proofs
