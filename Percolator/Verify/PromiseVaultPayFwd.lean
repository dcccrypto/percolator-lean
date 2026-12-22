import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.HandlerCertified
import LeanSVM.Verify.HandlerCpiForwarded
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.CalleePacket
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedVaultCpiForward
import Percolator.Verify.PromiseCoreDebitFwd
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseInsBufWithdrawFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Oracles.Audit.OracleAdapter
import Percolator.Vault.CrossAudit

/-!
Unified `Query.CpiUpdate2` verification for `PercolatorVault` Op 3 (`WithdrawVault`, `#200`, `#203`,
`#230`, `#232`):

1. `withdrawVault_bounded` & `withdrawVault_safe`: SIMD-0460 fixed-account read/write bounds and
   local target safety for `withdrawAction`.
2. `withdrawVault_zero_verified` / `withdrawVault_zero_checked`: partial zero-payout local
   refinement via `CpiUpdate2.verify_local`.
3. `withdrawVault_cpi_writeback` & `withdrawVault_cpi_validates`: positive-payout partial
   withdrawal verification via `CpiUpdate2.verify_cpi`, `CpiWriteback.of_forwarded_words2_spl`,
   `PromiseCoreDebitFwd.collat_invoke`, `PromiseCoreDebitFwd.collat_linked_paid_exact`, and
   `collat_post_pfl_exit_gate`, discharging every `after_req` and `after_ok` obligation strictly
   from pre-state `VaultCoreLedger` facts for both idle and open portfolios (with zero `Admitted`,
   `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises).
4. `withdrawVault_cpi_settled` & `withdrawVault_cpi_checked`: full 7-effect settlement (vault &
   receipt debits, Core DEX `totalCapital`/`vaultBalance` & `vaultPfl.capital` debits, DEX-vault
   SPL debit, owner-tied recipient SPL credit in `UInt64` and `Nat`, `LedgerFunds`, third-party
   `Contract.Protects`) and pinned-ELF transfer under `CheckedArtifact`.
5. `delayed_settlement_of_ledger`: end-to-end composition of Op 5 (`RequestWithdrawVault`),
   cooldown wait, and matured Op 3 (`WithdrawVault`) settlement directly from pre-state ledger facts.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseVaultPayFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.HandlerCpiForwarded
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto (PlainStep getClockSlot_plain)
open LeanSVM.Verify.CheckedDispatch (bind_ok CheckedCursorRuntimeObligations)
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCallerTransport
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.VaultOps
open Percolator.Verify.TypedCertifiedPercolatorVault
open Percolator.Verify.TypedInsCpiForward (withdrawEntries)
open Percolator.Verify.TypedVaultCpiForward (transfer)
open Percolator.Verify.PromiseInsBufWithdrawFwd (proRata stage stage_forward Registered)
open Percolator.Verify.PromiseCoreDebitFwd (coreCollatContract coreSplScope collat_invoke
  collat_linked_paid_exact collatStaged collatStaged_mem_other collatStaged_mem_pfl collatStaged_mem_dex)
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Oracles.Audit (pythScaleOk)
export Percolator.Oracles.Audit (pythScaleOk)
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (live_of_data_pos bind_same_first)
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.TypedChainComposition (legOf)

private theorem memStackOr_eq {s1 s2 : SvmState} {W : Ptr → Prop} {z : Ptr}
    (fr : MemStackOr s1 s2 W) (hLo : ACC_MEM_LO.toNat ≤ z.toNat) (hW : ¬ W z) : s2.mem z = s1.mem z := by
  have hsh : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact fr z fun h => Or.elim h (fun hst => by omega) hW

private theorem writeWords_frame {base : Ptr} {sz : Nat} {fs : Contract.Words}
    {t : SvmState} (hHi : base.toNat + sz < 2 ^ 64) (hFit : ∀ w ∈ fs, w.1.toNat + 8 ≤ sz) :
    (Contract.writeWords base t fs).stackSp = t.stackSp ∧
    MemStackOr t (Contract.writeWords base t fs)
      (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) := by
  induction fs generalizing t with
  | nil => exact ⟨rfl, MemStackOr.refl _ _⟩
  | cons hd tl ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHd : hd.1.toNat + 8 ≤ sz := hFit hd List.mem_cons_self
    have hAdd : (base + hd.1).toNat = base.toNat + hd.1.toNat := u64_add_toNat_noWrap (by omega)
    have hStep : MemStackOr t (t.writeU64 (base + hd.1) hd.2)
        (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) :=
      (fwd_storeU64 base hd.1 hd.2 t (by omega)).mem.weaken fun pt hpt => by
        have hp1 := hpt.1
        have hp2 := hpt.2
        exact ⟨by omega, by omega⟩
    obtain ⟨hSp, hTail⟩ := ih (t := t.writeU64 (base + hd.1) hd.2) fun w hw => hFit w (List.mem_cons_of_mem _ hw)
    exact ⟨hSp, hStep.trans_same hTail⟩

section WithdrawVaultContract

/-- Every read executed by `WithdrawVault`'s fixed-account query (`withdrawQuery`) stays inside
    the serialized account data, including on every rejection branch (SIMD-0460), while dynamic
    trailing-market scans in `withdrawClock` are separately guarded by runtime `dataLen` checks. -/
theorem withdrawVault_bounded (n : UInt64) : (withdrawAction n).Bounded := by
  intro y _
  svm_query_bounds [withdrawAction, withdrawQuery, pvCheckTokenProg]

/-- Every successful `WithdrawVault` local update writes distinct, writable, program-owned,
    in-bounds vault and receipt accounts. -/
theorem withdrawVault_safe (n : UInt64) : (withdrawAction n).Safe := by
  intro y slot v res fs₁ fs₂ h
  obtain ⟨_, hRead, _, hF1, hF2⟩ := (Query.CpiUpdate2.eval_ok ..).mp h
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, wrV, wrR, _, ne, _, ⟨ownV, szV, _⟩, _, _, _, ownR, szR, _⟩ := hRead
  have ne' : y.key .vault ≠ y.key .receipt :=
    fun heq => Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans ne)
  have vSize : PvOff.size.toNat ≤ (y.acct .vault).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szV.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have rSize : PvRecOff.size.toNat ≤ (y.acct .receipt).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szR.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  refine ⟨ne', wrV, of_decide_eq_true ownV, ?_, wrR, of_decide_eq_true ownR, ?_⟩
  · intro g hg
    rw [← hF1] at hg
    refine Nat.le_trans ?_ vSize
    revert g
    simp [withdrawAction, withdrawVaultWrites, Writes.put, Writes.nil]
    decide
  · intro g hg
    rw [← hF2] at hg
    refine Nat.le_trans ?_ rSize
    revert g
    simp [withdrawAction, withdrawReceiptWrites, Writes.put, Writes.nil]
    decide

def withdrawVaultIndex {ms : List TxAccMeta} (hLen : 11 ≤ ms.length) : WithdrawPos → Fin ms.length
  | .vault => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .destTok => ⟨3, by omega⟩
  | .dex => ⟨4, by omega⟩
  | .vaultPfl => ⟨5, by omega⟩
  | .vaultAuthPda => ⟨6, by omega⟩
  | .mint => ⟨7, by omega⟩
  | .dexVault => ⟨8, by omega⟩
  | .tokProg => ⟨9, by omega⟩
  | .percProg => ⟨10, by omega⟩

abbrev vEntry {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix n c wm sg ix progId) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

private theorem withdrawVault_required {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : Prefix n c wm sg ix progId) (hn : 11 ≤ n)
    (hLen : 11 ≤ wm.length) (pos : WithdrawPos) :
    S.slots.nonDup (withdrawVaultIndex hLen pos) = true := by
  apply S.full
  cases pos
  all_goals
    simp only [withdrawVaultIndex]
    omega

private theorem withdrawVault_route_mem {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : Prefix n c wm sg ix progId) (hn : 11 ≤ n)
    (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) {st : SvmState}
    (hMem : st.mem = (vEntry S sp).mem) :
    PercolatorVault.dispatch ACC_MEM_LO st =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st := by
  have hv0 : ValidSerializedInput (vEntry S sp) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    Contract.stack_input sp S.slots.validInput
  have hv : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := vEntry S sp) hMem hv0
  have h11 : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hLenEq : UInt64.ofNat S.slots.specs.length = UInt64.ofNat wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
  have hCode : CheckedDispatch.OpcodeInput 3 ACC_MEM_LO st := by
    obtain ⟨n0, a0, slice, pidPtr, hP, hL, hB⟩ := StrictInput.opcode S.bounds tag (by decide) progId sp
    have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
    exact ⟨n0, a0, slice, pidPtr, hInj.1 ▸ hv.parseIxOnly_valid, hL,
      (show st.readU8 slice.ptr = (vEntry S sp).readU8 slice.ptr from congrFun hMem slice.ptr).trans hB⟩
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 11) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h11))
  have nc (j : Nat) (hj : j < 10) : AccountView.nextCursor (S.slots.slotPtr j) st = .ok (S.slots.slotPtr (j + 1)) st :=
    hv.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h11)
  have nd (j : Nat) (hj : j < 11) : PercolatorVault.requireNonDup (S.slots.slotPtr j) st = .ok () st :=
    hv.requireNonDup_at (k := j) (Nat.lt_of_lt_of_le hj h11)
      (S.slots.hNonDup ⟨j, Nat.lt_of_lt_of_le hj hLen⟩
        (S.full ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ (Nat.lt_of_lt_of_le hj hn)))
      PErr.aliasedAccounts
  refine Eq.trans (show _ = handleWithdrawVault ACC_MEM_LO st from dispatch_eq_of_opcode hCode) ?_
  unfold handleWithdrawVault
  refine (bind_ok hv.parseIxOnly_valid).trans ?_
  dsimp only
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 10 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 11 refine (bind_ok (nd _ (by decide))).trans ?_
  rw [hLenEq]
  apply congrArg (fun cur => (withdrawAction (UInt64.ofNat wm.length)).run
    (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10)) cur st)
  congr 1
  funext pos
  cases pos
  all_goals rfl

/-- Routing opcode-3 `PercolatorVault.dispatch` directly into `(withdrawAction n).run (withdrawClock ...)`. -/
theorem withdrawVault_route {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) :
    PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp) =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) (vEntry S sp) :=
  withdrawVault_route_mem S (Nat.le_refl 11) hLen tag sp rfl

/-- Post-CPI `pvRequireExitGate` discharge from exact post-call `vaultPfl` word readbacks
    (`capital = freeCap - pay`, `totalLockedMm = lockedMm`, `totalIm = preIm`) and pre-state bounds. -/
theorem pvRequireExitGate_of_post_pfl {pflData payout freeCap lockedMm preIm : UInt64} {post : SvmState}
    (hCap : post.readU64 (pflData + PflOff.capital) = freeCap - payout)
    (hLk : post.readU64 (pflData + PflOff.totalLockedMm) = lockedMm)
    (hIm : post.readU64 (pflData + PflOff.totalIm) = preIm)
    (hFit : freeCap.toNat + lockedMm.toNat < 2 ^ 64)
    (hLe : payout ≤ freeCap)
    (hGate : preIm = 0 ∨ preIm ≤ (freeCap - payout + lockedMm) / 5) :
    pvRequireExitGate pflData payout post = .ok () post := by
  unfold pvRequireExitGate
  have hpay : payout.toNat ≤ freeCap.toNat := UInt64.le_iff_toNat_le.mp hLe
  have hFit' : (freeCap - payout).toNat + lockedMm.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    omega
  have hcond : (payout == 0 || preIm == 0 || preIm <= (freeCap - payout + lockedMm) / 5) = true := by
    cases hGate with
    | inl h0 =>
      exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr h0))))
    | inr h1 => exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true h1))
  iterate 3 refine (bind_ok_iff ..).mpr ⟨_, post, rfl, ?_⟩
  rw [hCap, hLk, hIm]
  refine (bind_ok_iff ..).mpr ⟨_, post, (checkedAdd64_ok_iff ..).mpr ⟨hFit', rfl, MathAuto.toNat_add_eq hFit', rfl⟩, ?_⟩
  exact require_succeeds _ _ _ hcond

/-- Post-CPI `pvRequireExitGate` discharge directly from `coreCollatContract` post-state readbacks
    on `vaultPfl`, bridging `PromiseCoreDebitFwd.coreCollatContract_apply_effects` into
    `pvRequireExitGate_of_post_pfl`. -/
theorem collat_post_pfl_exit_gate
    {dex pfl mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    {pflData : Ptr} {post : SvmState}
    (hSzDex : (db dex).data.size = Dex.size.toNat)
    (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl)
    (hRead : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      post.readU64 (pflData + off) =
        byteArrayReadU64 ((coreCollatContract dex pfl mint vault dst db amt).apply db pfl).data
          off.toNat)
    (hFit : (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat).toNat +
      (byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat).toNat < 2 ^ 64)
    (hLe : amt ≤ byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat)
    (hGate : byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat = 0 ∨
      byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat ≤
        (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt +
          byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat) / 5) :
    pvRequireExitGate pflData amt post = .ok () post := by
  obtain ⟨_, _, hCapEff, hLkEff, hImEff, _, _, _⟩ :=
    PromiseCoreDebitFwd.coreCollatContract_apply_effects hSzDex hSzPfl hSzV hSzDst hDP hVD hV0 hV1 hD0 hD1
  refine pvRequireExitGate_of_post_pfl ?_ ?_ ?_ hFit hLe hGate
  · exact (hRead PflOff.capital (by decide)).trans hCapEff
  · exact (hRead PflOff.totalLockedMm (by decide)).trans hLkEff
  · exact (hRead PflOff.totalIm (by decide)).trans hImEff

/-- Internal helper: validated partial zero-payout `WithdrawVault` given an explicit `withdrawClock`
    execution witness. Public entrypoints (`withdrawVault_zero_verified` / `_checked`) discharge
    `time` directly from pre-state `VaultClockReady`. -/
private theorem withdrawVault_zero_verified_of_time {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {sp : UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot).Validates (fun _ _ => False)
      ⟨progId, wm, sg⟩ c (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let act := withdrawAction (UInt64.ofNat wm.length)
  let args := Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)
  refine act.verify_local (withdrawVault_safe _) (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen)
    (withdrawVault_required S (Nat.le_refl 11) hLen) sp c.slot time (withdrawVault_route S hLen tag sp) ?_
  intro v res fs₁ fs₂ ok
  obtain ⟨hNe0, hPay0⟩ := partialZero v res fs₁ fs₂ ok
  obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp ok
  obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := withdrawVault_safe (UInt64.ofNat wm.length) args c.slot v res fs₁ fs₂ ok
  have hCapFit : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64 := by
    dsimp only [act, withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
    obtain ⟨_, _, _, _, _, _, _, _, hAdd, _⟩ := hComp
    by_cases hLt : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64
    · exact hLt
    · simp [Query.Scalar.add, hLt] at hAdd
  have hFacts5 := S.facts 5 (by omega) (by decide)
  have hHv := S.slots.validInput
  have hLenS : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hDL (j : Nat) (hj : j < 11) :
      (S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨j, by omega⟩).data.size := by
    have hdl := (S.slots.slot_info (S.full ⟨j, by omega⟩ hj)).2.2.2.2.2.2.1
    rw [hdl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem (by omega)))
  have hB5 := slot_bounds hHv (show 5 < S.slots.specs.length by omega)
    (S.slots.hNonDup ⟨5, by omega⟩ (S.full ⟨5, by omega⟩ (by simp)))
  have hSep (j : Nat) (hj : j < 5) :
      (S.slots.dataPtr j).toNat + (S.slots.acct ⟨j, by omega⟩).data.size ≤ (S.slots.slotPtr 5).toNat := by
    have hBj := slot_bounds hHv (show j < S.slots.specs.length by omega)
      (S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ (show j < 11 by omega)))
    have hMono := accOffsetNat_mono (accs := S.slots.specs) (show j + 1 ≤ 5 by omega) (by omega)
    rw [accOffsetNat_succ (show j < S.slots.specs.length by omega)] at hMono
    have hPj := hHv.accPtr_toNat (k := j) (by omega)
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    have hdlj := hDL j (by omega)
    have hB1 := hBj.1.2
    have hB2 := hBj.2
    simp only [TxSlotBundle.dataPtr, AccountView.dataPtr, TxSlotBundle.slotPtr, ABI.accDataOffset] at hdlj ⊢
    have hDj : (accPtr ACC_MEM_LO S.slots.specs j + 88).toNat = (accPtr ACC_MEM_LO S.slots.specs j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hSep05 := hSep 0 (by decide)
  have hSep15 := hSep 1 (by decide)
  have hB5lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5).toNat := by
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    simp only [TxSlotBundle.slotPtr]
    omega
  have hB5hi : (S.slots.slotPtr 5).toNat + (88 + (S.slots.acct ⟨5, by omega⟩).data.size) < 2 ^ 64 := by
    have hdl5 := hDL 5 (by decide)
    have hhi := hB5.1.2
    simp only [TxSlotBundle.slotPtr] at hdl5 ⊢
    omega
  let mid := act.midState S.slots (withdrawVaultIndex hLen) w fs₁ fs₂
  have fr1 := (writeWords_frame (base := S.slots.dataPtr 0)
    (sz := (S.slots.acct ⟨0, by omega⟩).data.size) (t := w) (by omega) hFit₁).2
  have fr2 := (writeWords_frame (base := S.slots.dataPtr 1)
    (sz := (S.slots.acct ⟨1, by omega⟩).data.size)
    (t := Contract.writeWords (S.slots.dataPtr 0) w fs₁) (by omega) hFit₂).2
  have hD5 : (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have midMem5 (z : Ptr) (hz : (S.slots.dataPtr 5).toNat ≤ z.toNat) :
      mid.mem z = S.slots.sPre.mem z :=
    (memStackOr_eq fr2 (by omega) (by omega)).trans
      ((memStackOr_eq fr1 (by omega) (by omega)).trans (memStackOr_eq time.mem (by omega) id))
  dsimp only [act] at hRead
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, szF, _, hReadEq⟩ := hRead
  have hPflSz : PflOff.size.toNat ≤ (S.slots.acct ⟨5, by omega⟩).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szF.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have h5Hi : (S.slots.dataPtr 5).toNat + PflOff.size.toNat < 2 ^ 64 := by omega
  have hPflWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      mid.readU64 (S.slots.dataPtr 5 + off) =
        byteArrayReadU64 (S.slots.acct ⟨5, by omega⟩).data off.toNat := by
    have ha : (S.slots.dataPtr 5 + off).toNat = (S.slots.dataPtr 5).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_mem_agree (by omega) fun z hz => midMem5 z (Nat.le_trans (by omega) hz.1)).trans
      (hFacts5.readU64 off (Nat.le_trans ho hPflSz))
  have hCapEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.capital) = v.freeCap := by
    cases hReadEq
    exact hPflWord PflOff.capital (by decide)
  have hLkEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm) = v.lockedMm := by
    cases hReadEq
    exact hPflWord PflOff.totalLockedMm (by decide)
  refine ⟨mid, ?_, rfl⟩
  dsimp only [act, withdrawAction, withdrawAfter]
  rw [beq_false_of_ne hNe0, hPay0]
  simp only [Bool.false_eq_true, show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte]
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  change (checkedAdd64 (mid.readU64 (S.slots.dataPtr 5 + PflOff.capital))
      (mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm)) >>= _) mid = .ok () mid
  rw [hCapEq, hLkEq]
  exact (bind_ok (fwd_checkedAdd64 _ _ _ hCapFit).run).trans (require_succeeds _ _ _ rfl)

end WithdrawVaultContract

section WithdrawVaultCpi

/-- PDA signing relation for the 2-level vault withdrawal CPI chain (`PercolatorVault -> Core -> SPL`). -/
def vaultWithdrawPda (pid core auth dexVault : Pubkey) : Pubkey → Pubkey → Prop :=
  fun prog signer => (prog = pid ∧ signer = auth) ∨ (prog = core ∧ signer = dexVault)

/-- Account metas forwarded by `PercolatorVault` Op 3 to `Core.dispatch` (`Op 7`), including
    optional readonly trailing markets for open portfolios. -/
def coreCollatMetas (dex pfl auth dest mint dexVault token : Pubkey) (trail : List Pubkey) :
    List TxAccMeta :=
  [⟨dex, true⟩, ⟨pfl, true⟩, ⟨auth, false⟩, ⟨dest, true⟩, ⟨mint, false⟩, ⟨dexVault, true⟩,
   ⟨token, false⟩] ++ trail.map (⟨·, false⟩)

/-- Core CPI scope invoked by `PercolatorVault` with `auth` (`vaultAuthPda`) signed via PDA seeds. -/
def coreCollatScope (core dex pfl auth dest mint dexVault token : Pubkey) (trail : List Pubkey) :
    Scope :=
  ⟨core, coreCollatMetas dex pfl auth dest mint dexVault token trail, [auth]⟩

/-- Caller-to-callee CPI forwarding route for `PercolatorVault` Op 3 (`7 + m` forwarded accounts
    from `11 + m` non-duplicate caller prefix slots). -/
def vaultRoute (m : Nat) (j : Fin (7 + m)) : Fin (11 + m) × UInt8 × UInt8 :=
  if h : j.val < 7 then
    match j.val with
    | 0 => (⟨4, by omega⟩, 1, 0)
    | 1 => (⟨5, by omega⟩, 1, 0)
    | 2 => (⟨6, by omega⟩, 0, 1)
    | 3 => (⟨3, by omega⟩, 1, 0)
    | 4 => (⟨7, by omega⟩, 0, 0)
    | 5 => (⟨8, by omega⟩, 1, 0)
    | _ => (⟨9, by omega⟩, 0, 0)
  else
    (⟨11 + (j.val - 7), by omega⟩, 0, 0)

private theorem vaultRoute_lt7_cases (j : Nat) (h : j < 7) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega

private theorem vaultRoute_inj (m : Nat) : Function.Injective fun j : Fin (7 + m) => (vaultRoute m j).1 := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold vaultRoute at hv
  by_cases ha : a.val < 7
  · by_cases hb : b.val < 7
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases a.val ha with h0 | h0 | h0 | h0 | h0 | h0 | h0
      all_goals rcases vaultRoute_lt7_cases b.val hb with h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals simp only [h0, h1] at hv
      all_goals first | exact Fin.ext (by omega) | cases hv
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases a.val ha with h0 | h0 | h0 | h0 | h0 | h0 | h0
      all_goals simp only [h0] at hv
      all_goals omega
  · by_cases hb : b.val < 7
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases b.val hb with h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals simp only [h1] at hv
      all_goals omega
    · simp only [ha, hb, ↓reduceDIte] at hv
      exact Fin.ext (by omega)

/-- Exact pro-rata capped payout computed by `PercolatorVault` Op 3 (`WithdrawVault`) from pre-state
    chain accounts (matching `withdrawComputeSpec` for both instant and delayed vaults). -/
def vaultWithdrawPayout (c : Chain) (vault receipt pfl : Pubkey) (ix : ByteArray) : UInt64 :=
  let burnSh := ixReq ix
  let totSh := (vaultOf c vault).totalShares
  let delay := (vaultOf c vault).delay
  let curSh := (recOf c receipt).shares
  let pendSh := (recOf c receipt).pending
  let exitCap := (recOf c receipt).exitCap
  let cap := (pflOf c pfl).capital + (pflOf c pfl).totalLockedMm
  let live := proRata burnSh cap totSh
  let needCap := pvNeedCap delay curSh burnSh pendSh
  let usedCap := proRata (if needCap != 0 then burnSh else 0) exitCap (if needCap != 0 then pendSh else 1)
  if delay > 0 then (if live ≤ usedCap then live else usedCap) else live

/-- Trailing market keys for the `m` readonly market accounts at caller slots `11 .. 11 + m - 1`. -/
def vaultTrailKeys {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length) : List Pubkey :=
  List.ofFn fun k : Fin m => (wm[11 + k.val]'(by omega)).key

/-- Local vault + receipt share-burn contract for `WithdrawVault`. -/
def vaultWithdrawLocal (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Contract :=
  (withdrawAction (UInt64.ofNat wm.length)).localModel
    (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot

/-- Full two-level withdrawal contract (`local vault/receipt burn` followed by `Core Op 7 -> SPL Token`). -/
def vaultWithdrawFull (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) {m : Nat} (hLenM : 11 + m ≤ wm.length) (pay : UInt64) : Contract :=
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let loc := vaultWithdrawLocal c wm sg ix pid hLen
  let midDb := loc.apply c.acctOrEmpty
  .seq loc (.invoke (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
    (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key midDb pay))

/-- Extract an `(11 + m)`-slot `TxSlotBundle` from `StrictInput.Prefix (11 + m)`. -/
def bundleM {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) :
    TxSlotBundle c wm sg ix pid (11 + m) :=
  ⟨S.bounds, hLenM, fun _ => true, fun k _ =>
    of_decide_eq_true (S.full ⟨k.val, Nat.lt_of_lt_of_le k.isLt hLenM⟩ k.isLt)⟩

/-- Core Op 7 (`checkAllLegsFreshLoop`) freshness predicate pinned to the actual marshalled callee
    state for `wm[5]` (`pfl`) and its `m` trailing market accounts `wm[11 .. 11 + m)` at `c.slot`
    under Core program `wm[10]`, covering both idle (`collatFresh_of_idle`) and open
    (`collatFresh_of_open`, witnessed non-vacuously by `collatFresh_open_witness`) portfolios. -/
def CollatFreshFor (c : Chain) (wm : List TxAccMeta) (m : Nat) (hLenM : 11 + m ≤ wm.length) : Prop :=
  ∀ (cs : SvmState) (vs : List SerializedAccSpec),
    ValidSerializedInput cs ACC_MEM_LO vs 9 →
    cs.slot = c.slot →
    (hLen : vs.length = 7 + m) →
    (∀ j (hj : j < 7 + m), (vs[j]'(hLen ▸ hj)).isDup = false) →
    readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key →
    AccountImage cs (accPtr ACC_MEM_LO vs 1) (c.acctOrEmpty (wm[5]'(by omega)).key) →
    (∀ k : Fin m,
      accKey cs (accPtr ACC_MEM_LO vs (7 + k.val)) = (wm[11 + k.val]'(by omega)).key ∧
      AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val))
        (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key)) →
    ∀ st : SvmState, MemStackOr cs st (fun _ => False) →
      st.readU64 (st.stackSp + FreshCtx.progIdOff) = afterAccsPtr ACC_MEM_LO vs + 8 + 9 →
      st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
        (if UInt64.ofNat (vs.length - 7) > 0 then accPtr ACC_MEM_LO vs 7 else 0) →
      st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (vs.length - 7) →
      checkAllLegsFreshLoop (dataPtr (accPtr ACC_MEM_LO vs 1)) st.stackSp cs.slot 0 true st = .ok () st

/-- Pure pre-state chain freshness for an active nonflat leg of `pfl` against a trailing Core
    market account `wm[11 + k]` (`k < m`) at `c.slot`. -/
def OpenCoreLegFresh (c : Chain) (wm : List TxAccMeta) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (L : Leg) : Prop :=
  let a := c.acctOrEmpty L.market
  let M := Market.readBytes a.data
  L.lastRefreshSlot = c.slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm ∧
  (∃ k : Fin m, (wm[11 + k.val]'(by omega)).key = L.market) ∧
  a.owner = (wm[10]'(by omega)).key ∧ a.data.size = Market.size.toNat ∧
  M.magic = MAGIC_MARKET ∧ L.entryK = Percolator.Core.Kernels.Specs.kSideOf M L.side ∧
  (M.lastOracleSlot = c.slot → L.postOracle = 1) ∧
  MarginReady L M ∧
  ((effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
   marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
     adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64 ∧
   L.cachedIm.toNat = newMarginNat L M M.imBps)

private theorem mulDiv64Ceil_ok_pure {a b d : UInt64} (hd : d ≠ 0)
    (hFit : (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64) (s : SvmState) :
    ∃ q, LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  let sHi : SvmState := { s with stackSp := STACK_MEM_HI }
  have hHiSp : 8 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨q, s', hRun, hQ, _, _⟩ := LeanSVM.Math.mulDiv64Ceil_succeeds a b d sHi hd hFit hHiSp
  have hIndep (st₁ st₂ : SvmState) (q0 : UInt64) (t : SvmState)
      (h : LeanSVM.Math.mulDiv64Ceil a b d st₁ = .ok q0 t) :
      LeanSVM.Math.mulDiv64Ceil a b d st₂ = .ok q0 st₂ := by
    unfold LeanSVM.Math.mulDiv64Ceil at h ⊢
    by_cases hD : (d != 0) = true
    · rw [bind_ok (require_succeeds _ _ st₁ hD)] at h
      rw [bind_ok (require_succeeds _ _ st₂ hD)]
      by_cases hZ : (a == 0 || b == 0) = true
      · simp only [hZ, ↓reduceIte] at h ⊢
        cases h
        rfl
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hMd : LeanSVM.Math.mulDiv64 a b d st₁ with
        | err _ _ =>
          simp only [Bind.bind, SolanaM.bind, hMd] at h
          cases h
        | ok q1 t1 =>
          obtain ⟨hDp, hQ1, rfl⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMd
          have hMd2 : LeanSVM.Math.mulDiv64 a b d st₂ = .ok q1 st₂ :=
            (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hDp, hQ1, rfl⟩
          rw [bind_ok hMd] at h
          rw [bind_ok hMd2]
          by_cases hF : (a ||| b) ≤ 0xFFFFFFFF
          · simp only [hF, ↓reduceIte] at h ⊢
            by_cases hR : ((a * b) % d == 0) = true
            · simp only [hR, ↓reduceIte] at h ⊢
              cases h
              rfl
            · simp only [hR, Bool.false_eq_true, ↓reduceIte] at h ⊢
              obtain ⟨hAdd, hEq, hNat, _⟩ := (checkedAdd64_ok_iff ..).mp h
              exact (checkedAdd64_ok_iff ..).mpr ⟨hAdd, hEq, hNat, rfl⟩
          · simp only [hF, ↓reduceIte] at h ⊢
            by_cases hR : (q1 * d == a * b) = true
            · simp only [hR, ↓reduceIte] at h ⊢
              cases h
              rfl
            · simp only [hR, Bool.false_eq_true, ↓reduceIte] at h ⊢
              obtain ⟨hAdd, hEq, hNat, _⟩ := (checkedAdd64_ok_iff ..).mp h
              exact (checkedAdd64_ok_iff ..).mpr ⟨hAdd, hEq, hNat, rfl⟩
    · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hD, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  exact ⟨q, hIndep sHi s q s' hRun, hQ⟩

private theorem effQtyCeil_ok_pure {L : Leg} {M : Market} (hSide : L.side ≠ SIDE_FLAT) (s : SvmState) :
    ∃ e, effQtyCeil L.rawBasis (oiOf L M) (rawOf L M) s = .ok e s ∧ e.toNat = effNat L M := by
  unfold effQtyCeil effNat
  change ∃ e : UInt64, (if rawOf L M == 0 then SolanaM.pure 0
      else if oiOf L M ≥ rawOf L M then SolanaM.pure L.rawBasis
      else LeanSVM.Math.mulDiv64Ceil L.rawBasis (oiOf L M) (rawOf L M)) s = SvmStep.ok e s ∧
    e.toNat = if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0
      else if (rawOf L M) = 0 then 0
      else if (rawOf L M) ≤ (oiOf L M) then L.rawBasis.toNat
      else (L.rawBasis.toNat * (oiOf L M).toNat + (rawOf L M).toNat - 1) / (rawOf L M).toNat
  by_cases hR0 : (rawOf L M == 0) = true
  · have hEq0 : rawOf L M = 0 := beq_iff_eq.mp hR0
    refine ⟨0, by simp [hR0, SolanaM.pure], ?_⟩
    by_cases hB : L.rawBasis = 0
    · simp [hB]
    · simp [hSide, hB, hEq0]
  · have hRNe : rawOf L M ≠ 0 := fun h => hR0 (beq_iff_eq.mpr h)
    by_cases hGe : oiOf L M ≥ rawOf L M
    · refine ⟨L.rawBasis, by simp [hR0, hGe, SolanaM.pure], ?_⟩
      by_cases hB : L.rawBasis = 0
      · simp [hB]
      · simp [hSide, hB, hRNe, hGe]
    · have hLtN : (oiOf L M).toNat < (rawOf L M).toNat := Nat.lt_of_not_ge fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
      have hFit : (L.rawBasis.toNat * (oiOf L M).toNat + (rawOf L M).toNat - 1) / (rawOf L M).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (UInt64ArithAuto.mulDivCeil_le_left (Nat.le_of_lt hLtN)) L.rawBasis.toNat_lt
      obtain ⟨e, hRun, hE⟩ := mulDiv64Ceil_ok_pure hRNe hFit s
      refine ⟨e, by simp [hR0, hGe, hRun], ?_⟩
      by_cases hB : L.rawBasis = 0
      · have hB0 : L.rawBasis.toNat = 0 := congrArg UInt64.toNat hB
        simp only [hB, or_true, ↓reduceIte]
        rw [hE, hB0, Nat.zero_mul, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      · have hNotLe : ¬ (rawOf L M ≤ oiOf L M) := hGe
        simp [hSide, hB, hRNe, hNotLe, hE]

private theorem computeMarginWithAdlFloor_ok_pure {eff oi raw mark bps floor : UInt64}
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h2 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64)
    (s : SvmState) :
    ∃ r, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s ∧
      r.toNat = (if eff.toNat = 0 then 0 else
        max floor.toNat (marginReqNat eff.toNat mark.toNat bps.toNat +
          adlDustNat eff.toNat oi.toNat raw.toNat)) := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · have hZ : eff.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp he)
    exact ⟨0, by simp [he], by simp [hZ]⟩
  · have hNz : eff.toNat ≠ 0 := fun h => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q1, hQ1Run, hQ1⟩ := mulDiv64Ceil_ok_pure (a := eff) (b := mark) (d := POS_SCALE) (by decide) h1 s
    have hReqFit : (q1.toNat * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat < 2 ^ 64 := by
      have hReqEq : (q1.toNat * bps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat =
          marginReqNat eff.toNat mark.toNat bps.toNat := by
        unfold marginReqNat
        simp only [hNz, ↓reduceIte, hQ1]
        rfl
      omega
    obtain ⟨r0, hR0Run, hR0⟩ := mulDiv64Ceil_ok_pure (a := q1) (b := bps) (d := BPS_DEN) (by decide) hReqFit s
    have hR0Eq : r0.toNat = marginReqNat eff.toNat mark.toNat bps.toNat := by
      unfold marginReqNat
      simp only [hNz, ↓reduceIte, hQ1] at hR0 ⊢
      exact hR0
    have hDustEq : (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat :=
      Percolator.Core.Kernels.Specs.adlDustMargin_toNat eff oi raw
    have hAddFit : r0.toNat + (adlDustMargin eff oi raw).toNat < 2 ^ 64 := by omega
    have hAddRun : checkedAdd64 r0 (adlDustMargin eff oi raw) s = .ok (r0 + adlDustMargin eff oi raw) s :=
      (checkedAdd64_ok_iff ..).mpr ⟨hAddFit, rfl, u64_add_toNat_noWrap hAddFit, rfl⟩
    let r := r0 + adlDustMargin eff oi raw
    refine ⟨if r < floor then floor else r, ?_, ?_⟩
    · unfold computeMarginReq
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact (bind_ok ((bind_ok hQ1Run).trans hR0Run)).trans ((bind_ok hAddRun).trans rfl)
    · have hRNat : r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat +
          adlDustNat eff.toNat oi.toNat raw.toNat :=
        (u64_add_toNat_noWrap hAddFit).trans (by omega)
      simp only [hNz, ↓reduceIte]
      split
      · rename_i hLt
        have hLtN : r.toNat < floor.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        omega
      · rename_i hGe
        have hGeN : floor.toNat ≤ r.toNat := Nat.le_of_not_lt fun h => hGe (UInt64.lt_iff_toNat_lt.mpr h)
        omega

private theorem verifyLegFresh_ok {pflData lp mkt progId curSlot : UInt64} {st : SvmState}
    {L : Leg} {M : Market} (hL : Leg.read st lp = L) (hM : Market.read st (dataPtr mkt) = M)
    (hOwn : readPubkey st (ownerPtr mkt) = readPubkey st progId)
    (hLen : st.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hSide : L.side ≠ SIDE_FLAT) (hBk : L.bankruptMark = 0)
    (hMag : M.magic = MAGIC_MARKET) (hEntry : L.entryK = Percolator.Core.Kernels.Specs.kSideOf M L.side)
    (hPostOr : M.lastOracleSlot = curSlot → L.postOracle = 1)
    (hMmReady : MarginReady L M)
    (hImReady : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
        adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64 ∧
      L.cachedIm.toNat = newMarginNat L M M.imBps) :
    verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true st = .ok () st := by
  obtain ⟨e, hEffRun, hEffNat⟩ := effQtyCeil_ok_pure (L := L) (M := M) hSide st
  obtain ⟨rMm, hMmRun, hMmNat⟩ := computeMarginWithAdlFloor_ok_pure
    (eff := e) (oi := oiOf L M) (raw := rawOf L M) (mark := M.markPrice) (bps := M.mmBps) (floor := M.minMm)
    (by
      rw [hEffNat]
      exact hMmReady.1)
    (by
      rw [hEffNat]
      exact hMmReady.2.1) st
  obtain ⟨rIm, hImRun, hImNat⟩ := computeMarginWithAdlFloor_ok_pure
    (eff := e) (oi := oiOf L M) (raw := rawOf L M) (mark := M.markPrice) (bps := M.imBps) (floor := M.minMm)
    (by
      rw [hEffNat]
      exact hImReady.1)
    (by
      rw [hEffNat]
      exact hImReady.2.1) st
  have hMmEq : L.cachedMm = if L.rawBasis > 0 && rMm < M.minMm then M.minMm else rMm := by
    apply UInt64.toNat_inj.mp
    exact hMmReady.2.2.trans (newMargin_toNat hEffNat hMmNat (by simp [hSide])).symm
  have hImEq : L.cachedIm = if L.rawBasis > 0 && rIm < M.minMm then M.minMm else rIm := by
    apply UInt64.toNat_inj.mp
    exact hImReady.2.2.trans (newMargin_toNat hEffNat hImNat (by simp [hSide])).symm
  have hSideSt : st.readU8 (lp + Leg.sideOff) = L.side := by
    change (Leg.read st lp).side = L.side
    rw [hL]
  have hBkSt : st.readU8 (lp + Leg.bankruptMarkOff) = 0 := by
    change (Leg.read st lp).bankruptMark = 0
    rw [hL, hBk]
  have hMagSt : st.readU32 (dataPtr mkt + Market.magicOff) = MAGIC_MARKET := by
    change (Market.read st (dataPtr mkt)).magic = MAGIC_MARKET
    rw [hM]
    exact hMag
  have hPick (x y : UInt64) :
      st.readU64 (dataPtr mkt + if st.readU8 (lp + Leg.sideOff) == SIDE_LONG then x else y) =
      if L.side == SIDE_LONG then st.readU64 (dataPtr mkt + x) else st.readU64 (dataPtr mkt + y) := by
    rw [hSideSt]
    split
    · rfl
    · rfl
  have hKSideSt : st.readU64 (dataPtr mkt +
      if st.readU8 (lp + Leg.sideOff) == SIDE_LONG then Market.kLongOff else Market.kShortOff) =
      Percolator.Core.Kernels.Specs.kSideOf M L.side := by
    rw [hPick]
    change (if L.side == SIDE_LONG then (Market.read st _).kLong else (Market.read st _).kShort) = _
    rw [hM]
    rfl
  have hEntrySt : st.readU64 (lp + Leg.entryKOff) = Percolator.Core.Kernels.Specs.kSideOf M L.side := by
    change (Leg.read st lp).entryK = _
    rw [hL]
    exact hEntry
  have hOrCond : (M.lastOracleSlot != curSlot || L.postOracle == 1) = true := by
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact (Classical.em _).elim (fun h => Or.inr (hPostOr h)) Or.inl
  have hLastOrSt : st.readU64 (dataPtr mkt + Market.lastOracleSlotOff) = M.lastOracleSlot := by
    change (Market.read st _).lastOracleSlot = M.lastOracleSlot
    rw [hM]
  have hPostOrSt : st.readU8 (lp + Leg.postOracleOff) = L.postOracle := by
    change (Leg.read st lp).postOracle = L.postOracle
    rw [hL]
  have hRawBSt : st.readU64 (lp + Leg.rawBasisOff) = L.rawBasis := by
    change (Leg.read st lp).rawBasis = L.rawBasis
    rw [hL]
  have hOiSt : st.readU64 (dataPtr mkt +
      if st.readU8 (lp + Leg.sideOff) == SIDE_LONG then Market.oiLongOff else Market.oiShortOff) =
      oiOf L M := by
    rw [hPick]
    change (if L.side == SIDE_LONG then (Market.read st _).oiLong else (Market.read st _).oiShort) = _
    rw [hM]
    simp only [oiOf, beq_iff_eq]
  have hRawSSt : st.readU64 (dataPtr mkt +
      if st.readU8 (lp + Leg.sideOff) == SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      rawOf L M := by
    rw [hPick]
    change (if L.side == SIDE_LONG then (Market.read st _).rawBasisLong else (Market.read st _).rawBasisShort) = _
    rw [hM]
    simp only [rawOf, beq_iff_eq]
  have hMarkSt : st.readU64 (dataPtr mkt + Market.markPriceOff) = M.markPrice := by
    change (Market.read st _).markPrice = M.markPrice
    rw [hM]
  have hMmBpsSt : st.readU64 (dataPtr mkt + Market.mmBpsOff) = M.mmBps := by
    change (Market.read st _).mmBps = M.mmBps
    rw [hM]
  have hMinMmSt : st.readU64 (dataPtr mkt + Market.minMmOff) = M.minMm := by
    change (Market.read st _).minMm = M.minMm
    rw [hM]
  have hImBpsSt : st.readU64 (dataPtr mkt + Market.imBpsOff) = M.imBps := by
    change (Market.read st _).imBps = M.imBps
    rw [hM]
  have hCmmSt : st.readU64 (lp + Leg.cachedMmOff) = L.cachedMm := by
    change (Leg.read st lp).cachedMm = L.cachedMm
    rw [hL]
  have hCimSt : st.readU64 (lp + Leg.cachedImOff) = L.cachedIm := by
    change (Leg.read st lp).cachedIm = L.cachedIm
    rw [hL]
  unfold verifyLegFreshAgainstMkt
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hOwn).run).trans ?_
  refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen))).trans ?_
  refine (bind_ok (rfl : Market.get_magic _ st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMagSt))).trans ?_
  refine (bind_ok (rfl : Leg.get_side lp st = _)).trans ?_
  refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
  refine (bind_ok (rfl : Leg.get_entryK lp st = _)).trans ?_
  refine (bind_ok (rfl : Leg.get_bankruptMark lp st = _)).trans ?_
  simp only [hBkSt, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr (hEntrySt.trans hKSideSt.symm)))).trans ?_
  refine (bind_ok (rfl : Market.get_lastOracleSlot _ st = _)).trans ?_
  rw [hLastOrSt]
  have hOrStep : (do
      SolanaM.require (M.lastOracleSlot != curSlot ||
        (← Leg.get_postOracle lp) == 1) PErr.stalePortfolioLeg) st = .ok () st := by
    change (Leg.get_postOracle lp >>= fun po =>
      SolanaM.require (M.lastOracleSlot != curSlot || po == 1) PErr.stalePortfolioLeg) st = .ok () st
    refine (bind_ok (rfl : Leg.get_postOracle lp st = _)).trans ?_
    rw [hPostOrSt]
    exact require_succeeds _ _ _ hOrCond
  refine (bind_ok hOrStep).trans ?_
  refine (bind_ok (rfl : Leg.get_rawBasis lp st = _)).trans ?_
  refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
  refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
  refine (bind_ok (rfl : Market.get_markPrice _ st = _)).trans ?_
  refine (bind_ok (rfl : Market.get_mmBps _ st = _)).trans ?_
  refine (bind_ok (rfl : Market.get_minMm _ st = _)).trans ?_
  refine (bind_ok (rfl : Market.get_imBps _ st = _)).trans ?_
  rw [hRawBSt, hOiSt, hRawSSt, hMarkSt, hMmBpsSt, hMinMmSt, hImBpsSt]
  refine (bind_ok hEffRun).trans ?_
  refine (bind_ok hMmRun).trans ?_
  refine (bind_ok (rfl : Leg.get_cachedMm lp st = _)).trans ?_
  rw [hCmmSt]
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMmEq))).trans ?_
  refine (bind_ok hImRun).trans ?_
  refine (bind_ok (rfl : Leg.get_cachedIm lp st = _)).trans ?_
  rw [hCimSt]
  exact require_succeeds _ _ _ (beq_iff_eq.mpr hImEq)

private theorem leg_read_of_image {c : Chain} {wm : List TxAccMeta} {m : Nat} {cs st : SvmState}
    {vs : List SerializedAccSpec} (hLenM : 11 + m ≤ wm.length)
    (hSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hVal : ValidSerializedInput cs ACC_MEM_LO vs 9) (hLen : vs.length = 7 + m)
    (hNd1 : (vs[1]'(by omega)).isDup = false)
    (hImgPfl : AccountImage cs (accPtr ACC_MEM_LO vs 1) (c.acctOrEmpty (wm[5]'(by omega)).key))
    (hFrame : MemStackOr cs st (fun _ => False))
    (idx : UInt64) (hj8 : idx.toNat < 8) :
    Leg.read st (legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) idx) =
      legOf (c.acctOrEmpty (wm[5]'(by omega)).key) idx.toNat := by
  have hRegPfl := record hVal (hLen ▸ (by omega : 1 < 7 + m)) hNd1
    (UInt64.le_of_eq (hImgPfl.length hSz).symm)
  have hPflData := hImgPfl.data hSz
  have hSpan : SpanValid (legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) idx) Leg.size :=
    portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hRegPfl.span) hj8
  rw [Leg.read_eq_of_memStackOr hSpan hFrame (fun _ _ h => h)]
  have hBaseOff : (PortfolioHeader.size + idx * Leg.size).toNat + Leg.size.toNat ≤ PflOff.size.toNat := by
    have hF := (by decide : ∀ k : Fin 8,
      (PortfolioHeader.size + UInt64.ofNat k.val * Leg.size).toNat + Leg.size.toNat ≤ PflOff.size.toNat)
      ⟨idx.toNat, hj8⟩
    simpa only [UInt64.ofNat_toNat] using hF
  have hBaseVal : (PortfolioHeader.size + idx * Leg.size).toNat = portfolioLayout.slotOffNat idx.toNat := by
    have hF := (by decide : ∀ k : Fin 8,
      (PortfolioHeader.size + UInt64.ofNat k.val * Leg.size).toNat = portfolioLayout.slotOffNat k.val)
      ⟨idx.toNat, hj8⟩
    simpa only [UInt64.ofNat_toNat] using hF
  have hPtrEq : legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) idx =
      dataPtr (accPtr ACC_MEM_LO vs 1) + (PortfolioHeader.size + idx * Leg.size) := by
    simp only [legPtrAt, slotAddr, u64_add_assoc]
  exact (((svm_codec Leg) : TypedStructCodec Leg).readBytes_eq
    (ba := sliceBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data (portfolioLayout.slotOffNat idx.toNat) Leg.size.toNat)
    (s := cs) (p := legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) idx) hSpan fun k hk => by
      have hLegSz : Leg.size.toNat = 104 := rfl
      have hPflSzN : PflOff.size.toNat = 976 := rfl
      change k < Leg.size.toNat at hk
      rw [byteArrayRead_sliceBytes _ _ _ _ hk, ← hBaseVal]
      have hOffAdd : (PortfolioHeader.size + idx * Leg.size + UInt64.ofNat k).toNat =
          (PortfolioHeader.size + idx * Leg.size).toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      rw [hPtrEq, u64_add_assoc, ← hOffAdd]
      simpa only [UInt64.ofNat_toNat] using
        hPflData (PortfolioHeader.size + idx * Leg.size + UInt64.ofNat k).toNat (by omega)).symm

private theorem findMktInTrail_ok {c : Chain} {wm : List TxAccMeta} {m : Nat} {cs st : SvmState}
    {vs : List SerializedAccSpec} (hLenM : 11 + m ≤ wm.length)
    (hVal : ValidSerializedInput cs ACC_MEM_LO vs 9) (hLen : vs.length = 7 + m)
    (hNd : ∀ i (hi : i < 7 + m), (vs[i]'(hLen ▸ hi)).isDup = false)
    (hTrail : ∀ k : Fin m,
      accKey cs (accPtr ACC_MEM_LO vs (7 + k.val)) = (wm[11 + k.val]'(by omega)).key ∧
      AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val)) (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key))
    (hFrame : MemStackOr cs st (fun _ => False))
    (lpKey : Ptr) (kTgt : Fin m) (hKeyMatch : (wm[11 + kTgt.val]'(by omega)).key = readPubkey st lpKey) :
    ∃ k : Fin m,
      findMktInTrailLoop (accPtr ACC_MEM_LO vs 7) lpKey (UInt64.ofNat m) st =
        .ok (accPtr ACC_MEM_LO vs (7 + k.val)) st ∧
      (wm[11 + k.val]'(by omega)).key = readPubkey st lpKey := by
  have hMlt : m < 2 ^ 64 := by
    have := hVal.lenLt64
    omega
  suffices ∀ (rem : Nat) (i : Nat), i + rem = m → i ≤ kTgt.val →
      ∃ k : Fin m,
        findMktInTrailLoop (accPtr ACC_MEM_LO vs (7 + i)) lpKey (UInt64.ofNat rem) st =
          .ok (accPtr ACC_MEM_LO vs (7 + k.val)) st ∧
        (wm[11 + k.val]'(by omega)).key = readPubkey st lpKey by
    simpa only [Nat.add_zero] using this m 0 (Nat.zero_add m) (Nat.zero_le _)
  intro rem
  induction rem with
  | zero =>
    intro i hSum hLe
    omega
  | succ rem ih =>
    intro i hSum hLe
    have hiM : i < m := by omega
    have hIdx : 7 + i < vs.length := by omega
    have hPos : UInt64.ofNat (rem + 1) > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change 0 < rem + 1
      omega)
    have hBnd := slot_bounds hVal hIdx (hNd (7 + i) (by omega))
    have hHdrSpan : SpanValid (accPtr ACC_MEM_LO vs (7 + i)) 88 := hBnd.1.mono (Nat.le_add_right ..)
    have hMarkCs : cs.readU8 (accPtr ACC_MEM_LO vs (7 + i)) = ABI.nonDupMarker := by
      have hSv := hVal.slotsValid (7 + i) hIdx
      simp only [ValidAccSlot, hNd (7 + i) (by omega), Bool.false_eq_true, ↓reduceIte] at hSv
      exact hSv.1
    have hMarkSt : st.readU8 (accPtr ACC_MEM_LO vs (7 + i)) = ABI.nonDupMarker :=
      (u64_add_0 _ ▸ hFrame.readU8_outside hHdrSpan (off := 0) (by decide) (fun h => h)).trans hMarkCs
    have hKeySt : readPubkey st (keyPtr (accPtr ACC_MEM_LO vs (7 + i))) = (wm[11 + i]'(by omega)).key :=
      (hFrame.readPubkey_outside hHdrSpan (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans
        (hTrail ⟨i, hiM⟩).1
    by_cases hEq : (wm[11 + i]'(by omega)).key = readPubkey st lpKey
    · refine ⟨⟨i, hiM⟩, ?_, hEq⟩
      rw [findMktInTrailLoop, dite_eq_left hPos]
      refine (bind_ok (rfl : rawLoadU8 _ st = .ok (st.readU8 _) st)).trans ?_
      rw [hMarkSt]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true (hKeySt.trans hEq)).symm, rfl⟩)).trans rfl
    · have hNe : i ≠ kTgt.val := fun h => hEq (h ▸ hKeyMatch)
      have hNextSt : AccountView.nextCursor (accPtr ACC_MEM_LO vs (7 + i)) st =
          .ok (accPtr ACC_MEM_LO vs (7 + (i + 1))) st := by
        have hNcCs := hVal.nextCursor_at hIdx
        have hDL : st.readU64 (accPtr ACC_MEM_LO vs (7 + i) + ABI.accDataLenOffset) =
            cs.readU64 (accPtr ACC_MEM_LO vs (7 + i) + ABI.accDataLenOffset) :=
          hFrame.readU64_outside hHdrSpan (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
        refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
        rw [show st.readU8 (accPtr ACC_MEM_LO vs (7 + i)) = cs.readU8 (accPtr ACC_MEM_LO vs (7 + i)) from
          hMarkSt.trans hMarkCs.symm, hDL, show 7 + (i + 1) = 7 + i + 1 by omega]
        exact ((nextCursor_ok_iff ..).mp hNcCs).2
      have hSub1 : UInt64.ofNat (rem + 1) - 1 = UInt64.ofNat rem := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          change 1 ≤ rem + 1
          omega)), UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        change rem + 1 - 1 = rem
        omega
      obtain ⟨k, hRec, hKm⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨k, ?_, hKm⟩
      rw [findMktInTrailLoop, dite_eq_left hPos]
      refine (bind_ok (rfl : rawLoadU8 _ st = .ok (st.readU8 _) st)).trans ?_
      rw [hMarkSt]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hKeyNe : readPubkey st (keyPtr (accPtr ACC_MEM_LO vs (7 + i))) ≠ readPubkey st lpKey := by
        rw [hKeySt]
        exact hEq
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hKeyNe).symm, rfl⟩)).trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (bind_ok hNextSt).trans ?_
      rw [hSub1]
      exact hRec

private theorem verifyLegMktFresh_ok {pflData lp fCtx progId trailStart trailCnt mkt curSlot : UInt64}
    {st : SvmState}
    (hFc0 : st.readU64 (fCtx + FreshCtx.progIdOff) = progId)
    (hFc1 : st.readU64 (fCtx + FreshCtx.mktArrOff) = 0)
    (hFc2 : st.readU64 (fCtx + FreshCtx.nArrOff) = 0)
    (hFc3 : st.readU64 (fCtx + FreshCtx.trailStartOff) = trailStart)
    (hFc4 : st.readU64 (fCtx + FreshCtx.trailCntOff) = trailCnt)
    (hPos : trailCnt > 0) (hFind : findMktInTrailLoop trailStart (lp + LegOff.market) trailCnt st = .ok mkt st)
    (hMktNz : mkt ≠ 0)
    (hVer : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true st = .ok () st) :
    verifyLegMktFresh pflData lp fCtx curSlot true st = .ok () st := by
  unfold verifyLegMktFresh
  refine (bind_ok (rfl : FreshCtx.get_progId fCtx st = _)).trans ?_
  refine (bind_ok (rfl : FreshCtx.get_mktArr fCtx st = _)).trans ?_
  refine (bind_ok (rfl : FreshCtx.get_nArr fCtx st = _)).trans ?_
  refine (bind_ok (rfl : FreshCtx.get_trailStart fCtx st = _)).trans ?_
  refine (bind_ok (rfl : FreshCtx.get_trailCnt fCtx st = _)).trans ?_
  change (do
    let mkt0 ← if st.readU64 (fCtx + FreshCtx.nArrOff) > 0 then
      findMktInArrLoop (st.readU64 (fCtx + FreshCtx.mktArrOff)) (lp + LegOff.market)
        0 (st.readU64 (fCtx + FreshCtx.nArrOff)) else pure 0
    let mkt1 ← if mkt0 != 0 then pure mkt0
      else if st.readU64 (fCtx + FreshCtx.trailCntOff) > 0 then
        findMktInTrailLoop (st.readU64 (fCtx + FreshCtx.trailStartOff)) (lp + LegOff.market)
          (st.readU64 (fCtx + FreshCtx.trailCntOff))
      else pure 0
    SolanaM.require (mkt1 != 0) PErr.stalePortfolioLeg
    verifyLegFreshAgainstMkt pflData lp mkt1 (st.readU64 (fCtx + FreshCtx.progIdOff)) curSlot true) st = .ok () st
  rw [hFc0, hFc1, hFc2, hFc3, hFc4]
  have hNotZ : ¬ ((0 : UInt64) > 0) := by decide
  rw [ite_eq_right hNotZ]
  refine (bind_ok (rfl : (pure (0 : UInt64) : SolanaM UInt64) st = .ok 0 st)).trans ?_
  dsimp only
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hPos]
  refine (bind_ok hFind).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (bne_iff_ne.mpr hMktNz))).trans ?_
  exact hVer

private theorem progId_st_eq {wm : List TxAccMeta} {m : Nat} {cs st : SvmState} {vs : List SerializedAccSpec}
    (hLenM : 11 + m ≤ wm.length)
    (hVal : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hProg : readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key)
    (hFrame : MemStackOr cs st (fun _ => False)) :
    readPubkey st (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key := by
  have hProgSpan : SpanValid (afterAccsPtr ACC_MEM_LO vs + 8 + 9) 32 := by
    have hNo := hVal.noWrap
    have hAfter : (afterAccsPtr ACC_MEM_LO vs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes vs := by
      have hA := hVal.accPtr_toNat (k := vs.length) (Nat.le_refl _)
      simpa [afterAccsPtr, accPtr, totalAccsBytes] using hA
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hA1 : (afterAccsPtr ACC_MEM_LO vs + 8).toNat = (afterAccsPtr ACC_MEM_LO vs).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hA2 : (afterAccsPtr ACC_MEM_LO vs + 8 + 9).toNat = (afterAccsPtr ACC_MEM_LO vs).toNat + 17 := by
      rw [u64_add_toNat_noWrap (by omega), hA1]
      omega
    have hSh : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  have hEq := hFrame.readPubkey_outside hProgSpan (off := 0) (by decide) (fun _ _ h => h)
  rw [u64_add_0] at hEq
  exact hEq.trans hProg

private theorem open_leg_verifyMkt_ok {c : Chain} {wm : List TxAccMeta} {m : Nat} {cs st : SvmState}
    {vs : List SerializedAccSpec} {lp : UInt64} {L : Leg} (hLenM : 11 + m ≤ wm.length)
    (hVal : ValidSerializedInput cs ACC_MEM_LO vs 9) (hSlot : cs.slot = c.slot) (hLen : vs.length = 7 + m)
    (hNd : ∀ i (hi : i < 7 + m), (vs[i]'(hLen ▸ hi)).isDup = false)
    (hProg : readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key)
    (hTrail : ∀ k : Fin m,
      accKey cs (accPtr ACC_MEM_LO vs (7 + k.val)) = (wm[11 + k.val]'(by omega)).key ∧
      AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val)) (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key))
    (hFrame : MemStackOr cs st (fun _ => False))
    (hFc0 : st.readU64 (st.stackSp + FreshCtx.progIdOff) = afterAccsPtr ACC_MEM_LO vs + 8 + 9)
    (hFc1 : st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0)
    (hFc2 : st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0)
    (hFc3 : st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
      (if UInt64.ofNat (vs.length - 7) > 0 then accPtr ACC_MEM_LO vs 7 else 0))
    (hFc4 : st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (vs.length - 7))
    (hL : Leg.read st lp = L) (hS : L.side ≠ SIDE_FLAT) (hOpen : OpenCoreLegFresh c wm m hLenM L) :
    verifyLegMktFresh (dataPtr (accPtr ACC_MEM_LO vs 1)) lp st.stackSp cs.slot true st = .ok () st := by
  obtain ⟨_, hBk, _, ⟨kTgt, hKTgt⟩, hMktOwn, hMktSz, hMktMag, hEntryK, hPostOr, hMmReady, hImReady⟩ := hOpen
  have hProgSt := progId_st_eq hLenM hVal hProg hFrame
  have hMlt : m < 2 ^ 64 := by
    have := hVal.lenLt64
    omega
  have hTrailCntEq : UInt64.ofNat (vs.length - 7) = UInt64.ofNat m := by
    rw [show vs.length - 7 = m by omega]
  have hTrailCntNat : (UInt64.ofNat m).toNat = m := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMlt]
  have hMktKeySt : readPubkey st (lp + Leg.marketOff) = L.market := by
    change (Leg.read st lp).market = L.market
    rw [hL]
  have hPosM : UInt64.ofNat m > 0 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [hTrailCntNat]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) kTgt.isLt)
  have hFc3' : st.readU64 (st.stackSp + FreshCtx.trailStartOff) = accPtr ACC_MEM_LO vs 7 := by
    rw [hFc3, hTrailCntEq, ite_eq_left hPosM]
  obtain ⟨k, hFind, hKeyK⟩ := findMktInTrail_ok hLenM hVal hLen hNd hTrail hFrame
    (lp + Leg.marketOff) kTgt (hKTgt.trans hMktKeySt.symm)
  have hMktNz : accPtr ACC_MEM_LO vs (7 + k.val) ≠ 0 := by
    have hB := (slot_bounds hVal (by omega : 7 + k.val < vs.length) (hNd (7 + k.val) (by omega))).1.1
    have hSh : 0 < STACK_MEM_HI.toNat := by decide
    intro h0
    have : (accPtr ACC_MEM_LO vs (7 + k.val)).toNat = 0 := congrArg UInt64.toNat h0
    omega
  have hMktEq : c.acctOrEmpty (wm[11 + k.val]'(by omega)).key = c.acctOrEmpty L.market := by
    rw [hKeyK, hMktKeySt]
  have hImgK : AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val)) (c.acctOrEmpty L.market) :=
    hMktEq ▸ (hTrail k).2
  have hBndK := slot_bounds hVal (by omega : 7 + k.val < vs.length) (hNd (7 + k.val) (by omega))
  have hHdrK : SpanValid (accPtr ACC_MEM_LO vs (7 + k.val)) 88 := hBndK.1.mono (Nat.le_add_right ..)
  have hRegK := record hVal (by omega : 7 + k.val < vs.length) (hNd (7 + k.val) (by omega))
    (UInt64.le_of_eq (hImgK.length hMktSz).symm)
  have hOwnK : readPubkey st (ownerPtr (accPtr ACC_MEM_LO vs (7 + k.val))) =
      readPubkey st (afterAccsPtr ACC_MEM_LO vs + 8 + 9) :=
    ((hFrame.readPubkey_outside hHdrK (off := ABI.accOwnerOffset) (by decide) (fun _ _ h => h)).trans
      (hImgK.owner.trans hMktOwn)).trans hProgSt.symm
  have hLenK : st.readU64 (accPtr ACC_MEM_LO vs (7 + k.val) + ABI.accDataLenOffset) = Market.size :=
    (hFrame.readU64_outside hHdrK (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)).trans
      (hImgK.length hMktSz)
  generalize hMDef : Market.readBytes (c.acctOrEmpty L.market).data = M at hMktMag hEntryK hPostOr hMmReady hImReady
  have hMktRead : Market.read st (dataPtr (accPtr ACC_MEM_LO vs (7 + k.val))) = M := by
    rw [Market.read_eq_of_memStackOr hRegK.span hFrame (fun _ _ h => h), ← hMDef]
    exact (((svm_codec Market) : TypedStructCodec Market).readBytes_eq hRegK.span (hImgK.data hMktSz)).symm
  exact verifyLegMktFresh_ok hFc0 hFc1 hFc2 hFc3' (hFc4.trans hTrailCntEq) hPosM hFind hMktNz
    (verifyLegFresh_ok hL hMktRead hOwnK hLenK hS hBk hMktMag hEntryK
      (by
        rw [hSlot]
        exact hPostOr) hMmReady hImReady)

/-- Every open portfolio (`0 ≤ m ≤ 8`) whose active nonflat legs satisfy `OpenCoreLegFresh`
    against the `m` trailing Core market accounts satisfies `CollatFreshFor`. -/
theorem collatFresh_of_open {c : Chain} {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (hSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh c wm m hLenM L) :
    CollatFreshFor c wm m hLenM := by
  intro cs vs hVal hSlot hLen hNd hProg hImgPfl hTrail st hFrame hFc0 hFc1 hFc2 hFc3 hFc4
  suffices ∀ (n : Nat) (idx : UInt64), idx.toNat + n = 8 →
      checkAllLegsFreshLoop (dataPtr (accPtr ACC_MEM_LO vs 1)) st.stackSp cs.slot idx true st = .ok () st by
    exact this 8 0 rfl
  intro n
  induction n with
  | zero =>
    intro idx hSum
    rw [checkAllLegsFreshLoop, dite_eq_left (UInt64.le_iff_toNat_le.mpr (by
      change 8 ≤ idx.toNat
      omega))]
    rfl
  | succ n ih =>
    intro idx hSum
    have hj8 : idx.toNat < 8 := by omega
    have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun h => by
      have := UInt64.le_iff_toNat_le.mp h
      change 8 ≤ idx.toNat at this
      omega
    have hNextSum : (idx + 1).toNat + n = 8 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_add_toNat_noWrap (by omega), h1]
      omega
    rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
    let lp := legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) idx
    have hL0 := leg_read_of_image hLenM hSz hVal hLen (hNd 1 (by omega)) hImgPfl hFrame idx hj8
    have hLegsI := hLegs idx.toNat hj8
    generalize hLDef : legOf (c.acctOrEmpty (wm[5]'(by omega)).key) idx.toNat = L at hL0 hLegsI
    have hL : Leg.read st lp = L := hL0
    have hAct : st.readU8 (lp + Leg.activeOff) = L.active := by
      change (Leg.read st lp).active = L.active
      rw [hL]
    refine (bind_ok (rfl : Leg.get_active lp st = .ok (st.readU8 (lp + Leg.activeOff)) st)).trans ?_
    rw [hAct]
    by_cases hA : L.active = 0
    · simp only [hA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (idx + 1) hNextSum
    · have hAT : (L.active != 0) = true := bne_iff_ne.mpr hA
      simp only [hAT, ↓reduceIte]
      have hSide : st.readU8 (lp + Leg.sideOff) = L.side := by
        change (Leg.read st lp).side = L.side
        rw [hL]
      refine (bind_ok (rfl : Leg.get_side lp st = .ok (st.readU8 (lp + Leg.sideOff)) st)).trans ?_
      rw [hSide]
      by_cases hS : L.side = SIDE_FLAT
      · simp only [hS, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) hNextSum
      · have hST : (L.side != SIDE_FLAT) = true := bne_iff_ne.mpr hS
        simp only [hST, ↓reduceIte]
        have hOpen := hLegsI hA hS
        have hReflSt : st.readU64 (lp + Leg.lastRefreshSlotOff) = cs.slot := by
          change (Leg.read st lp).lastRefreshSlot = cs.slot
          rw [hL, hOpen.1, hSlot]
        have hBkSt : st.readU8 (lp + Leg.bankruptMarkOff) = 0 := by
          change (Leg.read st lp).bankruptMark = 0
          rw [hL, hOpen.2.1]
        have hLkSt : st.readU64 (lp + Leg.lockedMmOff) ≥ st.readU64 (lp + Leg.cachedMmOff) := by
          change (Leg.read st lp).lockedMm ≥ (Leg.read st lp).cachedMm
          rw [hL]
          exact hOpen.2.2.1
        refine (bind_ok (rfl : Leg.get_lastRefreshSlot lp st = _)).trans ?_
        refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hReflSt))).trans ?_
        refine (bind_ok (rfl : Leg.get_bankruptMark lp st = _)).trans ?_
        refine (bind_ok (rfl : Leg.get_lockedMm lp st = _)).trans ?_
        refine (bind_ok (rfl : Leg.get_cachedMm lp st = _)).trans ?_
        refine (bind_ok (require_succeeds _ _ _ ((Bool.and_eq_true _ _).mpr
          ⟨beq_iff_eq.mpr hBkSt, decide_eq_true hLkSt⟩))).trans ?_
        by_cases hSpNz : (st.stackSp != 0) = true
        · rw [ite_eq_left hSpNz]
          have hVerMkt := open_leg_verifyMkt_ok hLenM hVal hSlot hLen hNd hProg hTrail hFrame
            hFc0 hFc1 hFc2 hFc3 hFc4 hL hS hOpen
          exact (bind_ok hVerMkt).trans (ih (idx + 1) hNextSum)
        · rw [ite_eq_right hSpNz]
          exact ih (idx + 1) hNextSum

private theorem legOf_eq (a : ChainAcct) (i : Nat) :
    legOf a i = Leg.readBytes (sliceBytes a.data (portfolioLayout.slotOffNat i) Leg.size.toNat) := rfl

/-- Idle portfolios (all 8 leg `active` bytes equal to `0` on chain) satisfy `CollatFreshFor`
    unconditionally for any `m`, without any oracle or trailing-market premise. -/
theorem collatFresh_of_idle {c : Chain} {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (hSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hIdle : ∀ j : UInt64, j.toNat < 8 →
      byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data
        (PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat = 0) :
    CollatFreshFor c wm m hLenM := by
  refine collatFresh_of_open hLenM hSz fun i hi hAct _ => absurd ?_ hAct
  have h := hIdle (UInt64.ofNat i) (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hi)
  have hOff : (PflOff.headerSize + UInt64.ofNat i * PflOff.legStride + LegOff.active).toNat =
      portfolioLayout.slotOffNat i + Leg.activeOff.toNat := by
    have hF := (by decide : ∀ k : Fin 8,
      (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride + LegOff.active).toNat =
        portfolioLayout.slotOffNat k.val + Leg.activeOff.toNat) ⟨i, hi⟩
    exact hF
  rw [hOff] at h
  rw [legOf_eq]
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide)]
  exact h

private theorem byteArrayRead_ofFn {n : Nat} (f : Fin n → UInt8) (k : Nat) (hk : k < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) k = f ⟨k, hk⟩ := by
  unfold byteArrayRead
  simp only [ByteArray.size, Array.size_ofFn, hk, ↓reduceDIte]
  exact Array.getElem_ofFn (h := by
    rw [Array.size_ofFn]
    exact hk)

private def putLeBytes (off : Nat) (bs : List UInt8) (k : Nat) : Option UInt8 :=
  if h : off ≤ k ∧ k < off + bs.length then some (bs[k - off]'(by omega)) else none

def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

private def pkToLeBytes (p : Pubkey) : List UInt8 :=
  u64ToLeBytes p.w0 ++ u64ToLeBytes p.w1 ++ u64ToLeBytes p.w2 ++ u64ToLeBytes p.w3

private def witnessPk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def putFieldList : List (Nat × List UInt8) → Nat → UInt8
  | [], _ => 0
  | (off, bs) :: rest, k =>
    match putLeBytes off bs k with
    | some x => x
    | none => putFieldList rest k

private def mkBytes (n : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin n => putFieldList fs i.val)

private theorem mkBytes_size (n : Nat) (fs : List (Nat × List UInt8)) :
    (mkBytes n fs).size = n := Array.size_ofFn

private theorem mkBytes_read (n : Nat) (fs : List (Nat × List UInt8)) (k : Nat) (hk : k < n) :
    byteArrayRead (mkBytes n fs) k = putFieldList fs k :=
  byteArrayRead_ofFn (fun i : Fin n => putFieldList fs i.val) k hk

private def putU32 (fs : List (Nat × List UInt8)) (off : Nat) : UInt32 :=
  (putFieldList fs off).toUInt32 ||| ((putFieldList fs (off + 1)).toUInt32 <<< 8) |||
  ((putFieldList fs (off + 2)).toUInt32 <<< 16) ||| ((putFieldList fs (off + 3)).toUInt32 <<< 24)

private def putU64 (fs : List (Nat × List UInt8)) (off : Nat) : UInt64 :=
  (putU32 fs off).toUInt64 ||| ((putU32 fs (off + 4)).toUInt64 <<< 32)

private def putPk (fs : List (Nat × List UInt8)) (off : Nat) : Pubkey :=
  ⟨putU64 fs off, putU64 fs (off + 8), putU64 fs (off + 16), putU64 fs (off + 24)⟩

private theorem mkBytes_readU32 {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h4 : off + 4 ≤ n)
    (v : UInt32) (hEq : putU32 fs off = v) :
    byteArrayReadU32 (mkBytes n fs) off = v := by
  unfold byteArrayReadU32
  rw [mkBytes_read n fs off (by omega), mkBytes_read n fs (off + 1) (by omega),
    mkBytes_read n fs (off + 2) (by omega), mkBytes_read n fs (off + 3) (by omega)]
  exact hEq

private theorem mkBytes_readU64 {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h8 : off + 8 ≤ n)
    (v : UInt64) (hEq : putU64 fs off = v) :
    byteArrayReadU64 (mkBytes n fs) off = v := by
  unfold byteArrayReadU64
  rw [mkBytes_readU32 off (by omega) _ rfl, mkBytes_readU32 (off + 4) (by omega) _ rfl]
  exact hEq

private theorem mkBytes_readPubkey {n : Nat} {fs : List (Nat × List UInt8)} (off : Nat) (h32 : off + 32 ≤ n)
    (pk : Pubkey) (hEq : putPk fs off = pk) :
    byteArrayReadPubkey (mkBytes n fs) off = pk := by
  unfold byteArrayReadPubkey
  rw [mkBytes_readU64 off (by omega) _ rfl, mkBytes_readU64 (off + 8) (by omega) _ rfl,
    mkBytes_readU64 (off + 16) (by omega) _ rfl, mkBytes_readU64 (off + 24) (by omega) _ rfl]
  exact hEq

private theorem mkBytes_slice_readU32 {n base len : Nat} {fs : List (Nat × List UInt8)}
    (hFit : base + len ≤ n) (off : Nat) (h4 : off + 4 ≤ len) (v : UInt32)
    (hEq : putU32 fs (base + off) = v) :
    byteArrayReadU32 (sliceBytes (mkBytes n fs) base len) off = v := by
  unfold byteArrayReadU32
  rw [byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    byteArrayRead_sliceBytes _ _ _ _ (by omega), byteArrayRead_sliceBytes _ _ _ _ (by omega),
    mkBytes_read n fs (base + off) (by omega), mkBytes_read n fs (base + (off + 1)) (by omega),
    mkBytes_read n fs (base + (off + 2)) (by omega), mkBytes_read n fs (base + (off + 3)) (by omega)]
  exact hEq

private theorem mkBytes_slice_readU64 {n base len : Nat} {fs : List (Nat × List UInt8)}
    (hFit : base + len ≤ n) (off : Nat) (h8 : off + 8 ≤ len) (v : UInt64)
    (hEq : putU64 fs (base + off) = v) :
    byteArrayReadU64 (sliceBytes (mkBytes n fs) base len) off = v := by
  unfold byteArrayReadU64
  rw [mkBytes_slice_readU32 hFit off (by omega) (putU32 fs (base + off)) rfl,
    mkBytes_slice_readU32 hFit (off + 4) (by omega) (putU32 fs (base + off + 4)) (by rw [Nat.add_assoc])]
  exact hEq

private theorem mkBytes_slice_readPubkey {n base len : Nat} {fs : List (Nat × List UInt8)}
    (hFit : base + len ≤ n) (off : Nat) (h32 : off + 32 ≤ len) (pk : Pubkey)
    (hEq : putPk fs (base + off) = pk) :
    byteArrayReadPubkey (sliceBytes (mkBytes n fs) base len) off = pk := by
  unfold byteArrayReadPubkey
  rw [mkBytes_slice_readU64 hFit off (by omega) (putU64 fs (base + off)) rfl,
    mkBytes_slice_readU64 hFit (off + 8) (by omega) (putU64 fs (base + off + 8)) (by rw [Nat.add_assoc]),
    mkBytes_slice_readU64 hFit (off + 16) (by omega) (putU64 fs (base + off + 16)) (by rw [Nat.add_assoc]),
    mkBytes_slice_readU64 hFit (off + 24) (by omega) (putU64 fs (base + off + 24)) (by rw [Nat.add_assoc])]
  exact hEq

private def witnessPflFields : List (Nat × List UInt8) :=
  let b := PflOff.headerSize.toNat
  [(b + Leg.activeOff.toNat, [1]), (b + Leg.sideOff.toNat, [SIDE_LONG]),
   (b + Leg.postOracleOff.toNat, [1]), (b + Leg.marketOff.toNat, pkToLeBytes (witnessPk 11)),
   (b + Leg.rawBasisOff.toNat, u64ToLeBytes 1000000), (b + Leg.entryKOff.toNat, u64ToLeBytes K_ZERO),
   (b + Leg.lastRefreshSlotOff.toNat, u64ToLeBytes 42), (b + Leg.cachedMmOff.toNat, u64ToLeBytes 50000),
   (b + Leg.cachedImOff.toNat, u64ToLeBytes 100000), (b + Leg.lockedMmOff.toNat, u64ToLeBytes 50000)]

private def witnessMktFields : List (Nat × List UInt8) :=
  [(Market.magicOff.toNat, u32ToLeBytes MAGIC_MARKET), (Market.statusOff.toNat, [STATUS_ACTIVE]),
   (Market.dexOff.toNat, pkToLeBytes (witnessPk 4)), (Market.marketIdOff.toNat, u64ToLeBytes 1),
   (Market.lastOracleSlotOff.toNat, u64ToLeBytes 42), (Market.markPriceOff.toNat, u64ToLeBytes 1000000),
   (Market.kLongOff.toNat, u64ToLeBytes K_ZERO), (Market.oiLongOff.toNat, u64ToLeBytes 1000000),
   (Market.rawBasisLongOff.toNat, u64ToLeBytes 1000000), (Market.mmBpsOff.toNat, u64ToLeBytes 500),
   (Market.imBpsOff.toNat, u64ToLeBytes 1000), (Market.minMmOff.toNat, u64ToLeBytes 1000)]

private def witnessMktData : ByteArray := mkBytes Market.size.toNat witnessMktFields

private theorem witnessMktData_size : witnessMktData.size = Market.size.toNat := mkBytes_size ..

/-- Pre-state ledger, PDA, and classic SPL preconditions for `PercolatorVault` Op 3 (`WithdrawVault`),
    discharging all Core Op 7 and SPL Token CPI obligations directly from `Chain` accounts. -/
structure VaultCoreLedger {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (stack : List Pubkey) (linked : List (List UInt8)) (pay : UInt64) : Prop where
  noReentry : (wm[10]'(by omega)).key ∉ stack
  directToken : ¬ linked.contains (pubkeyToBytes splTokenProgId)
  tokenProg : (wm[9]'(by omega)).key = splTokenProgId
  wrDest : metaIsWritable wm (wm[3]'(by omega)).key = true
  wrDex : metaIsWritable wm (wm[4]'(by omega)).key = true
  wrPfl : metaIsWritable wm (wm[5]'(by omega)).key = true
  wrDexVault : metaIsWritable wm (wm[8]'(by omega)).key = true
  authMax : (c.acctOrEmpty (wm[6]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  tokenMax : (c.acctOrEmpty (wm[9]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  trailMax : ∀ k : Fin m, (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  authPda : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (wm[0]'(by omega)).key
      (byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat))
      (pubkeyToBytes pid) = pubkeyToBytes (wm[6]'(by omega)).key
  authCurve : ConcreteIsOffCurvePda (wm[6]'(by omega)).key
  dexOwner : (c.acctOrEmpty (wm[4]'(by omega)).key).owner = (wm[10]'(by omega)).key
  dexNonExec : (c.acctOrEmpty (wm[4]'(by omega)).key).executable = false
  dexSize : (c.acctOrEmpty (wm[4]'(by omega)).key).data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).quoteMint = (wm[7]'(by omega)).key
  dexVault : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultPda = (wm[8]'(by omega)).key
  dexTotalCap : pay ≤ (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).totalCapital
  dexBalance : pay ≤ (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultBalance
  pflNonExec : (c.acctOrEmpty (wm[5]'(by omega)).key).executable = false
  pflDex : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).dex = (wm[4]'(by omega)).key
  pflOwner : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).owner = (wm[6]'(by omega)).key
  pflCapital : pay ≤ (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital
  pflExitGate : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0 ∨
    (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm ≤
      ((PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital - pay +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm) / 5
  destOwner : (c.acctOrEmpty (wm[3]'(by omega)).key).splOwner = (wm[2]'(by omega)).key
  transfer : SplTransferFacts (c.acctOrEmpty (wm[8]'(by omega)).key) (c.acctOrEmpty (wm[7]'(by omega)).key)
      (c.acctOrEmpty (wm[3]'(by omega)).key) (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      pay (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).decimals
  vaultPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (wm[4]'(by omega)).key
      (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultBump)
      (pubkeyToBytes (wm[10]'(by omega)).key) = pubkeyToBytes (wm[8]'(by omega)).key
  vaultCurve : ConcreteIsOffCurvePda (wm[8]'(by omega)).key
  mktCountEq : m = (if (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm == 0
      then UInt64.ofNat wm.length - 11 else (UInt64.ofNat wm.length - 12) >>> 1).toNat
  mktLimit : m ≤ 8
  collatFresh : CollatFreshFor c wm m hLenM

private theorem mem_writeU64_disj {s : SvmState} {q x : Ptr} {v : UInt64}
    (hFit : q.toNat + 8 < 2 ^ 64) (hDisj : x.toNat < q.toNat ∨ q.toNat + 8 ≤ x.toNat) :
    (s.writeU64 q v).mem x = s.mem x :=
  SymExec.mem_writeU64_of_not_wspan _ _ fun hw => by
    unfold SymExec.WSpan at hw
    have hLt := x.toNat_lt
    omega

private theorem writeU64_readU64_disj {s : SvmState} {p q : Ptr} {v : UInt64}
    (hFitP : p.toNat + 8 < 2 ^ 64) (hFitQ : q.toNat + 8 < 2 ^ 64)
    (hDisj : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 q v).readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree (by omega) fun x hx =>
    mem_writeU64_disj hFitQ (by
      have := hx.1
      have := hx.2
      omega)

/-- Pre-state spot-alignment condition for trailing market `k` (`wm[11 + k]`) and its live feed
    (`wm[12 + m + k]`) in an open `WithdrawVault` (`totalIm ≠ 0`, `wm.length = 12 + 2 * m`),
    extending canonical `AuditMarketSpotReady` with strict prefix-vs-feed key freshness (`#244`). -/
def MarketSpotReady (c : Chain) (wm : List TxAccMeta) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (hLenEq : wm.length = 12 + 2 * m) (k : Fin m) : Prop :=
  Percolator.Vault.CrossAudit.AuditMarketSpotReady c wm (wm[0]'(by omega)).key
    (wm[10]'(by omega)).key m hLenM hLenEq k ∧
  ((Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data).status = STATUS_ACTIVE →
    ∀ j (hj : j < 12 + m + k.val),
      (wm[j]'(by
        have := k.isLt
        omega)).key ≠
      (wm[12 + m + k.val]'(by
        have := k.isLt
        omega)).key)

/-- Pure pre-state chain-data condition discharging `withdrawClock` (clock + `loadFreshPvNav` +
    `pvCheckDepositSpotAligned`) for BOTH idle (`totalIm = 0`, every active leg flat with pending
    `posPnl` fitting in `UInt64`, subsuming all-inactive portfolios) and open (`totalIm ≠ 0`,
    `1 ≤ m ≤ 8` active non-flat fresh legs via `OpenCoreLegFresh` + NAV bounds + `ammCtx` +
    `MarketSpotReady`) portfolios — zero `SvmState`, `SolanaM`, or execution witnesses
    (`#243`, `#244`, `#246`). -/
inductive VaultClockReady (c : Chain) (wm : List TxAccMeta) (m : Nat)
    (hLenM : 11 + m ≤ wm.length) : Prop where
  | idle
      (totalImZero : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0)
      (flatLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
        L.active ≠ 0 → L.side = SIDE_FLAT)
      (pnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
      (capFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
      (navFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
        TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
  | openPfl
      (totalImNz : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm ≠ 0)
      (mPos : 1 ≤ m) (mLe : m ≤ 8) (lenEq : wm.length = 12 + 2 * m)
      (openLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
        L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh c wm m hLenM L)
      (pnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
      (capFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
      (navFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
        TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
      (ammNonDup : ∀ j (hj : j < 11 + m), (wm[j]'(by omega)).key ≠ (wm[11 + m]'(by omega)).key)
      (ammKey : (wm[11 + m]'(by omega)).key =
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).matcherCtx)
      (ammOwner : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).owner =
        byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.allowedMatcherProg.toNat)
      (ammSize : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
      (ammMagic : byteArrayReadU32 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data 0 = MAGIC_MRET)
      (spotAligned : ∀ k : Fin m, MarketSpotReady c wm m hLenM lenEq k)

/-- Construct `VaultClockReady` directly from pre-state flat-portfolio (`totalIm = 0`) chain facts,
    covering active-flat legs with pending `posPnl ≥ 0` left by `realizeWinnerPnl` (`#246`). -/
theorem VaultClockReady.of_idle_flat {c : Chain} {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (hIm0 : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0)
    (hFlat : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side = SIDE_FLAT)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hNavFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
      TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64) :
    VaultClockReady c wm m hLenM :=
  VaultClockReady.idle hIm0 hFlat hPnlFit hCapFit hNavFit

/-- Construct `VaultClockReady` directly from pre-state all-inactive idle-portfolio chain facts (`#243`). -/
theorem VaultClockReady.of_idle {c : Chain} {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (hIm0 : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hIdle : ∀ i : Fin MAX_LEGS.toNat,
      byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data (legActive i).toNat = 0) :
    VaultClockReady c wm m hLenM := by
  have hAct0 (i : Nat) (hi : i < 8) : (legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i).active = 0 := by
    have hOff : (legActive i).toNat = portfolioLayout.slotOffNat i + Leg.activeOff.toNat :=
      (by decide : ∀ x : Fin 8, (legActive x.val).toNat = portfolioLayout.slotOffNat x.val + Leg.activeOff.toNat)
        ⟨i, hi⟩
    rw [legOf_eq]
    dsimp only [Leg.readBytes]
    rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), ← hOff]
    exact hIdle ⟨i, hi⟩
  have hSum0 : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) = 0 := by
    unfold TypedChainComposition.legSum
    rw [show List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hAct0 0 (by decide), hAct0 1 (by decide), hAct0 2 (by decide), hAct0 3 (by decide),
      hAct0 4 (by decide), hAct0 5 (by decide), hAct0 6 (by decide), hAct0 7 (by decide), ↓reduceIte]
    rfl
  exact VaultClockReady.idle hIm0 (fun i hi hA => absurd (hAct0 i hi) hA)
    (by
      rw [hSum0]
      decide)
    hCapFit (by simpa only [hSum0, Nat.add_zero] using hCapFit)

/-- Construct `VaultClockReady` directly from pre-state open-portfolio chain facts (`#244`):
    `OpenCoreLegFresh` for every active non-flat leg, NAV overflow bounds, `ammCtx` binding, and
    `MarketSpotReady` for each trailing market/feed pair. -/
theorem VaultClockReady.of_open {c : Chain} {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (hImNz : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm ≠ 0)
    (hMPos : 1 ≤ m) (hMLe : m ≤ 8) (hLenEq : wm.length = 12 + 2 * m)
    (hOpenLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh c wm m hLenM L)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hNavFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
      TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hAmmNd : ∀ j (hj : j < 11 + m), (wm[j]'(by omega)).key ≠ (wm[11 + m]'(by omega)).key)
    (hAmmKey : (wm[11 + m]'(by omega)).key =
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).matcherCtx)
    (hAmmOwn : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).owner =
      byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.allowedMatcherProg.toNat)
    (hAmmSz : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
    (hAmmMag : byteArrayReadU32 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data 0 = MAGIC_MRET)
    (hSpot : ∀ k : Fin m, MarketSpotReady c wm m hLenM hLenEq k) :
    VaultClockReady c wm m hLenM :=
  VaultClockReady.openPfl hImNz hMPos hMLe hLenEq hOpenLegs hPnlFit hCapFit hNavFit
    hAmmNd hAmmKey hAmmOwn hAmmSz hAmmMag hSpot

private theorem getClockSlot_slot_of_ok {cur : UInt64} {s t : SvmState}
    (h : PercolatorVault.getClockSlot s = .ok cur t) : cur = s.slot := by
  unfold PercolatorVault.getClockSlot at h
  obtain ⟨buf, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hSys, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨_, s3, hReq, hLoad⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  unfold sysGetClock at hSys
  by_cases hB0 : (buf == 0) = true
  · rw [ite_eq_left hB0] at hSys
    cases hSys
  · rw [ite_eq_right hB0] at hSys
    by_cases hBad : (buf.toNat ≥ ACC_MEM_LO.toNat || buf.toNat % 8 != 0) = true
    · rw [ite_eq_left hBad] at hSys
      cases hSys
    · rw [ite_eq_right hBad] at hSys
      cases hSys
      have hBufLt : buf.toNat < ACC_MEM_LO.toNat := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hBad
        exact Nat.lt_of_not_ge hBad.1
      have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hDisj (off : UInt64) (h8 : 8 ≤ off.toNat) (h32 : off.toNat ≤ 32)
          (st0 : SvmState) (v : UInt64) :
          (st0.writeU64 (buf + off) v).readU64 buf = st0.readU64 buf := by
        have hAdd : (buf + off).toNat = buf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact writeU64_readU64_disj (by omega) (by omega) (Or.inl (by omega))
      have hSlot1 : s1.slot = s.slot := by
        obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
        rfl
      have hCur : cur = (((((s1.writeU64 buf s1.slot).writeU64 (buf + 8) s1.epochStartTimestamp).writeU64
          (buf + 16) s1.epoch).writeU64 (buf + 24) s1.leaderScheduleEpoch).writeU64
          (buf + 32) s1.unixTimestamp).readU64 buf := by
        have hL : loadU64 buf 0 _ = .ok cur t := hLoad
        simp only [loadU64, rawLoadU64, u64_add_0] at hL
        exact (SvmStep.ok.inj hL).1.symm
      rw [hCur, hDisj 32 (by decide) (by decide), hDisj 24 (by decide) (by decide),
        hDisj 16 (by decide) (by decide), hDisj 8 (by decide) (by decide),
        SvmState.readU64_writeU64_same, hSlot1]

private theorem withdrawClock_slot_of_ok {n : UInt64} {vault vaultPfl percProg cur : UInt64}
    {s t : SvmState} (h : withdrawClock n vault vaultPfl percProg s = .ok cur t) :
    cur = s.slot := by
  unfold withdrawClock at h
  obtain ⟨cur0, c1, hClk, hRest⟩ := (bind_ok_iff ..).mp h
  have hCur0 := getClockSlot_slot_of_ok hClk
  obtain ⟨preIm, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨nMkts0, _, _, hRest⟩ := (bind_ok_iff ..).mp hRest
  have hTail : ∀ {mktStart : UInt64} {st0 : SvmState},
      (do
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktStart
        storeU64 mCtx 8 (keyPtr percProg)
        storeU64 mCtx 16 nMkts0
        let loadedCount ← loadU64 mCtx 16
        SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
        let nMkts := if preIm == 0 then n - 11 else loadedCount
        SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
        let _ ← loadFreshPvNav (dataPtr vault) vaultPfl percProg mCtx cur0
        pvCheckDepositSpotAligned (dataPtr vault) vaultPfl percProg mCtx true
        pure cur0) st0 = .ok cur t → cur = cur0 := by
    intro _ _ hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, _, _, hPure⟩ := (bind_ok_iff ..).mp hT
    exact ((pure_ok_iff ..).mp hPure).1
  by_cases hGt : n > 11
  · rw [ite_eq_left hGt] at hRest
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hRest
    exact (hTail hT).trans hCur0
  · rw [ite_eq_right hGt] at hRest
    obtain ⟨_, _, _, hT⟩ := (bind_ok_iff ..).mp hRest
    exact (hTail hT).trans hCur0

private theorem sysGetClock_plain (s : SvmState) (room : StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    let buf := s.stackSp - 40
    let s1 : SvmState := { s with stackSp := buf }
    ∃ t, sysGetClock buf s1 = .ok 0 t ∧ t.readU64 (buf + 0) = s.slot ∧
      t.readU64 (buf + 32) = s.unixTimestamp ∧ PlainStep s t ∧
      MemStackOr s t (fun _ => False) ∧ t.stackSp.toNat = s.stackSp.toNat - 40 := by
  have lo := room.1
  have hi := room.2
  let buf := s.stackSp - 40
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hBufNat : buf.toNat = s.stackSp.toNat - 40 := by
    change (s.stackSp - 40).toNat = _
    rw [u64_sub_toNat_noWrap (by omega), h40]
  have hAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hShLt : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
  have hBufNe0 : (buf == 0) = false := beq_false_of_ne fun h0 => by
    have : buf.toNat = 0 := congrArg UInt64.toNat h0
    omega
  have hNotBad : (buf.toNat ≥ ACC_MEM_LO.toNat || buf.toNat % 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    exact ⟨by omega, by omega⟩
  let s1 : SvmState := { s with stackSp := buf }
  let t := ((((s1.writeU64 buf s.slot).writeU64 (buf + 8) s.epochStartTimestamp).writeU64
    (buf + 16) s.epoch).writeU64 (buf + 24) s.leaderScheduleEpoch).writeU64 (buf + 32) s.unixTimestamp
  have hDisj (off : UInt64) (h8 : 8 ≤ off.toNat) (h32 : off.toNat ≤ 32) (st0 : SvmState) (v : UInt64) :
      (st0.writeU64 (buf + off) v).readU64 buf = st0.readU64 buf := by
    have hAdd : (buf + off).toNat = buf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact writeU64_readU64_disj (by omega) (by omega) (Or.inl (by omega))
  have hSl : t.readU64 (buf + 0) = s.slot := by
    rw [u64_add_0]
    dsimp only [t]
    rw [hDisj 32 (by decide) (by decide), hDisj 24 (by decide) (by decide),
      hDisj 16 (by decide) (by decide), hDisj 8 (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  have hTs : t.readU64 (buf + 32) = s.unixTimestamp := by
    dsimp only [t]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSys : sysGetClock buf s1 = .ok 0 t := by
    unfold sysGetClock
    rw [ite_eq_right (by
        rw [hBufNe0]
        decide),
      ite_eq_right (by
        rw [hNotBad]
        decide)]
  have hMem : MemStackOr s t (fun _ => False) := by
    refine MemStackOr.of_stack_writes _ fun p hp => ?_
    have hSt (st0 : SvmState) (off v : UInt64) (ho : off.toNat ≤ 32) :
        (st0.writeU64 (buf + off) v).mem p = st0.mem p := by
      have hAdd : (buf + off).toNat = buf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact mem_writeU64_disj (by omega) (Or.inr (by omega))
    dsimp only [t]
    rw [hSt _ 32 _ (by decide), hSt _ 24 _ (by decide), hSt _ 16 _ (by decide),
      hSt _ 8 _ (by decide), show buf = buf + 0 from (u64_add_0 buf).symm, hSt _ 0 _ (by decide)]
  exact ⟨t, hSys, hSl, hTs, ⟨t.mem, buf, rfl⟩, hMem, hBufNat⟩

theorem getClockSlot_plain_pv (s : SvmState) (room : StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, PercolatorVault.getClockSlot s = .ok s.slot t ∧ PlainStep s t ∧
      MemStackOr s t (fun _ => False) ∧ t.stackSp.toNat = s.stackSp.toNat - 40 := by
  obtain ⟨t, hSys, hSl, _, hPl, hMem, hSp⟩ := sysGetClock_plain s room align
  refine ⟨t, ?_, hPl, hMem, hSp⟩
  unfold PercolatorVault.getClockSlot
  refine (bind_ok (rfl : stackAlloc 40 s = _)).trans ((bind_ok hSys).trans
    ((bind_ok (require_succeeds _ _ _ rfl)).trans ?_))
  change SvmStep.ok (t.readU64 (s.stackSp - 40 + 0)) t = SvmStep.ok s.slot t
  rw [hSl]

private theorem getClockSlotAndTs_plain (s : SvmState) (room : StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, OracleAdapter.getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) t ∧ PlainStep s t ∧
      MemStackOr s t (fun _ => False) ∧ t.stackSp.toNat = s.stackSp.toNat - 40 := by
  obtain ⟨t, hSys, hSl, hTs, hPl, hMem, hSp⟩ := sysGetClock_plain s room align
  refine ⟨t, ?_, hPl, hMem, hSp⟩
  unfold OracleAdapter.getClockSlotAndTs
  refine (bind_ok (rfl : stackAlloc 40 s = _)).trans ((bind_ok hSys).trans
    ((bind_ok (require_succeeds _ _ _ rfl)).trans ?_))
  refine (bind_ok (rfl : loadU64 _ 0 t = _)).trans ((bind_ok (rfl : loadU64 _ 32 t = _)).trans ?_)
  change SvmStep.ok (t.readU64 (s.stackSp - 40 + 0), t.readU64 (s.stackSp - 40 + 32)) t = _
  rw [hSl, hTs]

private theorem slot_info_mem {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (S : Prefix n c wm sg ix pid) {st : SvmState}
    (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    {j : Nat} (hj : j < wm.length)
    (hNd : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸ hj)).isDup = false) :
    let p := S.slots.slotPtr j
    let a := c.acctOrEmpty (wm[j]'hj).key
    st.readU8 p = ABI.nonDupMarker ∧
    readPubkey st (keyPtr p) = (wm[j]'hj).key ∧
    readPubkey st (ownerPtr p) = a.owner ∧
    st.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat a.data.size ∧
    SpanValid (dataPtr p) (UInt64.ofNat a.data.size) ∧
    (∀ off : Nat, off < a.data.size →
      st.mem (dataPtr p + UInt64.ofNat off) = byteArrayRead a.data off) := by
  have hInfo := serializeTx_slot_info c wm sg ix pid S.slots.hB hj hNd
  dsimp only at hInfo
  have hLo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := hInfo.1
  have hHi : (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hSh : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hHdr : SpanValid (S.slots.slotPtr j) 88 := ⟨by omega, by omega⟩
  have hDataLo : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
    change (S.slots.slotPtr j + ABI.accDataOffset).toNat = _
    have hD88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD88]
  have hSzLt : (c.acctOrEmpty (wm[j]'hj).key).data.size < 2 ^ 64 := by omega
  have hSzNat : (UInt64.ofNat (c.acctOrEmpty (wm[j]'hj).key).data.size).toNat =
      (c.acctOrEmpty (wm[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  refine ⟨?_, ?_, ?_, ?_, ⟨by omega, by omega⟩, ?_⟩
  · exact (u64_add_0 _ ▸ hMem.readU8_outside hHdr (off := 0) (by decide) (fun h => h)).trans hInfo.2.2.1
  · exact (hMem.readPubkey_outside hHdr (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans hInfo.2.2.2.1
  · exact (hMem.readPubkey_outside hHdr (off := ABI.accOwnerOffset) (by decide) (fun _ _ h => h)).trans hInfo.2.2.2.2.1
  · exact (hMem.readU64_outside hHdr (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)).trans
      hInfo.2.2.2.2.2.2.1
  · intro off hoff
    have hOffNat : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hZ : (dataPtr (S.slots.slotPtr j) + UInt64.ofNat off).toNat =
        (dataPtr (S.slots.slotPtr j)).toNat + off := by
      rw [u64_add_toNat_noWrap (by omega), hOffNat]
    exact (memStackOr_eq hMem (by omega) (fun h => h)).trans (hInfo.2.2.2.2.2.2.2.2.2 off hoff)

private theorem base_slot_reads {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {u : SvmState} (hMu : MemStackOr S.slots.sPre u (fun _ => False))
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio =
      (wm[5]'(by omega)).key) :
    readPubkey u (keyPtr (S.slots.slotPtr 5)) = readPubkey u (dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) ∧
    readPubkey u (ownerPtr (S.slots.slotPtr 5)) = readPubkey u (keyPtr (S.slots.slotPtr 10)) ∧
    u.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size ∧
    SpanValid (dataPtr (S.slots.slotPtr 0)) PvOff.size ∧
    (∀ off : Nat, off < PvOff.size.toNat →
      u.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data off) ∧
    PortfolioHeader.read u (dataPtr (S.slots.slotPtr 5)) =
      PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data ∧
    SpanValid (dataPtr (S.slots.slotPtr 5)) PflOff.size ∧
    (∀ off : Nat, off < PflOff.size.toNat →
      u.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data off) := by
  have hNd (j : Nat) (hj : j < 11 + m) := S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  obtain ⟨_, _, _, _, hSpan0, hData0⟩ := slot_info_mem S hMu (by omega) (hNd 0 (by omega))
  obtain ⟨_, hKey5, hOwn5, hLen5, hSpan5, hData5⟩ := slot_info_mem S hMu (by omega) (hNd 5 (by omega))
  obtain ⟨_, hKey10, _, _, _, _⟩ := slot_info_mem S hMu (by omega) (hNd 10 (by omega))
  have hSpan0Full : SpanValid (dataPtr (S.slots.slotPtr 0)) PvOff.size := by
    rw [hSzV] at hSpan0
    exact hSpan0
  have hSpan0V : SpanValid (dataPtr (S.slots.slotPtr 0)) PvVault.size := hSpan0Full.mono (by decide)
  have hSpan5Full : SpanValid (dataPtr (S.slots.slotPtr 5)) PflOff.size := by
    rw [hSzP] at hSpan5
    exact hSpan5
  have hSpan5P : SpanValid (dataPtr (S.slots.slotPtr 5)) PortfolioHeader.size :=
    hSpan5Full.mono (by decide)
  have hVRead : PvVault.read u (dataPtr (S.slots.slotPtr 0)) =
      PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data :=
    (((svm_codec PvVault) : TypedStructCodec PvVault).readBytes_eq hSpan0V fun k hk =>
      (hData0 k (by
        rw [hSzV]
        change k < PvVault.size.toNat at hk
        have : PvVault.size.toNat = 304 := rfl
        change k < 304
        omega)).symm).symm
  have hVPflU : readPubkey u (dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) = (wm[5]'(by omega)).key := by
    change (PvVault.read u (dataPtr (S.slots.slotPtr 0))).portfolio = _
    rw [hVRead]
    exact hVPfl
  refine ⟨hKey5.trans hVPflU.symm, hOwn5.trans (hOwnP.trans hKey10.symm), by
      rw [hLen5, hSzP]
      rfl,
    hSpan0Full, fun off hoff => hData0 off (hSzV.symm ▸ hoff),
    (((svm_codec PortfolioHeader) : TypedStructCodec PortfolioHeader).readBytes_eq hSpan5P fun k hk =>
      (hData5 k (by
        rw [hSzP]
        change k < PortfolioHeader.size.toNat at hk
        have : PortfolioHeader.size.toNat = 144 := rfl
        change k < 976
        omega)).symm).symm,
    hSpan5Full,
    fun off hoff => hData5 off (hSzP.symm ▸ hoff)⟩

private theorem u64_ofNat_succ_pos {rem : Nat} (hLt : rem + 1 < 2 ^ 64) :
    UInt64.ofNat (rem + 1) > 0 := UInt64.lt_iff_toNat_lt.mpr (by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
  change 0 < rem + 1
  omega)

private theorem u64_ofNat_succ_sub_one {rem : Nat} (hLt : rem + 1 < 2 ^ 64) :
    UInt64.ofNat (rem + 1) - 1 = UInt64.ofNat rem := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      change 1 ≤ rem + 1
      omega)),
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by omega)]
  change rem + 1 - 1 = rem
  omega

private theorem memStackOr_mCtx_writes {s1 : SvmState} (hLo : 24 ≤ s1.stackSp.toNat)
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) (v0 v1 v2 : UInt64) :
    let mCtx := s1.stackSp - 24
    let s2a : SvmState := { s1 with stackSp := mCtx }
    MemStackOr s1 (((s2a.writeU64 (mCtx + 0) v0).writeU64 (mCtx + 8) v1).writeU64 (mCtx + 16) v2)
      (fun _ => False) := by
  have hShLt : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have hMCtxNat : (s1.stackSp - 24).toNat = s1.stackSp.toNat - 24 := by
    change (s1.stackSp - 24).toNat = _
    rw [u64_sub_toNat_noWrap (by
      change 24 ≤ s1.stackSp.toNat
      omega)]
    rfl
  refine MemStackOr.of_stack_writes _ fun p hp => ?_
  have hSt (st0 : SvmState) (off v : UInt64) (ho : off.toNat ≤ 16) :
      (st0.writeU64 (s1.stackSp - 24 + off) v).mem p = st0.mem p := by
    have hAdd : (s1.stackSp - 24 + off).toNat = (s1.stackSp - 24).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_disj (by omega) (Or.inr (by omega))
  rw [hSt _ 16 _ (by decide), hSt _ 8 _ (by decide), hSt _ 0 _ (by decide)]

private theorem findKeyIdx_none_of_not_mem (k : Pubkey) (xs : List Pubkey) (h : k ∉ xs) :
    findKeyIdx k xs = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hNe : (hd == k) = false := beq_false_of_ne fun he => h (he ▸ List.mem_cons_self)
    unfold findKeyIdx
    rw [hNe, ih fun hm => h (List.mem_cons_of_mem _ hm)]
    rfl

private theorem txAccSpecs_isDup_false_of_fresh (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    {idx : Nat} (hi : idx < wm.length)
    (hFresh : ∀ j (hj : j < idx), (wm[j]'(Nat.lt_trans hj hi)).key ≠ (wm[idx]'hi).key) :
    ((txAccSpecs c wm sg)[idx]'(txAccSpecs_length c wm sg ▸ hi)).isDup = false := by
  suffices ∀ (ms : List TxAccMeta) (seenRev : List Pubkey) (k : Nat) (hk : k < ms.length),
      (∀ j (hj : j < k), (ms[j]'(Nat.lt_trans hj hk)).key ≠ (ms[k]'hk).key) → (ms[k]'hk).key ∉ seenRev →
      ((txAccSpecsAux c wm sg seenRev ms)[k]'(txAccSpecsAux_length c wm sg ms seenRev ▸ hk)).isDup = false by
    exact this wm [] idx hi hFresh List.not_mem_nil
  intro ms
  induction ms with
  | nil =>
    intro _ _ hk
    cases hk
  | cons hd tl ih =>
    intro seenRev k hk hF hNot
    cases k with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero] at hNot ⊢
      rw [findKeyIdx_none_of_not_mem _ _ fun hm => hNot (List.mem_reverse.mp hm)]
      rfl
    | succ k' =>
      dsimp only [txAccSpecsAux, List.getElem_cons_succ] at hNot ⊢
      refine ih (hd.key :: seenRev) k' (Nat.lt_of_succ_lt_succ hk)
        (fun j hj => hF (j + 1) (Nat.succ_lt_succ hj)) fun hm => ?_
      rcases List.mem_cons.mp hm with hEq | hTail
      · exact hF 0 (Nat.zero_lt_succ k') hEq.symm
      · exact hNot hTail

private theorem nextCursor_slot_mem {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (S : Prefix n c wm sg ix pid) {st : SvmState}
    (hMem : MemStackOr S.slots.sPre st (fun _ => False)) {j : Nat} (hj : j < wm.length) :
    AccountView.nextCursor (S.slots.slotPtr j) st = .ok (S.slots.slotPtr (j + 1)) st := by
  have hjS : j < S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact hj
  have hNcPre := S.slots.validInput.nextCursor_at hjS
  have hSv := S.slots.validInput.slotsValid j hjS
  have hLo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := by
    have hAt := S.slots.validInput.accPtr_toNat (k := j) (Nat.le_of_lt hjS)
    have hEq : S.slots.slotPtr j = accPtr ACC_MEM_LO S.slots.specs j := rfl
    rw [hEq, hAt]
    omega
  have hTagEq : st.readU8 (S.slots.slotPtr j) = S.slots.sPre.readU8 (S.slots.slotPtr j) :=
    memStackOr_eq hMem hLo (fun h => h)
  refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
  have hPreEq := ((nextCursor_ok_iff ..).mp hNcPre).2
  rw [hTagEq]
  by_cases hDup : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸ hj)).isDup = true
  · simp only [ValidAccSlot, TxSlotBundle.specs, hDup, ↓reduceIte] at hSv
    have hNe : S.slots.sPre.readU8 (S.slots.slotPtr j) ≠ ABI.nonDupMarker := by
      have hM : S.slots.sPre.mem (S.slots.slotPtr j) =
          ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸ hj)).dupIdx := hSv.1
      change S.slots.sPre.mem (S.slots.slotPtr j) ≠ ABI.nonDupMarker
      rw [hM]
      exact hSv.2
    have hPreEq' : S.slots.slotPtr (j + 1) =
        if (S.slots.sPre.readU8 (S.slots.slotPtr j) == ABI.nonDupMarker) = true then
          S.slots.slotPtr j +
            (S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) + ABI.accStrideRoundAdd &&&
              ABI.align8Mask)
        else S.slots.slotPtr j + 8 := hPreEq
    simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte] at hPreEq' ⊢
    exact hPreEq'
  · have hNd : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸ hj)).isDup = false :=
      Bool.eq_false_iff.mpr hDup
    have hInfo := serializeTx_slot_info c wm sg ix pid S.slots.hB hj hNd
    dsimp only at hInfo
    have hSh : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hPtrEq : S.slots.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c wm sg) j := rfl
    have hHdr : SpanValid (S.slots.slotPtr j) 88 := ⟨by omega, by
      rw [hPtrEq]
      omega⟩
    have hLenEq : st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
      hMem.readU64_outside hHdr (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
    rw [hLenEq]
    exact hPreEq

private theorem pvSkipAccounts_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (S : Prefix n c wm sg ix pid) {st : SvmState}
    (hMem : MemStackOr S.slots.sPre st (fun _ => False)) (rem : Nat) :
    ∀ (i : Nat), i + rem ≤ wm.length →
      pvSkipAccounts (S.slots.slotPtr i) (UInt64.ofNat rem) st = .ok (S.slots.slotPtr (i + rem)) st := by
  have hWmLt : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    rw [TxSlotBundle.specs, txAccSpecs_length] at this
    exact this
  induction rem with
  | zero =>
    intro i _
    rw [pvSkipAccounts, dite_eq_right (by decide)]
    rfl
  | succ rem ih =>
    intro i hLe
    rw [pvSkipAccounts, dite_eq_left (u64_ofNat_succ_pos (by omega)),
      bind_ok (nextCursor_slot_mem S hMem (by omega)), u64_ofNat_succ_sub_one (by omega)]
    simpa only [show i + 1 + rem = i + (rem + 1) by omega] using ih (i + 1) (by omega)

private theorem mem_readU32_of_data {ba : ByteArray} {st : SvmState} {base : Ptr} {off : Nat}
    (hSzLt : ba.size < 2 ^ 64)
    (hData : ∀ k < ba.size, st.mem (base + UInt64.ofNat k) = byteArrayRead ba k)
    (hFit : off + 4 ≤ ba.size) :
    st.readU32 (base + UInt64.ofNat off) = byteArrayReadU32 ba off := by
  have hB (d : Nat) (hd : d < 4) :
      st.mem (base + UInt64.ofNat off + UInt64.ofNat d) = byteArrayRead ba (off + d) := by
    rw [u64_add_assoc, show UInt64.ofNat off + UInt64.ofNat d = UInt64.ofNat (off + d) from by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by
          rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega),
        UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
    exact hData (off + d) (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  have h0 := hB 0 (by decide)
  have h1 : st.mem (base + UInt64.ofNat off + 1) = byteArrayRead ba (off + 1) := hB 1 (by decide)
  have h2 : st.mem (base + UInt64.ofNat off + 2) = byteArrayRead ba (off + 2) := hB 2 (by decide)
  have h3 : st.mem (base + UInt64.ofNat off + 3) = byteArrayRead ba (off + 3) := hB 3 (by decide)
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem mem_readU64_of_data {ba : ByteArray} {st : SvmState} {base : Ptr} {off : Nat}
    (hSzLt : ba.size < 2 ^ 64)
    (hData : ∀ k < ba.size, st.mem (base + UInt64.ofNat k) = byteArrayRead ba k)
    (hFit : off + 8 ≤ ba.size) :
    st.readU64 (base + UInt64.ofNat off) = byteArrayReadU64 ba off := by
  have hAdd4 : base + UInt64.ofNat off + 4 = base + UInt64.ofNat (off + 4) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        change off + 4 < 2 ^ 64
        omega),
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold SvmState.readU64 byteArrayReadU64
  rw [hAdd4, mem_readU32_of_data hSzLt hData (by omega), mem_readU32_of_data hSzLt hData (by omega)]

private theorem mem_readPubkey_of_data {ba : ByteArray} {st : SvmState} {base : Ptr} {off : Nat}
    (hSzLt : ba.size < 2 ^ 64)
    (hData : ∀ k < ba.size, st.mem (base + UInt64.ofNat k) = byteArrayRead ba k)
    (hFit : off + 32 ≤ ba.size) :
    readPubkey st (base + UInt64.ofNat off) = byteArrayReadPubkey ba off := by
  have hStep (d : Nat) (hd : d ≤ 24) :
      base + UInt64.ofNat off + UInt64.ofNat d = base + UInt64.ofNat (off + d) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega),
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h8 : base + UInt64.ofNat off + 8 = base + UInt64.ofNat (off + 8) := hStep 8 (by decide)
  have h16 : base + UInt64.ofNat off + 16 = base + UInt64.ofNat (off + 16) := hStep 16 (by decide)
  have h24 : base + UInt64.ofNat off + 24 = base + UInt64.ofNat (off + 24) := hStep 24 (by decide)
  unfold readPubkey byteArrayReadPubkey
  rw [h8, h16, h24,
    mem_readU64_of_data hSzLt hData (by omega), mem_readU64_of_data hSzLt hData (by omega),
    mem_readU64_of_data hSzLt hData (by omega), mem_readU64_of_data hSzLt hData (by omega)]

private theorem pvMargin_eq (e oi raw mark bps lo : UInt64) :
    pvComputeMarginWithAdlFloor e oi raw mark bps lo = computeMarginWithAdlFloor e oi raw mark bps lo := by
  unfold pvComputeMarginWithAdlFloor computeMarginWithAdlFloor computeMarginReq
  split
  · rfl
  · simp only [bind_assoc]
    rfl

private theorem verifyLegMarketEntryKLoop_lax_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {st : SvmState} (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    {lp : Ptr} {L : Leg} (hL : Leg.read st lp = L) (hSide : L.side ≠ SIDE_FLAT)
    (hOpen : OpenCoreLegFresh c wm m hLenM L) :
    verifyLegMarketEntryKLoop (S.slots.slotPtr 11) lp (keyPtr (S.slots.slotPtr 10)) c.slot
      (UInt64.ofNat m) 0 st = .ok () st := by
  obtain ⟨_, _, _, ⟨kTgt, hKTgt⟩, hMktOwn, hMktSz, hMktMag, hEntryK, hPostOr, hMmReady, _⟩ := hOpen
  have hWmLt : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    rw [TxSlotBundle.specs, txAccSpecs_length] at this
    exact this
  have hNd (j : Nat) (hj : j < 11 + m) := S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  obtain ⟨_, hKey10, _, _, _, _⟩ := slot_info_mem S hMem (by omega) (hNd 10 (by omega))
  have hLMkt : readPubkey st (lp + LegOff.market) = L.market := by
    change (Leg.read st lp).market = L.market
    rw [hL]
  suffices ∀ (rem i : Nat), i + rem = m → i ≤ kTgt.val →
      verifyLegMarketEntryKLoop (S.slots.slotPtr (11 + i)) lp (keyPtr (S.slots.slotPtr 10)) c.slot
        (UInt64.ofNat rem) 0 st = .ok () st from
    this m 0 (Nat.zero_add m) (Nat.zero_le _)
  intro rem
  induction rem with
  | zero =>
    intro i hSum hLe
    omega
  | succ rem ih =>
    intro i hSum hLe
    have hiM : i < m := by omega
    have hPos : UInt64.ofNat (rem + 1) > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change 0 < rem + 1
      omega)
    obtain ⟨hMarkI, hKeyI, hOwnI, hLenI, hSpanI, hDataI⟩ :=
      slot_info_mem S hMem (by omega) (hNd (11 + i) (by omega))
    have hNonDupI : PercolatorVault.requireNonDup (S.slots.slotPtr (11 + i)) st = .ok () st := by
      unfold PercolatorVault.requireNonDup
      exact (bind_ok (rfl : rawLoadU8 _ st = _)).trans (require_succeeds _ _ _ (beq_iff_eq.mpr hMarkI))
    rw [verifyLegMarketEntryKLoop, dite_eq_left hPos, bind_ok hNonDupI]
    by_cases hEq : (wm[11 + i]'(by omega)).key = L.market
    · have hKeyEq : readPubkey st (keyPtr (S.slots.slotPtr (11 + i))) = readPubkey st (lp + LegOff.market) :=
        hKeyI.trans (hEq.trans hLMkt.symm)
      rw [bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKeyEq).symm, rfl⟩), ite_eq_left rfl]
      have hAcEq : c.acctOrEmpty (wm[11 + i]'(by omega)).key = c.acctOrEmpty L.market := congrArg c.acctOrEmpty hEq
      have hOwnEq : readPubkey st (ownerPtr (S.slots.slotPtr (11 + i))) =
          readPubkey st (keyPtr (S.slots.slotPtr 10)) :=
        hOwnI.trans ((congrArg ChainAcct.owner hAcEq).trans (hMktOwn.trans hKey10.symm))
      have hSzI : (c.acctOrEmpty (wm[11 + i]'(by omega)).key).data.size = Market.size.toNat :=
        (congrArg (fun a => a.data.size) hAcEq).trans hMktSz
      have hLenEq : st.readU64 (S.slots.slotPtr (11 + i) + ABI.accDataLenOffset) = MktOff.size := by
        rw [hLenI, hSzI]
        rfl
      have hSpanM : SpanValid (dataPtr (S.slots.slotPtr (11 + i))) Market.size := by
        rw [hSzI] at hSpanI
        exact hSpanI
      generalize hMDef : Market.readBytes (c.acctOrEmpty L.market).data = M at hMktMag hEntryK hPostOr hMmReady
      have hM : Market.read st (dataPtr (S.slots.slotPtr (11 + i))) = M := by
        rw [← hMDef, ← hAcEq]
        exact (((svm_codec Market) : TypedStructCodec Market).readBytes_eq hSpanM fun k hk =>
          (hDataI k (hSzI.symm ▸ hk)).symm).symm
      obtain ⟨e, hEffRun, hEffNat⟩ := effQtyCeil_ok_pure (L := L) (M := M) hSide st
      obtain ⟨rMm, hMmRun, hMmNat⟩ := computeMarginWithAdlFloor_ok_pure
        (eff := e) (oi := oiOf L M) (raw := rawOf L M) (mark := M.markPrice) (bps := M.mmBps) (floor := M.minMm)
        (hEffNat ▸ hMmReady.1) (hEffNat ▸ hMmReady.2.1) st
      have hMmEq : L.cachedMm = if L.rawBasis > 0 && rMm < M.minMm then M.minMm else rMm :=
        UInt64.toNat_inj.mp (hMmReady.2.2.trans (newMargin_toNat hEffNat hMmNat (by simp [hSide])).symm)
      have hPick (x y : UInt64) :
          st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) +
            if st.readU8 (lp + LegOff.side) == SIDE_LONG then x else y) =
          if L.side == SIDE_LONG then st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + x)
          else st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + y) := by
        change st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + if (Leg.read st lp).side == SIDE_LONG then x else y) = _
        rw [hL]
        split
        · rfl
        · rfl
      have hOrCond : (M.lastOracleSlot != c.slot || L.postOracle == 1) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
        exact (Classical.em _).elim (fun h => Or.inr (hPostOr h)) Or.inl
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hOwnEq).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLenEq))).trans ?_
      refine (bind_ok (rfl : loadU32 _ _ st = _)).trans ?_
      have hMagSt : st.readU32 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.magic) = MAGIC_MARKET := by
        change (Market.read st _).magic = MAGIC_MARKET
        rw [hM]
        exact hMktMag
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMagSt))).trans ?_
      refine (bind_ok (rfl : loadU8 lp LegOff.side st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 lp LegOff.entryK st = _)).trans ?_
      have hEntEq : st.readU64 (lp + LegOff.entryK) =
          st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) +
            if st.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort) := by
        rw [hPick]
        change (Leg.read st lp).entryK =
          if L.side == SIDE_LONG then (Market.read st _).kLong else (Market.read st _).kShort
        rw [hL, hM]
        exact hEntryK
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hEntEq))).trans ?_
      refine (bind_ok (rfl : loadU64 _ MktOff.lastOracleSlot st = _)).trans ?_
      refine (bind_ok (rfl : loadU8 _ MktOff.status st = _)).trans ?_
      have hLax : ((0 : UInt8) == 1 || ((0 : UInt8) == 2 &&
          st.readU8 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.status) == STATUS_ACTIVE)) = false := by simp
      rw [ite_eq_right (by
        rw [hLax]
        decide)]
      refine (bind_ok (rfl : loadU8 lp LegOff.postOracle st = _)).trans ?_
      have hOrSt : (st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.lastOracleSlot) != c.slot ||
          st.readU8 (lp + LegOff.postOracle) == 1) = true := by
        change ((Market.read st _).lastOracleSlot != c.slot || (Leg.read st lp).postOracle == 1) = true
        rw [hM, hL]
        exact hOrCond
      refine (bind_ok (require_succeeds _ _ _ hOrSt)).trans ?_
      refine (bind_ok (rfl : loadU64 lp LegOff.rawBasis st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ _ st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ MktOff.markPrice st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ MktOff.mmBps st = _)).trans ?_
      refine (bind_ok (rfl : loadU64 _ MktOff.minMm st = _)).trans ?_
      have hRawB : st.readU64 (lp + LegOff.rawBasis) = L.rawBasis := by
        change (Leg.read st lp).rawBasis = L.rawBasis
        rw [hL]
      have hOi : st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) +
          if st.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.oiLong else MktOff.oiShort) = oiOf L M := by
        rw [hPick]
        change (if L.side == SIDE_LONG then (Market.read st _).oiLong else (Market.read st _).oiShort) = _
        rw [hM]
        simp only [oiOf, beq_iff_eq]
      have hRawS : st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) +
          if st.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort) =
          rawOf L M := by
        rw [hPick]
        change (if L.side == SIDE_LONG then (Market.read st _).rawBasisLong else (Market.read st _).rawBasisShort) = _
        rw [hM]
        simp only [rawOf, beq_iff_eq]
      have hMarkP : st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.markPrice) = M.markPrice := by
        change (Market.read st _).markPrice = M.markPrice
        rw [hM]
      have hMmBps : st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.mmBps) = M.mmBps := by
        change (Market.read st _).mmBps = M.mmBps
        rw [hM]
      have hMinMm : st.readU64 (dataPtr (S.slots.slotPtr (11 + i)) + MktOff.minMm) = M.minMm := by
        change (Market.read st _).minMm = M.minMm
        rw [hM]
      rw [hRawB, hOi, hRawS, hMarkP, hMmBps, hMinMm]
      simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
      refine (bind_ok (show (if rawOf L M == 0 then SolanaM.pure 0
          else if oiOf L M >= rawOf L M then SolanaM.pure L.rawBasis
          else LeanSVM.Math.mulDiv64Ceil L.rawBasis (oiOf L M) (rawOf L M)) st = SvmStep.ok e st from hEffRun)).trans ?_
      rw [pvMargin_eq]
      refine (bind_ok hMmRun).trans ?_
      refine (bind_ok (rfl : loadU64 lp LegOff.cachedMm st = _)).trans ?_
      have hCmm : st.readU64 (lp + LegOff.cachedMm) =
          if L.rawBasis > 0 && rMm < M.minMm then M.minMm else rMm := by
        change (Leg.read st lp).cachedMm = _
        rw [hL]
        exact hMmEq
      exact (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hCmm))).trans rfl
    · have hKeyNe : readPubkey st (keyPtr (S.slots.slotPtr (11 + i))) ≠ readPubkey st (lp + LegOff.market) :=
        fun h => hEq (hKeyI.symm.trans (h.trans hLMkt))
      have hNe : i ≠ kTgt.val := fun h => hEq (h ▸ hKTgt)
      rw [bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hKeyNe).symm, rfl⟩), ite_eq_right (by decide),
        bind_ok (nextCursor_slot_mem S hMem (by omega)), u64_ofNat_succ_sub_one (by omega)]
      exact ih (i + 1) (by omega) (by omega)

private theorem scan_open_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {st : SvmState} (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    (hSpan5 : SpanValid (dataPtr (S.slots.slotPtr 5)) PflOff.size)
    (hData5 : ∀ off : Nat, off < PflOff.size.toNat →
      st.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data off)
    {mCtx : Ptr}
    (hOpenLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      OpenCoreLegFresh c wm m hLenM L ∧
      st.readU64 (mCtx + 0) = S.slots.slotPtr 11 ∧
      st.readU64 (mCtx + 8) = keyPtr (S.slots.slotPtr 10) ∧
      st.readU64 (mCtx + 16) = UInt64.ofNat m)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64) :
    scanPvPflPosPnlLoop (dataPtr (S.slots.slotPtr 5)) mCtx c.slot 0 0 0 st =
      .ok (UInt64.ofNat (TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key))) st := by
  let pfl := c.acctOrEmpty (wm[5]'(by omega)).key
  let due (i : Nat) := if (legOf pfl i).active = 0 then 0 else (legOf pfl i).posPnl.toNat
  let pnl := UInt64.ofNat (TypedChainComposition.legSum Leg.posPnl pfl)
  have hPnlNat : pnl.toNat = TypedChainComposition.legSum Leg.posPnl pfl := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPnlFit]
  have hSumEq : ((List.range' 0 8).map due).sum = pnl.toNat := by
    rw [hPnlNat]
    rfl
  suffices ∀ (n : Nat) (i b : UInt64), i.toNat + n = 8 →
      b.toNat + ((List.range' i.toNat n).map due).sum = pnl.toNat →
      scanPvPflPosPnlLoop (dataPtr (S.slots.slotPtr 5)) mCtx c.slot i b 0 st = .ok pnl st from
    this 8 0 0 rfl (by simpa only [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] using hSumEq)
  intro n
  induction n with
  | zero =>
    intro i b hCnt hSum
    have hEq : b = pnl := UInt64.toNat_inj.mp (by simpa using hSum)
    rw [scanPvPflPosPnlLoop, dite_eq_right (fun h => absurd (UInt64.lt_iff_toNat_lt.mp h)
      (show ¬ i.toNat < 8 by omega)), hEq]
    rfl
  | succ n ih =>
    intro i b hCnt hSum
    have ht : i.toNat < 8 := by omega
    have hLt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr ht
    have hNext : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by
      change i.toNat + 1 < 2 ^ 64
      omega)
    let lp := dataPtr (S.slots.slotPtr 5) + PflOff.headerSize + i * PflOff.legStride
    have hOffEq : (PflOff.headerSize + i * PflOff.legStride).toNat = portfolioLayout.slotOffNat i.toNat := by
      have hF := (by decide : ∀ k : Fin 8,
        (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride).toNat = portfolioLayout.slotOffNat k.val)
        ⟨i.toNat, ht⟩
      simpa only [UInt64.ofNat_toNat] using hF
    have hSpanL : SpanValid lp Leg.size :=
      portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hSpan5) ht
    have hL : Leg.read st lp = legOf pfl i.toNat := by
      rw [legOf_eq]
      exact (((svm_codec Leg) : TypedStructCodec Leg).readBytes_eq hSpanL fun k hk => by
        change k < Leg.size.toNat at hk
        have hLegSz : Leg.size.toNat = 104 := rfl
        have hPflSzN : PflOff.size.toNat = 976 := rfl
        rw [byteArrayRead_sliceBytes _ _ _ _ hk, ← hOffEq]
        have hSlotBnd : portfolioLayout.slotOffNat i.toNat ≤ 872 :=
          (by decide : ∀ x : Fin 8, portfolioLayout.slotOffNat x.val ≤ 872) ⟨i.toNat, ht⟩
        have hOffAdd : (PflOff.headerSize + i * PflOff.legStride + UInt64.ofNat k).toNat =
            (PflOff.headerSize + i * PflOff.legStride).toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
        have hPtr : lp + UInt64.ofNat k =
            dataPtr (S.slots.slotPtr 5) +
              UInt64.ofNat (PflOff.headerSize + i * PflOff.legStride + UInt64.ofNat k).toNat := by
          simp only [lp, UInt64.ofNat_toNat, u64_add_assoc]
        rw [hPtr, ← hOffAdd]
        exact (hData5 _ (by omega)).symm).symm
    simp only [List.range', List.map_cons, List.sum_cons] at hSum
    rw [scanPvPflPosPnlLoop, dite_eq_left hLt, bind_ok (rfl : loadU8 lp LegOff.active st = _)]
    have hActSt : st.readU8 (lp + LegOff.active) = (legOf pfl i.toNat).active := by
      change (Leg.read st lp).active = _
      rw [hL]
    rw [hActSt]
    by_cases hAct : (legOf pfl i.toNat).active = 0
    · simp only [hAct, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hDue0 : due i.toNat = 0 := ite_eq_left hAct
      exact ih (i + 1) b (by omega) (by
        rw [hNext]
        omega)
    · have hActT : ((legOf pfl i.toNat).active != 0) = true := bne_iff_ne.mpr hAct
      simp only [hActT, ↓reduceIte]
      have hDue : due i.toNat = (legOf pfl i.toNat).posPnl.toNat := ite_eq_right hAct
      have hFitP : b.toNat + (legOf pfl i.toNat).posPnl.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (by omega) pnl.toNat_lt
      have hSideSt : st.readU8 (lp + LegOff.side) = (legOf pfl i.toNat).side := by
        change (Leg.read st lp).side = _
        rw [hL]
      have hTail : (loadU64 lp LegOff.posPnl >>= fun p => checkedAdd64 b p >>= fun acc' =>
          scanPvPflPosPnlLoop (dataPtr (S.slots.slotPtr 5)) mCtx c.slot (i + 1) acc' 0) st = .ok pnl st := by
        have hPnlSt : st.readU64 (lp + LegOff.posPnl) = (legOf pfl i.toNat).posPnl := by
          change (Leg.read st lp).posPnl = _
          rw [hL]
        refine (bind_ok (rfl : loadU64 lp LegOff.posPnl st = _)).trans ?_
        rw [hPnlSt]
        refine (bind_ok (checkedAdd64_succeeds _ _ st hFitP)).trans ?_
        exact ih (i + 1) (b + (legOf pfl i.toNat).posPnl) (by omega) (by
          rw [u64_add_toNat_noWrap hFitP, hNext]
          omega)
      refine (bind_ok (rfl : loadU8 lp LegOff.side st = _)).trans ?_
      rw [hSideSt]
      by_cases hFlat : (legOf pfl i.toNat).side = SIDE_FLAT
      · simp only [hFlat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hTail
      · have hFlatT : ((legOf pfl i.toNat).side != SIDE_FLAT) = true := bne_iff_ne.mpr hFlat
        simp only [hFlatT, ↓reduceIte]
        obtain ⟨hOpen, hCtx0, hCtx8, hCtx16⟩ := hOpenLegs i.toNat ht hAct hFlat
        have hReflSt : st.readU64 (lp + LegOff.lastRefreshSlot) = c.slot := by
          change (Leg.read st lp).lastRefreshSlot = c.slot
          rw [hL]
          exact hOpen.1
        have hBkSt : st.readU8 (lp + LegOff.bankruptMark) = 0 := by
          change (Leg.read st lp).bankruptMark = 0
          rw [hL]
          exact hOpen.2.1
        refine (bind_ok (rfl : loadU64 lp LegOff.lastRefreshSlot st = _)).trans ?_
        refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hReflSt))).trans ?_
        refine (bind_ok (rfl : loadU8 lp LegOff.bankruptMark st = _)).trans ?_
        refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hBkSt))).trans ?_
        refine (bind_ok (rfl : loadU64 mCtx 0 st = _)).trans ?_
        refine (bind_ok (rfl : loadU64 mCtx 8 st = _)).trans ?_
        refine (bind_ok (rfl : loadU64 mCtx 16 st = _)).trans ?_
        rw [hCtx0, hCtx8, hCtx16]
        exact (bind_ok (verifyLegMarketEntryKLoop_lax_ok S hLenM hMem hL hFlat hOpen)).trans hTail

private theorem loadFreshPvNav_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {st : SvmState} (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    (hKey : readPubkey st (keyPtr (S.slots.slotPtr 5)) =
      readPubkey st (dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio))
    (hOwn : readPubkey st (ownerPtr (S.slots.slotPtr 5)) = readPubkey st (keyPtr (S.slots.slotPtr 10)))
    (hLen : st.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size)
    (hP : PortfolioHeader.read st (dataPtr (S.slots.slotPtr 5)) =
      PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data)
    (hSpan5 : SpanValid (dataPtr (S.slots.slotPtr 5)) PflOff.size)
    (hData5 : ∀ off : Nat, off < PflOff.size.toNat →
      st.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data off)
    (magP : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO)
    {mCtx : Ptr}
    (hOpenLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      OpenCoreLegFresh c wm m hLenM L ∧
      st.readU64 (mCtx + 0) = S.slots.slotPtr 11 ∧
      st.readU64 (mCtx + 8) = keyPtr (S.slots.slotPtr 10) ∧
      st.readU64 (mCtx + 16) = UInt64.ofNat m)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hNavFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
      TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64) :
    loadFreshPvNav (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx c.slot 0 st = .ok
      ((PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm,
       (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm +
        UInt64.ofNat (TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key))) st := by
  have hMag : st.readU32 (dataPtr (S.slots.slotPtr 5) + PflOff.magic) = MAGIC_PORTFOLIO := by
    change (PortfolioHeader.read st _).magic = MAGIC_PORTFOLIO
    rw [hP]
    exact magP
  have hCap : st.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.capital) =
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital := by
    change (PortfolioHeader.read st _).capital = _
    rw [hP]
  have hLk : st.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.totalLockedMm) =
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm := by
    change (PortfolioHeader.read st _).totalLockedMm = _
    rw [hP]
  unfold loadFreshPvNav
  refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKey).symm, rfl⟩)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hOwn).symm, rfl⟩)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen))).trans ?_
  refine (bind_ok (rfl : loadU32 _ _ st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMag))).trans ?_
  refine (bind_ok (scan_open_ok S hLenM hMem hSpan5 hData5 hOpenLegs hPnlFit)).trans ?_
  refine (bind_ok (rfl : loadU64 _ PflOff.capital st = _)).trans ?_
  refine (bind_ok (rfl : loadU64 _ PflOff.totalLockedMm st = _)).trans ?_
  rw [hCap, hLk]
  refine (bind_ok (checkedAdd64_succeeds _ _ st hCapFit)).trans ?_
  refine (bind_ok (checkedAdd64_succeeds _ _ st (by
    rw [u64_add_toNat_noWrap hCapFit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPnlFit]
    exact hNavFit))).trans rfl

theorem withdrawClock_idle_tail {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {s1 : SvmState} (hMemPre1 : MemStackOr S.slots.sPre s1 (fun _ => False))
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio = (wm[5]'(by omega)).key)
    (magP : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO)
    (hIm0 : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0)
    (hFlatLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side = SIDE_FLAT)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hNavFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
      TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hS1Lo : 1297 ≤ s1.stackSp.toNat) (hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mktStart : UInt64) :
    let mCtx := s1.stackSp - 24
    let s2a : SvmState := { s1 with stackSp := mCtx }
    let nMktU := UInt64.ofNat wm.length - 1 - 10
    let s2 := ((s2a.writeU64 (mCtx + 0) mktStart).writeU64 (mCtx + 8) (keyPtr (S.slots.slotPtr 10))).writeU64
      (mCtx + 16) nMktU
    MemStackOr s1 s2 (fun _ => False) ∧
    (do
      let mCtx' ← stackAlloc 24
      storeU64 mCtx' 0 mktStart
      storeU64 mCtx' 8 (keyPtr (S.slots.slotPtr 10))
      storeU64 mCtx' 16 nMktU
      let loadedCount ← loadU64 mCtx' 16
      SolanaM.require ((0 : UInt64) == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
      let nMkts := if (0 : UInt64) == 0 then UInt64.ofNat wm.length - 11 else loadedCount
      SolanaM.require (UInt64.ofNat wm.length >= 11 + nMkts) Err.notEnoughAccountKeys
      let _ ← loadFreshPvNav (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx' c.slot
      pvCheckDepositSpotAligned (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx' true
      pure c.slot) s1 = .ok c.slot s2 := by
  let mCtx := s1.stackSp - 24
  let s2a : SvmState := { s1 with stackSp := mCtx }
  let nMktU := UInt64.ofNat wm.length - 1 - 10
  let s2 := ((s2a.writeU64 (mCtx + 0) mktStart).writeU64 (mCtx + 8) (keyPtr (S.slots.slotPtr 10))).writeU64
    (mCtx + 16) nMktU
  have hMem12 : MemStackOr s1 s2 (fun _ => False) :=
    memStackOr_mCtx_writes (by omega) hS1Hi mktStart (keyPtr (S.slots.slotPtr 10)) nMktU
  have hMemPre2 : MemStackOr S.slots.sPre s2 (fun _ => False) := hMemPre1.trans_same hMem12
  obtain ⟨hKey2, hOwn2, hLen2, _, _, hP2, hSpan5, hData5⟩ := base_slot_reads S hLenM hMemPre2 hSzV hSzP hOwnP hVPfl
  have hPreIm2 : s2.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) = 0 := by
    change (PortfolioHeader.read s2 _).totalIm = 0
    rw [hP2]
    exact hIm0
  have hWmLt64 : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    rw [TxSlotBundle.specs, txAccSpecs_length] at this
    exact this
  have hEnoughOk : decide (UInt64.ofNat wm.length ≥ 11 + (UInt64.ofNat wm.length - 11)) = true := by
    refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
    have h11 : (UInt64.ofNat wm.length - 11).toNat = wm.length - 11 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
          change 11 ≤ _
          omega)),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
      rfl
    rw [u64_add_toNat_noWrap (by
        rw [h11]
        change 11 + _ < _
        omega),
      h11, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
    change 11 + (wm.length - 11) ≤ wm.length
    omega
  have hNav2 := loadFreshPvNav_ok S hLenM hMemPre2 hKey2 hOwn2 hLen2 hP2 hSpan5 hData5 magP
    (mCtx := mCtx) (fun i hi hA hS => absurd (hFlatLegs i hi hA) hS) hPnlFit hCapFit hNavFit
  have hSpot2 : pvCheckDepositSpotAligned (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
      (S.slots.slotPtr 10) mCtx true s2 = .ok () s2 := by
    unfold pvCheckDepositSpotAligned
    refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s2 = _)).trans ?_
    rw [hPreIm2]
    rfl
  refine ⟨hMem12, ?_⟩
  refine (bind_ok (rfl : stackAlloc 24 s1 = .ok mCtx s2a)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 0 mktStart s2a = _)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 8 (keyPtr (S.slots.slotPtr 10)) _ = _)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 16 nMktU _ = .ok () s2)).trans ?_
  refine (bind_ok (rfl : loadU64 mCtx 16 s2 = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hEnoughOk)).trans ?_
  refine (bind_ok hNav2).trans ?_
  refine (bind_ok hSpot2).trans rfl

private theorem findAmmMarketSlot_ok {ammData mid nAllowed : UInt64} {st : SvmState}
    {sIdx : Nat} (hLt : sIdx < nAllowed.toNat) (hLe8 : nAllowed.toNat ≤ 8)
    (hHit : st.readU64 (ammData + (OracleAmmMatcher.AmmOff.allowedMarkets + UInt64.ofNat sIdx * 8)) = mid)
    (hMiss : ∀ j < sIdx,
      st.readU64 (ammData + (OracleAmmMatcher.AmmOff.allowedMarkets + UInt64.ofNat j * 8)) ≠ mid) :
    OracleAmmMatcher.findAmmMarketSlotLoop ammData mid 0 nAllowed st = .ok (UInt64.ofNat sIdx) st := by
  suffices ∀ (rem j : Nat), j + rem = nAllowed.toNat → j ≤ sIdx →
      OracleAmmMatcher.findAmmMarketSlotLoop ammData mid (UInt64.ofNat j) nAllowed st =
        .ok (UInt64.ofNat sIdx) st from
    this nAllowed.toNat 0 (Nat.zero_add _) (Nat.zero_le _)
  intro rem
  induction rem with
  | zero =>
    intro j hSum hLe
    omega
  | succ rem ih =>
    intro j hSum hLe
    have hjLt : UInt64.ofNat j < nAllowed := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
    rw [OracleAmmMatcher.findAmmMarketSlotLoop, dite_eq_left hjLt, bind_ok (rfl : loadU64 _ _ st = _)]
    by_cases hEq : j = sIdx
    · subst hEq
      rw [hHit, beq_self_eq_true, ite_eq_left rfl]
      rfl
    · have hNe := hMiss j (by omega)
      rw [beq_false_of_ne hNe, ite_eq_right (by decide)]
      have hNext : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            change j + 1 < 2 ^ 64
            omega),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hNext]
      exact ih (j + 1) (by omega) (by omega)

private theorem pythScale_ok {rawPrice rawConf : UInt64} {rawExpo : UInt32} {feedP feedC : UInt64}
    {st : SvmState} (hScale : pythScaleOk rawPrice rawConf rawExpo feedP feedC) :
    (if (rawExpo &&& 0x80000000) != 0 then
      let negExp := (0 - rawExpo).toUInt64
      do
        let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
        let cE6 ← OracleAdapter.scaleU64ToE6Ceil rawConf negExp
        SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        return (pE6, cE6)
    else
      let posExp := rawExpo.toUInt64
      do
        SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
        let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
        let pE6 := rawPrice * mult
        let cE6 := rawConf * mult
        SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
        return (pE6, cE6)) st = .ok (feedP, feedC) st := by
  unfold pythScaleOk at hScale
  by_cases hNeg : ((rawExpo &&& 0x80000000) != 0) = true
  · simp only [hNeg, ↓reduceIte] at hScale ⊢
    obtain ⟨hLe18, hCases, hPos, hMax⟩ := hScale
    have hP : OracleAdapter.scaleU64ToE6 rawPrice (0 - rawExpo).toUInt64 st = .ok feedP st ∧
        OracleAdapter.scaleU64ToE6Ceil rawConf (0 - rawExpo).toUInt64 st = .ok feedC st := by
      let negExp := (0 - rawExpo).toUInt64
      by_cases hEq6 : (negExp == 6) = true
      · simp only [negExp] at hEq6
        simp only [hEq6, ↓reduceIte] at hCases
        have hNotGt : ¬ ((0 - rawExpo).toUInt64 > 6) := by
          have := beq_iff_eq.mp hEq6
          rw [this]
          decide
        unfold OracleAdapter.scaleU64ToE6 OracleAdapter.scaleU64ToE6Ceil
        constructor
        · refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
          simp only [hEq6, ↓reduceIte, hCases.1]
          rfl
        · refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
          rw [ite_eq_right hNotGt]
          unfold OracleAdapter.scaleU64ToE6
          refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
          simp only [hEq6, ↓reduceIte, hCases.2]
          rfl
      · simp only [negExp] at hEq6
        simp only [hEq6, Bool.false_eq_true, ↓reduceIte] at hCases
        by_cases hGt6 : (0 - rawExpo).toUInt64 > 6
        · simp only [hGt6, ↓reduceIte] at hCases
          unfold OracleAdapter.scaleU64ToE6 OracleAdapter.scaleU64ToE6Ceil
          constructor
          · refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
            simp only [hEq6, Bool.false_eq_true, hGt6, ↓reduceIte, hCases.1]
            rfl
          · refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
            simp only [hGt6, ↓reduceIte, hCases.2]
            rfl
        · simp only [hGt6, ↓reduceIte] at hCases
          obtain ⟨hFp, hFpDiv, hFc, hFcDiv⟩ := hCases
          unfold OracleAdapter.scaleU64ToE6 OracleAdapter.scaleU64ToE6Ceil
          have hScaleOne (v out : UInt64)
              (hOut : out = v * OracleAdapter.pow10Loop 1 (6 - (0 - rawExpo).toUInt64))
              (hDiv : out / OracleAdapter.pow10Loop 1 (6 - (0 - rawExpo).toUInt64) = v) :
              OracleAdapter.scaleU64ToE6 v (0 - rawExpo).toUInt64 st = .ok out st := by
            unfold OracleAdapter.scaleU64ToE6
            refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
            simp only [hEq6, Bool.false_eq_true, hGt6, ↓reduceIte]
            refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr (hOut ▸ hDiv)))).trans ?_
            rw [← hOut]
            rfl
          refine ⟨hScaleOne rawPrice feedP hFp hFpDiv, ?_⟩
          refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe18))).trans ?_
          rw [ite_eq_right hGt6]
          exact hScaleOne rawConf feedC hFc hFcDiv
    have hBnd : (decide (feedP > 0) && decide (feedP ≤ MAX_PRICE)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hPos, decide_eq_true hMax⟩
    exact (bind_ok hP.1).trans ((bind_ok hP.2).trans ((bind_ok (require_succeeds _ _ _ hBnd)).trans rfl))
  · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hScale ⊢
    obtain ⟨hLe6, hFp, hFc, hFpDiv, hFpPos, hFpMax, hFcDiv⟩ := hScale
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hLe6))).trans ?_
    have hPOk : (rawPrice * OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) /
        OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) == rawPrice &&
        decide (rawPrice * OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) > 0) &&
        decide (rawPrice * OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) ≤ MAX_PRICE)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ← hFp]
      exact ⟨⟨hFpDiv, hFpPos⟩, hFpMax⟩
    have hCOk : (rawConf == 0 ||
        rawConf * OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) /
        OracleAdapter.pow10Loop 1 (rawExpo.toUInt64 + 6) == rawConf) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, ← hFc]
      exact hFcDiv
    refine (bind_ok (require_succeeds _ _ _ hPOk)).trans ((bind_ok (require_succeeds _ _ _ hCOk)).trans ?_)
    rw [← hFp, ← hFc]
    rfl

private theorem pvDepositPairAligned_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) (hLenEq : wm.length = 12 + 2 * m)
    {st : SvmState} (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hData0 : ∀ off < PvOff.size.toNat,
      st.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data off)
    (hAmmSz : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
    (hAmmData : ∀ off < OracleAmmMatcher.AmmOff.size.toNat,
      st.mem (dataPtr (S.slots.slotPtr (11 + m)) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data off)
    (k : Fin m) (hSpot : MarketSpotReady c wm m hLenM hLenEq k) :
    pvDepositPairAligned (dataPtr (S.slots.slotPtr 0)) (dataPtr (S.slots.slotPtr (11 + m)))
      (S.slots.slotPtr 10) (S.slots.slotPtr (11 + k.val)) (S.slots.slotPtr (12 + m + k.val))
      c.slot c.unixTimestamp true st = .ok () st := by
  have hNd (j : Nat) (hj : j < 11 + m) := S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  obtain ⟨_, hKey10, _, _, _, _⟩ := slot_info_mem S hMem (by omega) (hNd 10 (by omega))
  obtain ⟨hMarkM, _, hOwnM, hLenMkt, hSpanM0, hDataM⟩ :=
    slot_info_mem S hMem (by omega) (hNd (11 + k.val) (by omega))
  obtain ⟨⟨hMktOwn, hMktSz, hMktMag, hMktDex, hBranch⟩, hFeedFreshOfAct⟩ := hSpot
  have hNonDupM : PercolatorVault.requireNonDup (S.slots.slotPtr (11 + k.val)) st = .ok () st := by
    unfold PercolatorVault.requireNonDup
    exact (bind_ok (rfl : rawLoadU8 _ st = _)).trans (require_succeeds _ _ _ (beq_iff_eq.mpr hMarkM))
  have hOwnEq : readPubkey st (ownerPtr (S.slots.slotPtr (11 + k.val))) =
      readPubkey st (keyPtr (S.slots.slotPtr 10)) :=
    hOwnM.trans (hMktOwn.trans hKey10.symm)
  have hLenEqM : st.readU64 (S.slots.slotPtr (11 + k.val) + ABI.accDataLenOffset) = MktOff.size := by
    rw [hLenMkt, hMktSz]
    rfl
  have hSpanM : SpanValid (dataPtr (S.slots.slotPtr (11 + k.val))) Market.size := by
    rw [hMktSz] at hSpanM0
    exact hSpanM0
  have hMRead : Market.read st (dataPtr (S.slots.slotPtr (11 + k.val))) =
      Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data :=
    (((svm_codec Market) : TypedStructCodec Market).readBytes_eq hSpanM fun off hoff =>
      (hDataM off (hMktSz.symm ▸ hoff)).symm).symm
  have hMagSt : st.readU32 (dataPtr (S.slots.slotPtr (11 + k.val)) + MktOff.magic) = MAGIC_MARKET := by
    change (Market.read st _).magic = MAGIC_MARKET
    rw [hMRead]
    exact hMktMag
  have hVDex : readPubkey st (dataPtr (S.slots.slotPtr 0) + PvOff.dex) =
      byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.dex.toNat :=
    mem_readPubkey_of_data (by
      rw [hSzV]
      decide) (fun off hoff => hData0 off (hSzV ▸ hoff)) (by
      rw [hSzV]
      decide)
  have hDexEq : readPubkey st (dataPtr (S.slots.slotPtr (11 + k.val)) + MktOff.dex) =
      readPubkey st (dataPtr (S.slots.slotPtr 0) + PvOff.dex) := by
    rw [hVDex]
    change (Market.read st _).dex = _
    rw [hMRead]
    exact hMktDex
  have hStatSt : st.readU8 (dataPtr (S.slots.slotPtr (11 + k.val)) + MktOff.status) =
      (Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data).status := by
    change (Market.read st _).status = _
    rw [hMRead]
  unfold pvDepositPairAligned
  refine (bind_ok hNonDupM).trans ?_
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hOwnEq).symm, rfl⟩)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLenEqM))).trans ?_
  refine (bind_ok (rfl : loadU32 _ MktOff.magic st = _)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMagSt))).trans ?_
  refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hDexEq).symm, rfl⟩)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (rfl : loadU8 _ MktOff.status st = _)).trans ?_
  rw [hStatSt]
  rcases hBranch with hWd | hRes | hActBranch
  · rw [hWd]
    rfl
  · rw [hRes]
    rfl
  · obtain ⟨hStatAct, hNAlGe, hNAlLe, ⟨sIdx, hSIdxHit, hSIdxMiss, hFType, hPinFid, hFKey, hFOwn,
        hFMinSz, hFDisc, hFVer, hRpPos, hRpSign, hPtSign, hTsSign, hFreshTs, hPostSl,
        ⟨feedP, feedC, hScale, hMaxCFit, hFcLe, hMarkEq⟩⟩⟩ := hActBranch
    have hFeedFresh := hFeedFreshOfAct hStatAct
    rw [hStatAct]
    have hNotWd : (STATUS_ACTIVE == STATUS_WINDDOWN || STATUS_ACTIVE == STATUS_RESOLVED) = false := by decide
    rw [ite_eq_right (by
      rw [hNotWd]
      decide)]
    refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
    have hNdF := txAccSpecs_isDup_false_of_fresh c wm sg (idx := 12 + m + k.val) (by omega) hFeedFresh
    obtain ⟨hMarkF, hKeyF, hOwnF, hLenF, hSpanF, hDataF⟩ := slot_info_mem S hMem (by omega) hNdF
    have hFeedSzLt : (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (S.bounds.2.1 (wm[12 + m + k.val]'(by omega)) (List.getElem_mem (by omega)))
    have hNonDupF : PercolatorVault.requireNonDup (S.slots.slotPtr (12 + m + k.val)) st = .ok () st := by
      unfold PercolatorVault.requireNonDup
      exact (bind_ok (rfl : rawLoadU8 _ st = _)).trans (require_succeeds _ _ _ (beq_iff_eq.mpr hMarkF))
    refine (bind_ok hNonDupF).trans ?_
    refine (bind_ok (rfl : loadU64 _ MktOff.marketId st = _)).trans ?_
    refine (bind_ok (rfl : loadU8 _ OracleAmmMatcher.AmmOff.allowedCount st = _)).trans ?_
    have hMidSt : st.readU64 (dataPtr (S.slots.slotPtr (11 + k.val)) + MktOff.marketId) =
        (Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data).marketId := by
      change (Market.read st _).marketId = _
      rw [hMRead]
    have hAlCntSt : st.readU8 (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.allowedCount) =
        byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          OracleAmmMatcher.AmmOff.allowedCount.toNat :=
      hAmmData OracleAmmMatcher.AmmOff.allowedCount.toNat (by decide)
    rw [hMidSt, hAlCntSt]
    have hAlOk : (decide (1 ≤ (byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
        OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64) &&
        decide ((byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
        OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64 ≤ MAX_LEGS)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hNAlGe, decide_eq_true hNAlLe⟩
    refine (bind_ok (require_succeeds _ _ _ hAlOk)).trans ?_
    have hNAlLe8 : ((byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
        OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64).toNat ≤ 8 :=
      UInt64.le_iff_toNat_le.mp hNAlLe
    have hAmmSzLt : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size < 2 ^ 64 := by
      rw [hAmmSz]
      decide
    have hAmmDataEq : ∀ off < (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size,
        st.mem (dataPtr (S.slots.slotPtr (11 + m)) + UInt64.ofNat off) =
          byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data off :=
      fun off hoff => hAmmData off (hAmmSz ▸ hoff)
    have hMktSlotOff (j : Nat) (hj : j < 8) :
        OracleAmmMatcher.AmmOff.allowedMarkets + UInt64.ofNat j * 8 =
          UInt64.ofNat (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + j * 8) := by
      have hF := (by decide : ∀ x : Fin 8,
        OracleAmmMatcher.AmmOff.allowedMarkets + UInt64.ofNat x.val * 8 =
          UInt64.ofNat (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + x.val * 8)) ⟨j, hj⟩
      exact hF
    have hAmmRdU64 (j : Nat) (hj : j < 8) :
        st.readU64 (dataPtr (S.slots.slotPtr (11 + m)) +
          (OracleAmmMatcher.AmmOff.allowedMarkets + UInt64.ofNat j * 8)) =
        byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + j * 8) := by
      rw [hMktSlotOff j hj]
      exact mem_readU64_of_data hAmmSzLt hAmmDataEq (by
        rw [hAmmSz]
        have : OracleAmmMatcher.AmmOff.allowedMarkets.toNat = 176 := rfl
        have : OracleAmmMatcher.AmmOff.size.toNat = 1856 := rfl
        omega)
    have hFindSlot := findAmmMarketSlot_ok (ammData := dataPtr (S.slots.slotPtr (11 + m)))
      (mid := (Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data).marketId)
      (nAllowed := (byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
        OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64)
      (sIdx := sIdx.val) sIdx.isLt hNAlLe8
      ((hAmmRdU64 sIdx.val (by omega)).trans hSIdxHit)
      (fun j hj => (hAmmRdU64 j (by omega)).symm ▸ hSIdxMiss j hj)
    refine (bind_ok hFindSlot).trans ?_
    have hSIdxLt : UInt64.ofNat sIdx.val <
        (byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64 :=
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact sIdx.isLt)
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hSIdxLt))).trans ?_
    have hSIdx8 : sIdx.val < 8 := by omega
    let sOff : Nat := OracleAmmMatcher.AmmOff.slotsBase.toNat + sIdx.val * OracleAmmMatcher.AmmOff.slotStride.toNat
    have hSPtrEq (o : UInt64) (ho : o.toNat < 184) :
        dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + o =
        dataPtr (S.slots.slotPtr (11 + m)) + UInt64.ofNat (sOff + o.toNat) := by
      have hBase : OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride = UInt64.ofNat sOff := by
        have hF := (by decide : ∀ x : Fin 8,
          OracleAmmMatcher.AmmOff.slotsBase + UInt64.ofNat x.val * OracleAmmMatcher.AmmOff.slotStride =
            UInt64.ofNat (OracleAmmMatcher.AmmOff.slotsBase.toNat +
              x.val * OracleAmmMatcher.AmmOff.slotStride.toNat)) ⟨sIdx.val, hSIdx8⟩
        exact hF
      rw [u64_add_assoc, u64_add_assoc, ← u64_add_assoc OracleAmmMatcher.AmmOff.slotsBase, hBase]
      congr 1
      apply UInt64.toNat_inj.mp
      have hSOffBound : sOff ≤ 384 + 7 * 184 := by
        dsimp only [sOff]
        have hB1 : OracleAmmMatcher.AmmOff.slotsBase.toNat = 384 := rfl
        have hB2 : OracleAmmMatcher.AmmOff.slotStride.toNat = 184 := rfl
        rw [hB1, hB2]
        omega
      rw [u64_add_toNat_noWrap (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega),
        UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hSOffFit : sOff + 184 ≤ OracleAmmMatcher.AmmOff.size.toNat := by
      dsimp only [sOff]
      have hB1 : OracleAmmMatcher.AmmOff.slotsBase.toNat = 384 := rfl
      have hB2 : OracleAmmMatcher.AmmOff.slotStride.toNat = 184 := rfl
      have hB3 : OracleAmmMatcher.AmmOff.size.toNat = 1856 := rfl
      rw [hB1, hB2, hB3]
      omega
    have hRdS8 (o : UInt64) (ho : o.toNat < 184) :
        st.readU8 (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + o) =
        byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data (sOff + o.toNat) := by
      rw [hSPtrEq o ho]
      exact hAmmData (sOff + o.toNat) (by omega)
    have hRdS64 (o : UInt64) (ho : o.toNat + 8 ≤ 184) :
        st.readU64 (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + o) =
        byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data (sOff + o.toNat) := by
      rw [hSPtrEq o (by omega)]
      exact mem_readU64_of_data hAmmSzLt hAmmDataEq (by
        rw [hAmmSz]
        omega)
    have hRdSPk (o : UInt64) (ho : o.toNat + 32 ≤ 184) :
        readPubkey st (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + o) =
        byteArrayReadPubkey (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data (sOff + o.toNat) := by
      rw [hSPtrEq o (by omega)]
      exact mem_readPubkey_of_data hAmmSzLt hAmmDataEq (by
        rw [hAmmSz]
        omega)
    refine (bind_ok (rfl : loadU8 _ OracleAmmMatcher.AmmSlotOff.feedType st = _)).trans ?_
    refine (bind_ok (rfl : loadU8 _ OracleAmmMatcher.AmmSlotOff.flags st = _)).trans ?_
    refine (bind_ok (rfl : loadU64 _ OracleAmmMatcher.AmmSlotOff.maxFeedAge st = _)).trans ?_
    refine (bind_ok (rfl : loadU64 _ OracleAmmMatcher.AmmSlotOff.maxConfBps st = _)).trans ?_
    rw [hRdS8 OracleAmmMatcher.AmmSlotOff.feedType (by decide), hFType,
      hRdS8 OracleAmmMatcher.AmmSlotOff.flags (by decide),
      hRdS64 OracleAmmMatcher.AmmSlotOff.maxFeedAge (by decide),
      hRdS64 OracleAmmMatcher.AmmSlotOff.maxConfBps (by decide)]
    refine (bind_ok (require_succeeds _ _ _ (by decide))).trans ?_
    have hFKeyEq : readPubkey st (keyPtr (S.slots.slotPtr (12 + m + k.val))) =
        readPubkey st (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedAccount) := by
      rw [hKeyF, hRdSPk OracleAmmMatcher.AmmSlotOff.feedAccount (by decide)]
      exact hFKey
    have hFOwnEq : readPubkey st (ownerPtr (S.slots.slotPtr (12 + m + k.val))) =
        readPubkey st (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedOwner) := by
      rw [hOwnF, hRdSPk OracleAmmMatcher.AmmSlotOff.feedOwner (by decide)]
      exact hFOwn
    have hFSzGe : UInt64.ofNat (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data.size ≥
        OracleAdapter.PythOff.minSize := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFeedSzLt]
      exact hFMinSz)
    have hFDiscSt : st.readU64 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + 0) = OracleAdapter.DISC_PYTH_V2 :=
      (mem_readU64_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : 0 + 8 ≤ OracleAdapter.PythOff.minSize.toNat) hFMinSz)).trans hFDisc
    have hFVerSt : st.readU8 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.verLevel) = 1 :=
      (hDataF OracleAdapter.PythOff.verLevel.toNat
        (Nat.lt_of_lt_of_le (by decide : OracleAdapter.PythOff.verLevel.toNat < OracleAdapter.PythOff.minSize.toNat)
          hFMinSz)).trans hFVer
    have hFPriceSt : st.readU64 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.price) =
        byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data OracleAdapter.PythOff.price.toNat :=
      mem_readU64_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : OracleAdapter.PythOff.price.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat) hFMinSz)
    have hFConfSt : st.readU64 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.conf) =
        byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data OracleAdapter.PythOff.conf.toNat :=
      mem_readU64_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : OracleAdapter.PythOff.conf.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat) hFMinSz)
    have hFExpoSt : st.readU32 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.expo) =
        byteArrayReadU32 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data OracleAdapter.PythOff.expo.toNat :=
      mem_readU32_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : OracleAdapter.PythOff.expo.toNat + 4 ≤ OracleAdapter.PythOff.minSize.toNat) hFMinSz)
    have hFPubSt : st.readU64 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.publishTime) =
        byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
          OracleAdapter.PythOff.publishTime.toNat :=
      mem_readU64_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : OracleAdapter.PythOff.publishTime.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat)
          hFMinSz)
    have hFPostSt : st.readU64 (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.postedSlot) =
        byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
          OracleAdapter.PythOff.postedSlot.toNat :=
      mem_readU64_of_data hFeedSzLt hDataF
        (Nat.le_trans (by decide : OracleAdapter.PythOff.postedSlot.toNat + 8 ≤ OracleAdapter.PythOff.minSize.toNat)
          hFMinSz)
    let rawPrice := byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
      OracleAdapter.PythOff.price.toNat
    let rawConf := byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
      OracleAdapter.PythOff.conf.toNat
    let maxConfBps := byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
      (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat)
    have hParseOk : OracleAdapter.parseOracleFeed (S.slots.slotPtr (12 + m + k.val))
        (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedAccount)
        (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedOwner)
        (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
          UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedId)
        OracleAdapter.FEED_PYTH_V2
        ((byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat) &&& 1) != 0)
        false
        (byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat))
        c.slot c.unixTimestamp st = .ok (feedP, feedC) st := by
      unfold OracleAdapter.parseOracleFeed
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hFKeyEq).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hFOwnEq).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
      rw [hLenF]
      have hNotCustom : (OracleAdapter.FEED_PYTH_V2 == OracleAdapter.FEED_CUSTOM) = false := by decide
      rw [ite_eq_right (by
        rw [hNotCustom]
        decide), ite_eq_left (by decide)]
      refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hFSzGe))).trans ?_
      refine (bind_ok (rfl : loadU64 _ 0 st = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hFDiscSt))).trans ?_
      refine (bind_ok (rfl : loadU8 _ OracleAdapter.PythOff.verLevel st = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hFVerSt))).trans ?_
      have hAfterPin : (do
          let rawPrice ← loadU64 (dataPtr (S.slots.slotPtr (12 + m + k.val))) OracleAdapter.PythOff.price
          let rawConf ← loadU64 (dataPtr (S.slots.slotPtr (12 + m + k.val))) OracleAdapter.PythOff.conf
          let rawExpo ← loadU32 (dataPtr (S.slots.slotPtr (12 + m + k.val))) OracleAdapter.PythOff.expo
          let pubTime ← loadU64 (dataPtr (S.slots.slotPtr (12 + m + k.val))) OracleAdapter.PythOff.publishTime
          let postSlot ← loadU64 (dataPtr (S.slots.slotPtr (12 + m + k.val))) OracleAdapter.PythOff.postedSlot
          SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OracleAdapter.OErr.badFeedFormat
          let fresh := (pubTime >>> 63) == 0 && (c.unixTimestamp >>> 63) == 0 &&
            ((c.unixTimestamp >= pubTime &&
                (c.unixTimestamp - pubTime) <=
                  byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
                    (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat)) ||
              (pubTime > c.unixTimestamp && (pubTime - c.unixTimestamp) <= 30)) &&
            postSlot <= c.slot
          if !fresh then
            if false then return (0, 0)
            else SolanaM.fail OracleAdapter.OErr.feedStale
          if (rawExpo &&& 0x80000000) != 0 then
            let negExp := (0 - rawExpo).toUInt64
            let pE6 ← OracleAdapter.scaleU64ToE6 rawPrice negExp
            let cE6 ← OracleAdapter.scaleU64ToE6Ceil rawConf negExp
            SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            return (pE6, cE6)
          else
            let posExp := rawExpo.toUInt64
            SolanaM.require (posExp <= 6) OracleAdapter.OErr.badFeedFormat
            let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
            let pE6 := rawPrice * mult
            let cE6 := rawConf * mult
            SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
            return (pE6, cE6)) st = .ok (feedP, feedC) st := by
        refine (bind_ok (rfl : loadU64 _ OracleAdapter.PythOff.price st = _)).trans ?_
        refine (bind_ok (rfl : loadU64 _ OracleAdapter.PythOff.conf st = _)).trans ?_
        refine (bind_ok (rfl : loadU32 _ OracleAdapter.PythOff.expo st = _)).trans ?_
        refine (bind_ok (rfl : loadU64 _ OracleAdapter.PythOff.publishTime st = _)).trans ?_
        refine (bind_ok (rfl : loadU64 _ OracleAdapter.PythOff.postedSlot st = _)).trans ?_
        rw [hFPriceSt, hFConfSt, hFExpoSt, hFPubSt, hFPostSt]
        have hRpOk : (decide (rawPrice > 0) && (rawPrice >>> 63 == 0)) = true :=
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hRpPos, beq_iff_eq.mpr hRpSign⟩
        refine (bind_ok (require_succeeds _ _ _ hRpOk)).trans ?_
        have hFreshBool : ((byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
              OracleAdapter.PythOff.publishTime.toNat >>> 63 == 0) &&
            (c.unixTimestamp >>> 63 == 0) &&
            ((decide (c.unixTimestamp ≥ byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
                OracleAdapter.PythOff.publishTime.toNat) &&
              decide (c.unixTimestamp - byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
                OracleAdapter.PythOff.publishTime.toNat ≤
                byteArrayReadU64 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
                  (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat))) ||
             (decide (byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
                OracleAdapter.PythOff.publishTime.toNat > c.unixTimestamp) &&
              decide (byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
                OracleAdapter.PythOff.publishTime.toNat - c.unixTimestamp ≤ 30))) &&
            decide (byteArrayReadU64 (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
              OracleAdapter.PythOff.postedSlot.toNat ≤ c.slot)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨hPtSign, hTsSign⟩, hFreshTs⟩, hPostSl⟩
        rw [hFreshBool]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact pythScale_ok hScale
      by_cases hPin : ((byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data
          (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat) &&& 1) != 0) = true
      · rw [ite_eq_left hPin]
        have hFFidSt : readPubkey st (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.feedId) =
            byteArrayReadPubkey (c.acctOrEmpty (wm[12 + m + k.val]'(by omega)).key).data
              OracleAdapter.PythOff.feedId.toNat :=
          mem_readPubkey_of_data hFeedSzLt hDataF
            (Nat.le_trans (by decide : OracleAdapter.PythOff.feedId.toNat + 32 ≤ OracleAdapter.PythOff.minSize.toNat)
              hFMinSz)
        have hFidEq : readPubkey st (dataPtr (S.slots.slotPtr (12 + m + k.val)) + OracleAdapter.PythOff.feedId) =
            readPubkey st (dataPtr (S.slots.slotPtr (11 + m)) + OracleAmmMatcher.AmmOff.slotsBase +
              UInt64.ofNat sIdx.val * OracleAmmMatcher.AmmOff.slotStride + OracleAmmMatcher.AmmSlotOff.feedId) := by
          rw [hFFidSt, hRdSPk OracleAmmMatcher.AmmSlotOff.feedId (by decide)]
          exact hPinFid (bne_iff_ne.mp hPin)
        refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hFidEq).symm, rfl⟩)).trans ?_
        exact (bind_ok (require_succeeds _ _ _ rfl)).trans hAfterPin
      · rw [ite_eq_right hPin]
        exact hAfterPin
    refine (bind_ok hParseOk).trans ?_
    let maxC : UInt64 := UInt64.ofNat (feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat)
    have hMaxCNat : maxC.toNat = feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMaxCFit]
    have hMdOk : LeanSVM.Math.mulDiv64 feedP maxConfBps BPS_DEN st = SvmStep.ok maxC st :=
      (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨by decide, hMaxCNat, rfl⟩
    refine (bind_ok hMdOk).trans ?_
    have hConfLe : feedC ≤ maxC := UInt64.le_iff_toNat_le.mpr (hMaxCNat.symm ▸ hFcLe)
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hConfLe))).trans ?_
    refine (bind_ok (rfl : loadU64 _ MktOff.markPrice st = _)).trans ?_
    have hMarkSt : st.readU64 (dataPtr (S.slots.slotPtr (11 + k.val)) + MktOff.markPrice) = feedP := by
      change (Market.read st _).markPrice = _
      rw [hMRead]
      exact hMarkEq
    exact require_succeeds _ _ _ (beq_iff_eq.mpr hMarkSt)

private theorem pvDepositPairsLoop_ok {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) (hLenEq : wm.length = 12 + 2 * m)
    {st : SvmState} (hMem : MemStackOr S.slots.sPre st (fun _ => False))
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hData0 : ∀ off < PvOff.size.toNat,
      st.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data off)
    (hAmmSz : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
    (hAmmData : ∀ off < OracleAmmMatcher.AmmOff.size.toNat,
      st.mem (dataPtr (S.slots.slotPtr (11 + m)) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data off)
    (hSpot : ∀ k : Fin m, MarketSpotReady c wm m hLenM hLenEq k) :
    pvDepositPairsLoop (dataPtr (S.slots.slotPtr 0)) (dataPtr (S.slots.slotPtr (11 + m)))
      (S.slots.slotPtr 10) (S.slots.slotPtr 11) (S.slots.slotPtr (12 + m))
      (UInt64.ofNat m) c.slot c.unixTimestamp true st = .ok () st := by
  have hMLt : m < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    rw [TxSlotBundle.specs, txAccSpecs_length] at this
    omega
  suffices ∀ (rem i : Nat), i + rem = m →
      pvDepositPairsLoop (dataPtr (S.slots.slotPtr 0)) (dataPtr (S.slots.slotPtr (11 + m)))
        (S.slots.slotPtr 10) (S.slots.slotPtr (11 + i)) (S.slots.slotPtr (12 + m + i))
        (UInt64.ofNat rem) c.slot c.unixTimestamp true st = .ok () st from
    this m 0 (Nat.zero_add m)
  intro rem
  induction rem with
  | zero =>
    intro i _
    rw [pvDepositPairsLoop, dite_eq_right (by decide)]
    rfl
  | succ rem ih =>
    intro i hSum
    rw [pvDepositPairsLoop, dite_eq_left (u64_ofNat_succ_pos (by omega)),
      bind_ok (pvDepositPairAligned_ok S hLenM hLenEq hMem hSzV hData0 hAmmSz hAmmData ⟨i, by omega⟩
        (hSpot ⟨i, by omega⟩)),
      bind_ok (nextCursor_slot_mem S hMem (by omega)),
      bind_ok (nextCursor_slot_mem S hMem (by omega)), u64_ofNat_succ_sub_one (by omega)]
    exact ih (i + 1) (by omega)

theorem withdrawClock_open_tail {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length) {s1 : SvmState} (hMemPre1 : MemStackOr S.slots.sPre s1 (fun _ => False))
    (hSlot1 : s1.slot = c.slot) (hTs1 : s1.unixTimestamp = c.unixTimestamp)
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio = (wm[5]'(by omega)).key)
    (magP : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO)
    (hImNz : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm ≠ 0)
    (hMPos : 1 ≤ m) (hMLe : m ≤ 8) (hLenEq : wm.length = 12 + 2 * m)
    (hOpenLegs : ∀ i < 8, let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh c wm m hLenM L)
    (hPnlFit : TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hNavFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat +
      TypedChainComposition.legSum Leg.posPnl (c.acctOrEmpty (wm[5]'(by omega)).key) < 2 ^ 64)
    (hAmmNd : ∀ j (hj : j < 11 + m), (wm[j]'(by omega)).key ≠ (wm[11 + m]'(by omega)).key)
    (hAmmKey : (wm[11 + m]'(by omega)).key =
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).matcherCtx)
    (hAmmOwn : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).owner =
      byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.allowedMatcherProg.toNat)
    (hAmmSz : (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
    (hAmmMag : byteArrayReadU32 (c.acctOrEmpty (wm[11 + m]'(by omega)).key).data 0 = MAGIC_MRET)
    (hSpot : ∀ k : Fin m, MarketSpotReady c wm m hLenM hLenEq k)
    (hS1Lo : 1337 ≤ s1.stackSp.toNat) (hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hS1Align : s1.stackSp.toNat % 8 = 0) :
    ∃ s3,
      PlainStep s1 s3 ∧ MemStackOr s1 s3 (fun _ => False) ∧
      s3.stackSp.toNat = s1.stackSp.toNat - 64 ∧
      (do
        let mCtx' ← stackAlloc 24
        storeU64 mCtx' 0 (S.slots.slotPtr 11)
        storeU64 mCtx' 8 (keyPtr (S.slots.slotPtr 10))
        storeU64 mCtx' 16 (UInt64.ofNat m)
        let loadedCount ← loadU64 mCtx' 16
        SolanaM.require
          ((PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm == 0 ||
            loadedCount <= MAX_LEGS) Err.invalidInstructionData
        let nMkts :=
          if (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm == 0
          then UInt64.ofNat wm.length - 11 else loadedCount
        SolanaM.require (UInt64.ofNat wm.length >= 11 + nMkts) Err.notEnoughAccountKeys
        let _ ← loadFreshPvNav (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx' c.slot
        pvCheckDepositSpotAligned (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx' true
        pure c.slot) s1 = .ok c.slot s3 := by
  let mCtx := s1.stackSp - 24
  let s2a : SvmState := { s1 with stackSp := mCtx }
  let s2 := ((s2a.writeU64 (mCtx + 0) (S.slots.slotPtr 11)).writeU64 (mCtx + 8)
    (keyPtr (S.slots.slotPtr 10))).writeU64 (mCtx + 16) (UInt64.ofNat m)
  have hMem12 : MemStackOr s1 s2 (fun _ => False) :=
    memStackOr_mCtx_writes (by omega) hS1Hi (S.slots.slotPtr 11) (keyPtr (S.slots.slotPtr 10)) (UInt64.ofNat m)
  have hMemPre2 : MemStackOr S.slots.sPre s2 (fun _ => False) := hMemPre1.trans_same hMem12
  have hShLt : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have hMCtxNat : mCtx.toNat = s1.stackSp.toNat - 24 := by
    change (s1.stackSp - 24).toNat = _
    rw [u64_sub_toNat_noWrap (by
      change 24 ≤ s1.stackSp.toNat
      omega)]
    rfl
  have hDisjM (a b : UInt64) (ha : a.toNat ≤ 16) (hb : b.toNat ≤ 16)
      (hSep : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) (st0 : SvmState) (v : UInt64) :
      (st0.writeU64 (mCtx + b) v).readU64 (mCtx + a) = st0.readU64 (mCtx + a) := by
    have hA : (mCtx + a).toNat = mCtx.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
    have hB : (mCtx + b).toNat = mCtx.toNat + b.toNat := u64_add_toNat_noWrap (by omega)
    exact writeU64_readU64_disj (by omega) (by omega) (by omega)
  have hCtx0 : s2.readU64 (mCtx + 0) = S.slots.slotPtr 11 := by
    dsimp only [s2]
    rw [hDisjM 0 16 (by decide) (by decide) (Or.inl (by decide)),
      hDisjM 0 8 (by decide) (by decide) (Or.inl (by decide)), SvmState.readU64_writeU64_same]
  have hCtx8 : s2.readU64 (mCtx + 8) = keyPtr (S.slots.slotPtr 10) := by
    dsimp only [s2]
    rw [hDisjM 8 16 (by decide) (by decide) (Or.inl (by decide)), SvmState.readU64_writeU64_same]
  have hCtx16 : s2.readU64 (mCtx + 16) = UInt64.ofNat m := by
    dsimp only [s2]
    exact SvmState.readU64_writeU64_same _ _ _
  obtain ⟨hKey2, hOwn2, hLen2, _, hData02, hP2, hSpan5, hData5⟩ :=
    base_slot_reads S hLenM hMemPre2 hSzV hSzP hOwnP hVPfl
  have hImNzB : ((PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm == 0) = false :=
    beq_false_of_ne hImNz
  have hMLt64 : m < 2 ^ 64 := by omega
  have hWmLt64 : wm.length < 2 ^ 64 := by omega
  have hMLeOk : UInt64.ofNat m ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMLt64]
    exact hMLe)
  have hEnoughOk : UInt64.ofNat wm.length ≥ 11 + UInt64.ofNat m := UInt64.le_iff_toNat_le.mpr (by
    rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMLt64]
        change 11 + m < 2 ^ 64
        omega),
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMLt64, Nat.mod_eq_of_lt hWmLt64]
    change 11 + m ≤ wm.length
    omega)
  have hNav2 := loadFreshPvNav_ok S hLenM hMemPre2 hKey2 hOwn2 hLen2 hP2 hSpan5 hData5 magP
    (mCtx := mCtx) (fun i hi hA hS => ⟨hOpenLegs i hi hA hS, hCtx0, hCtx8, hCtx16⟩) hPnlFit hCapFit hNavFit
  obtain ⟨s3, hClkTs, hPl23, hMem23, hSp23⟩ := getClockSlotAndTs_plain s2
    ⟨by
      change 41 ≤ mCtx.toNat
      omega, by
      change mCtx.toNat ≤ STACK_MEM_HI.toNat
      omega⟩
    (by
      change mCtx.toNat % 8 = 0
      omega)
  have hMemPre3 : MemStackOr S.slots.sPre s3 (fun _ => False) := hMemPre2.trans_same hMem23
  have hAmmSpecNd := txAccSpecs_isDup_false_of_fresh c wm sg (idx := 11 + m) (by omega) hAmmNd
  obtain ⟨hAmmMark, hAmmKey2, hAmmOwn2, hAmmLen2, _, hAmmData2⟩ :=
    slot_info_mem S hMemPre2 (by omega) hAmmSpecNd
  obtain ⟨_, _, _, _, hData03, _, _, _⟩ := base_slot_reads S hLenM hMemPre3 hSzV hSzP hOwnP hVPfl
  obtain ⟨_, _, _, _, _, hAmmData3⟩ := slot_info_mem S hMemPre3 (by omega) hAmmSpecNd
  have hSpot23 : pvCheckDepositSpotAligned (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
      (S.slots.slotPtr 10) mCtx true s2 = .ok () s3 := by
    have hPreIm2 : s2.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) ≠ 0 := by
      change (PortfolioHeader.read s2 _).totalIm ≠ 0
      rw [hP2]
      exact hImNz
    have hNonDupAmm : PercolatorVault.requireNonDup (S.slots.slotPtr (11 + m)) s2 = .ok () s2 := by
      unfold PercolatorVault.requireNonDup
      exact (bind_ok (rfl : rawLoadU8 _ s2 = _)).trans (require_succeeds _ _ _ (beq_iff_eq.mpr hAmmMark))
    have hAmmKeyEq : readPubkey s2 (keyPtr (S.slots.slotPtr (11 + m))) =
        readPubkey s2 (dataPtr (S.slots.slotPtr 5) + PflOff.matcherCtx) := by
      change _ = (PortfolioHeader.read s2 _).matcherCtx
      rw [hAmmKey2, hP2]
      exact hAmmKey
    have hVAllow2 : readPubkey s2 (dataPtr (S.slots.slotPtr 0) + PvOff.allowedMatcherProg) =
        byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.allowedMatcherProg.toNat :=
      mem_readPubkey_of_data (by
        rw [hSzV]
        decide) (fun off hoff => hData02 off (hSzV ▸ hoff)) (by
        rw [hSzV]
        decide)
    have hAmmOwnEq : readPubkey s2 (ownerPtr (S.slots.slotPtr (11 + m))) =
        readPubkey s2 (dataPtr (S.slots.slotPtr 0) + PvOff.allowedMatcherProg) := by
      rw [hAmmOwn2, hVAllow2]
      exact hAmmOwn
    have hAmmLenEq : s2.readU64 (S.slots.slotPtr (11 + m) + ABI.accDataLenOffset) =
        OracleAmmMatcher.AmmOff.size := by
      rw [hAmmLen2, hAmmSz]
      rfl
    have hAmmMagSt : s2.readU32 (dataPtr (S.slots.slotPtr (11 + m)) + 0) = MAGIC_MRET :=
      (mem_readU32_of_data (by
        rw [hAmmSz]
        decide) hAmmData2 (by
        rw [hAmmSz]
        decide)).trans hAmmMag
    unfold pvCheckDepositSpotAligned
    refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s2 = _)).trans ?_
    rw [ite_eq_left (bne_iff_ne.mpr hPreIm2)]
    refine (bind_ok (rfl : loadU64 mCtx 0 s2 = _)).trans ?_
    refine (bind_ok (rfl : loadU64 mCtx 16 s2 = _)).trans ?_
    rw [hCtx0, hCtx16]
    refine (bind_ok (pvSkipAccounts_ok S hMemPre2 m 11 (by omega))).trans ?_
    refine (bind_ok hNonDupAmm).trans ?_
    refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hAmmKeyEq).symm, rfl⟩)).trans ?_
    refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
    refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hAmmOwnEq).symm, rfl⟩)).trans ?_
    refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
    refine (bind_ok (rfl : AccountView.dataLen _ s2 = _)).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hAmmLenEq))).trans ?_
    refine (bind_ok (rfl : loadU32 _ 0 s2 = _)).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hAmmMagSt))).trans ?_
    refine (bind_ok (nextCursor_slot_mem S hMemPre2 (by omega))).trans ?_
    have hClkTs' : OracleAdapter.getClockSlotAndTs s2 = .ok (c.slot, c.unixTimestamp) s3 := by
      simpa only [show s2.slot = c.slot from hSlot1, show s2.unixTimestamp = c.unixTimestamp from hTs1] using hClkTs
    refine (bind_ok hClkTs').trans ?_
    rw [show 11 + m + 1 = 12 + m by omega]
    exact pvDepositPairsLoop_ok S hLenM hLenEq hMemPre3 hSzV hData03 hAmmSz
      (fun off hoff => hAmmData3 off (hAmmSz.symm ▸ hoff)) hSpot
  have hPl13 : PlainStep s1 s3 := by
    obtain ⟨m3, sp3, hEq3⟩ := hPl23
    exact ⟨m3, sp3, hEq3⟩
  refine ⟨s3, hPl13, hMem12.trans_same hMem23, by
    rw [hSp23]
    change mCtx.toNat - 40 = _
    omega, ?_⟩
  refine (bind_ok (rfl : stackAlloc 24 s1 = .ok mCtx s2a)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 0 (S.slots.slotPtr 11) s2a = _)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 8 (keyPtr (S.slots.slotPtr 10)) _ = _)).trans ?_
  refine (bind_ok (rfl : storeU64 mCtx 16 (UInt64.ofNat m) _ = .ok () s2)).trans ?_
  refine (bind_ok (rfl : loadU64 mCtx 16 s2 = _)).trans ?_
  rw [hCtx16, hImNzB]
  refine (bind_ok (require_succeeds _ _ _ (by simp [decide_eq_true hMLeOk]))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hEnoughOk))).trans ?_
  refine (bind_ok hNav2).trans ?_
  exact (bind_ok hSpot23).trans rfl

private theorem withdrawClock_of_ready {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (clkReady : VaultClockReady c wm m hLenM)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) {sp : UInt64}
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    ∃ wClk,
      TxExecState (fun _ => False)
        (fun s => withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) (swapCpi runtime linked s))
        (vEntry S sp) c.slot wClk ∧
      StackRoom wClk 1273 ∧
      CfgEq (swapCpi runtime linked (vEntry S sp)) wClk ∧
      wClk.txDataAllocated = 0 ∧
      wClk.slot = c.slot := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨v, res, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
    (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
    (withdrawVaultIndex hLen) c.slot).mp en
  obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, ⟨_, szV, _⟩, _, _, _, _, _, _, _, _, hVPflRaw, ownP, szP, magP, _⟩ := hRead
  have hSzEq {j : Nat} (hj : j < wm.length) {sz : UInt64}
      (h : UInt64.ofNat (c.acctOrEmpty (wm[j]'hj).key).data.size = sz) :
      (c.acctOrEmpty (wm[j]'hj).key).data.size = sz.toNat := by
    have hLt : (c.acctOrEmpty (wm[j]'hj).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem hj))
    have h1 := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at h1
  have hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat := hSzEq (by omega) szV
  have hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat := hSzEq (by omega) szP
  have hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key := of_decide_eq_true ownP
  have hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio =
      (wm[5]'(by omega)).key := (of_decide_eq_true hVPflRaw).symm
  let st := swapCpi runtime linked (vEntry S sp)
  have hStMem : MemStackOr S.slots.sPre st (fun _ => False) := MemStackOr.of_stack_writes _ (fun _ _ => rfl)
  have hStSp : st.stackSp.toNat = sp.toNat := rfl
  obtain ⟨s1, hClk1, hPl1, hMem1, hSp1⟩ := getClockSlot_plain_pv st ⟨by omega, room.2⟩ align
  have hMemPre1 : MemStackOr S.slots.sPre s1 (fun _ => False) := hStMem.trans_same hMem1
  obtain ⟨hKey1, _, hLen1, _, _, hP1, _, _⟩ := base_slot_reads S hLenM hMemPre1 hSzV hSzP hOwnP hVPfl
  have hWmLt64 : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    rw [TxSlotBundle.specs, txAccSpecs_length] at this
    exact this
  have hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨m1, sp1, hPlEq1⟩ := hPl1
  have hCfg1 : CfgEq st s1 := by
    rw [hPlEq1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSlot1 : s1.slot = c.slot := by
    rw [hPlEq1]
    rfl
  have hUnix1 : s1.unixTimestamp = st.unixTimestamp := by rw [hPlEq1]
  have hEpoch1 : s1.epoch = st.epoch := by rw [hPlEq1]
  have hAlloc1 : s1.txDataAllocated = 0 := by
    rw [hPlEq1]
    rfl
  cases clkReady with
  | idle hIm0 hFlatLegs hPnlFit hCapFit hNavFit =>
    have hPreIm1 : s1.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) = 0 := by
      change (PortfolioHeader.read s1 _).totalIm = 0
      rw [hP1]
      exact hIm0
    let nMktU := UInt64.ofNat wm.length - 1 - 10
    have hMktCnt : pvDepositMktCount (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) s1 = .ok nMktU s1 := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKey1).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ s1 = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen1))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm1]
      rfl
    let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
    let mCtx := s1.stackSp - 24
    have hMCtxNat : mCtx.toNat = s1.stackSp.toNat - 24 := by
      change (s1.stackSp - 24).toNat = s1.stackSp.toNat - 24
      rw [u64_sub_toNat_noWrap (by
        change 24 ≤ s1.stackSp.toNat
        omega)]
      rfl
    obtain ⟨hMem12, hTailRun⟩ := withdrawClock_idle_tail S hLenM hMemPre1 hSzV hSzP hOwnP hVPfl magP
      hIm0 hFlatLegs hPnlFit hCapFit hNavFit (by omega) hS1Hi mktStart
    let s2a : SvmState := { s1 with stackSp := mCtx }
    let s2 := ((s2a.writeU64 (mCtx + 0) mktStart).writeU64 (mCtx + 8) (keyPtr (S.slots.slotPtr 10))).writeU64
      (mCtx + 16) nMktU
    have hRun : withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10) st = .ok c.slot s2 := by
      unfold withdrawClock
      refine (bind_ok (show PercolatorVault.getClockSlot st = .ok c.slot s1 from hClk1)).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm1]
      refine (bind_ok hMktCnt).trans ?_
      by_cases hGt : UInt64.ofNat wm.length > 11
      · rw [ite_eq_left hGt]
        have hGtN : 11 < wm.length := by
          have h := UInt64.lt_iff_toNat_lt.mp hGt
          rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64] at h
        have hNc10 : AccountView.nextCursor (S.slots.slotPtr 10) s1 = .ok mktStart s1 := by
          simpa only [mktStart, ite_eq_left hGt] using nextCursor_slot_mem S hMemPre1 (j := 10) (by omega)
        exact (bind_ok hNc10).trans hTailRun
      · rw [ite_eq_right hGt]
        have hZ : mktStart = 0 := ite_eq_right hGt
        refine (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) s1 = .ok 0 s1)).trans ?_
        have hTail0 := (withdrawClock_idle_tail S hLenM hMemPre1 hSzV hSzP hOwnP hVPfl magP
          hIm0 hFlatLegs hPnlFit hCapFit hNavFit (by omega) hS1Hi 0).2
        simpa only [s2, hZ] using hTail0
    have hCfg12 : CfgEq s1 s2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hMemAll : MemStackOr (vEntry S sp) s2 (fun _ => False) :=
      (MemStackOr.of_stack_writes (s1 := vEntry S sp) (s2 := st) _ (fun _ _ => rfl)).trans_same
        (hMem1.trans_same hMem12)
    have hExec : TxExecState (fun _ => False)
        (fun s => withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) (swapCpi runtime linked s))
        (vEntry S sp) c.slot s2 :=
      ⟨hRun, hMemAll, by
        change mCtx.toNat ≤ sp.toNat
        omega, hSlot1, hUnix1, hEpoch1⟩
    exact ⟨s2, hExec, ⟨by
        change 1273 ≤ mCtx.toNat
        omega, by
        change mCtx.toNat ≤ STACK_MEM_HI.toNat
        omega⟩,
      hCfg1.trans hCfg12, hAlloc1, hSlot1⟩
  | openPfl hImNz hMPos hMLe hLenEq hOpenLegs hPnlFit hCapFit hNavFit hAmmNd hAmmKey hAmmOwn hAmmSz hAmmMag hSpot =>
    have hPreIm1 : s1.readU64 (dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) =
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm := by
      change (PortfolioHeader.read s1 _).totalIm = _
      rw [hP1]
    have hMktCnt : pvDepositMktCount (dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) s1 = .ok (UInt64.ofNat m) s1 := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKey1).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ s1 = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen1))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm1, ite_eq_right (by
        rw [beq_false_of_ne hImNz]
        decide)]
      have hWmSub1 : UInt64.ofNat wm.length - 1 = UInt64.ofNat (11 + 2 * m) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
            change 1 ≤ wm.length
            omega)),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64, Nat.mod_eq_of_lt (by omega)]
        change wm.length - 1 = 11 + 2 * m
        omega
      rw [hWmSub1]
      have hFinCheck : ∀ x : Fin 8,
          (decide (UInt64.ofNat (11 + 2 * (x.val + 1)) ≥ 13) &&
            ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) &&& 1 == 0)) = true ∧
          ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) >>> 1) = UInt64.ofNat (x.val + 1) := by decide
      obtain ⟨hCond, hDiv⟩ := hFinCheck ⟨m - 1, by omega⟩
      have hEqM : m - 1 + 1 = m := by omega
      rw [hEqM] at hCond hDiv
      refine (bind_ok (require_succeeds _ _ _ hCond)).trans ?_
      rw [hDiv]
      rfl
    have hGt11 : UInt64.ofNat wm.length > 11 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
      change 11 < wm.length
      omega)
    obtain ⟨s3, hPl13, hMem13, hSp13, hTailRun⟩ := withdrawClock_open_tail S hLenM hMemPre1 hSlot1
      (hUnix1.trans rfl) hSzV hSzP hOwnP hVPfl magP hImNz hMPos hMLe hLenEq hOpenLegs hPnlFit hCapFit hNavFit
      hAmmNd hAmmKey hAmmOwn hAmmSz hAmmMag hSpot (by omega) hS1Hi (by omega)
    have hRun : withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10) st = .ok c.slot s3 := by
      unfold withdrawClock
      refine (bind_ok (show PercolatorVault.getClockSlot st = .ok c.slot s1 from hClk1)).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm1]
      refine (bind_ok hMktCnt).trans ?_
      rw [ite_eq_left hGt11]
      exact (bind_ok (nextCursor_slot_mem S hMemPre1 (j := 10) (by omega))).trans hTailRun
    obtain ⟨m3, sp3, hPlEq13⟩ := hPl13
    have hCfg13 : CfgEq s1 s3 := by
      rw [hPlEq13]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hSlot3 : s3.slot = c.slot := by
      rw [hPlEq13]
      exact hSlot1
    have hUnix3 : s3.unixTimestamp = st.unixTimestamp := by
      rw [hPlEq13]
      exact hUnix1
    have hEpoch3 : s3.epoch = st.epoch := by
      rw [hPlEq13]
      exact hEpoch1
    have hAlloc3 : s3.txDataAllocated = 0 := by
      rw [hPlEq13]
      exact hAlloc1
    have hMemAll : MemStackOr (vEntry S sp) s3 (fun _ => False) :=
      (MemStackOr.of_stack_writes (s1 := vEntry S sp) (s2 := st) _ (fun _ _ => rfl)).trans_same
        (hMem1.trans_same hMem13)
    have hVSp : (vEntry S sp).stackSp.toNat = sp.toNat := rfl
    have hExec : TxExecState (fun _ => False)
        (fun s => withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) (swapCpi runtime linked s))
        (vEntry S sp) c.slot s3 :=
      ⟨hRun, hMemAll, by omega, hSlot3, hUnix3, hEpoch3⟩
    exact ⟨s3, hExec, ⟨by omega, by omega⟩, hCfg1.trans hCfg13, hAlloc3, hSlot3⟩

private theorem withdrawClock_of_ready_plain {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (clkReady : VaultClockReady c wm m hLenM) {sp : UInt64}
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    ∃ wClk, TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10)) (vEntry S sp) c.slot wClk := by
  obtain ⟨wClk, ⟨hRun, hMem, hSp, hSl, hTs, hEp⟩, _⟩ := withdrawClock_of_ready S hLenM en clkReady
    (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs room align
  have hSelf : swapCpi (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs (vEntry S sp) = vEntry S sp :=
    swapCpi_self (vEntry S sp)
  exact ⟨wClk, ⟨hSelf ▸ hRun, hMem, hSp, hSl, hTs, hEp⟩⟩

section VerifyCpiCore

variable {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {m : Nat} {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
  {caller : Pubkey} {stack : List Pubkey}

private theorem prefix11 (S : Prefix (11 + m) c wm sg ix pid) : Prefix 11 c wm sg ix pid :=
  ⟨S.bounds, by
    have hSub : ((wm.take 11).map TxAccMeta.key) = ((wm.take (11 + m)).map TxAccMeta.key).take 11 := by
      rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_add_right 11 m)]
    rw [hSub]
    exact S.unique.take⟩

theorem prefix_key_ne {n : Nat} (S : Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    {i j : Nat} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (wm[i]'(Nat.lt_of_lt_of_le hi hn)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hn)).key :=
  S.slots.key_ne (i := ⟨i, Nat.lt_of_lt_of_le hi hn⟩) (j := ⟨j, Nat.lt_of_lt_of_le hj hn⟩)
    (fun h => hne (congrArg Fin.val h)) (S.full _ hi) (S.full _ hj)

private theorem canonical_key_ne_of_prefix {n : Nat} (S : Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    {q : Nat} (hq : q < wm.length)
    (hndQ : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
    {j : Nat} (hj : j < n) (hne : q ≠ j) :
    (wm[q]'hq).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hn)).key := by
  let b : TxSlotBundle c wm sg ix pid wm.length :=
    ⟨S.bounds, Nat.le_refl _, fun i => (i.val == q) || decide (i.val < n), fun i hi => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      rcases hi with rfl | hLt
      · exact hndQ
      · exact of_decide_eq_true (S.full i hLt)⟩
  exact b.key_ne (i := ⟨q, hq⟩) (j := ⟨j, Nat.lt_of_lt_of_le hj hn⟩)
    (fun h => hne (congrArg Fin.val h)) (by simp [b]) (by simp [b, hj])

private theorem localModel_apply_other (hLen : 11 ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {k : Pubkey} (neV : k ≠ (wm[0]'(by omega)).key) (neR : k ≠ (wm[1]'(by omega)).key) :
    (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
  rw [hEv]
  change (Contract.words (wm[1]'(by omega)).key fs₂).apply
    ((Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty) k = c.acctOrEmpty k
  rw [words_apply_other _ _ _ _ neR, words_apply_other _ _ _ _ neV]

private theorem eval_query_facts {hLen : 11 ≤ wm.length} (S : Prefix (11 + m) c wm sg ix pid)
    (_hLenM : 11 + m ≤ wm.length) {v : WithdrawRead} {res : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂)) :
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    let core := (wm[10]'(by omega)).key
    (c.acctOrEmpty vault).owner = pid ∧ (c.acctOrEmpty vault).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat ∧
    (recOf c receipt).owner = owner ∧
    (c.acctOrEmpty pfl).owner = core ∧ (c.acctOrEmpty pfl).data.size = PflOff.size.toNat ∧
    (pflOf c pfl).magic = MAGIC_PORTFOLIO ∧
    (pflOf c pfl).capital.toNat + (pflOf c pfl).totalLockedMm.toNat < 2 ^ 64 ∧
    v.bump = byteArrayRead (c.acctOrEmpty vault).data PvOff.pdaBump.toNat ∧
    v.preIm = (pflOf c pfl).totalIm ∧
    v.freeCap = (pflOf c pfl).capital ∧ v.lockedMm = (pflOf c pfl).totalLockedMm ∧
    res.payout = vaultWithdrawPayout c vault receipt pfl ix ∧
    res.newTotSh = (vaultOf c vault).totalShares - ixReq ix ∧
    res.newRecSh = (recOf c receipt).shares - ixReq ix ∧
    res.newVaultPend = (vaultOf c vault).totalPending -
      (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
    res.newRecPend = (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
    res.newCum = pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares (recOf c receipt).pending c.slot
      (recOf c receipt).lastAccrual := by
  obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, ⟨ownV, szV, _⟩, _, _, _, ownR, szR, _, _, ownRec, _, ownP, szP, magP, hV⟩ := hRead
  have hSzEq {j : Nat} (hj : j < wm.length) {sz : UInt64}
      (h : UInt64.ofNat (c.acctOrEmpty (wm[j]'hj).key).data.size = sz) :
      (c.acctOrEmpty (wm[j]'hj).key).data.size = sz.toNat := by
    have hLt : (c.acctOrEmpty (wm[j]'hj).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem hj))
    have h1 := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at h1
  have hSubEq : ∀ a b r, (Query.Scalar.sub a b).eval = .ok r → r = a - b := by
    intro a b r hs
    dsimp only [Query.Scalar.sub] at hs
    split at hs
    · cases hs
      rfl
    · cases hs
  have hAddEq : ∀ a b r, (Query.Scalar.add a b).eval = .ok r → r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 := by
    intro a b r ha
    dsimp only [Query.Scalar.add] at ha
    split at ha
    · rename_i hLt
      cases ha
      exact ⟨rfl, hLt⟩
    · cases ha
  have hMulEq : ∀ a b d r, (Query.Scalar.mulDiv a b d).eval = .ok r → r = proRata a b d := by
    intro a b d r hm
    dsimp only [Query.Scalar.mulDiv] at hm
    split at hm
    · cases hm
      rfl
    · cases hm
  dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
  obtain ⟨_, _, _, _, _, hSub, _, _, hAdd, _, hLive, _, _, _, _, hCap, hEq⟩ := hComp
  obtain ⟨rfl, hCapFit⟩ := hAddEq _ _ _ hAdd
  have hSubR := hSubEq _ _ _ hSub
  have hLiveR := hMulEq _ _ _ _ hLive
  have hCapR := hMulEq _ _ _ _ hCap
  subst hSubR hLiveR hCapR
  cases hV
  refine ⟨of_decide_eq_true ownV, hSzEq (by omega) szV, of_decide_eq_true ownR, hSzEq (by omega) szR,
    of_decide_eq_true ownRec, of_decide_eq_true ownP, hSzEq (by omega) szP, magP, hCapFit,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [← hEq]
    rfl

def vaultLocalWrites (vSlot rSlot : AccountView) (q : Ptr) : Prop :=
  inSpan (dataPtr vSlot) PvOff.size q ∨ inSpan (dataPtr rSlot) PvRecOff.size q

private theorem trail_metaIsWritable_false (keys : List Pubkey) (k : Pubkey) :
    metaIsWritable (keys.map (⟨·, false⟩)) k = false := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, metaIsWritable, List.any_cons, Bool.and_false, Bool.false_or]
    exact ih

private theorem coreCollat_metaWr_iff (dex pfl auth dest mint dexV tok : Pubkey) (trail : List Pubkey)
    (k : Pubkey) :
    metaIsWritable (coreCollatMetas dex pfl auth dest mint dexV tok trail) k = true ↔
      k = dex ∨ k = pfl ∨ k = dest ∨ k = dexV := by
  have hT := trail_metaIsWritable_false trail k
  simp only [metaIsWritable] at hT
  simp only [coreCollatMetas, metaIsWritable, List.any_append, List.any_cons, List.any_nil,
    hT, Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem midOther_eq (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (j : Nat) (hj : j < 11 + m) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty
      (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key =
      c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
  localModel_apply_other (Nat.le_trans (Nat.le_add_right 11 m) hLenM) en
    (prefix_key_ne S hLenM hj (by omega) h0) (prefix_key_ne S hLenM hj (by omega) h1)

private theorem midCore_eqs (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let midDb := (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty
    midDb (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key ∧
    midDb (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key ∧
    midDb (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key ∧
    midDb (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key :=
  ⟨midOther_eq S hLenM en 4 (by omega) (by decide) (by decide),
   midOther_eq S hLenM en 5 (by omega) (by decide) (by decide),
   midOther_eq S hLenM en 8 (by omega) (by decide) (by decide),
   midOther_eq S hLenM en 3 (by omega) (by decide) (by decide)⟩

private theorem grants_and_body_enabled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (ledger : VaultCoreLedger S hLenM stack linked pay) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let cScope := coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM)
    let pda := vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key
    let midDb := (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty
    (⟨pid, wm, sg⟩ : Scope).grants cScope pda ∧
    (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key midDb pay).Enabled pda cScope midDb := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨v, res, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
    (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
    (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  obtain ⟨hMidDex, hMidPfl, hMidV, hMidDst⟩ := midCore_eqs S hLenM en
  have hMetaWr := coreCollat_metaWr_iff (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[6]'(by omega)).key
    (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[9]'(by omega)).key
    (vaultTrailKeys hLenM)
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · rcases (hMetaWr k).mp hk with rfl | rfl | rfl | rfl
    · exact ledger.wrDex
    · exact ledger.wrPfl
    · exact ledger.wrDest
    · exact ledger.wrDexVault
  · simp only [coreCollatScope, List.mem_singleton] at hk
    exact Or.inr (Or.inl ⟨rfl, hk⟩)
  · exact PromiseCoreDebitFwd.coreCollatContract_enabled_of_spl
      (pid := pid) (core := (wm[10]'(by omega)).key) (auth := (wm[6]'(by omega)).key) rfl
      ((hMetaWr _).mpr (.inl rfl)) ((hMetaWr _).mpr (.inr (.inl rfl)))
      ((hMetaWr _).mpr (.inr (.inr (.inr rfl)))) ((hMetaWr _).mpr (.inr (.inr (.inl rfl))))
      (hMidDex.symm ▸ ledger.dexOwner) (hMidPfl.symm ▸ hQ.2.2.2.2.2.1)
      (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
      (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
      (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
      (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
      (hMidV.symm ▸ ledger.transfer.srcOwner) (hMidDst.symm ▸ ledger.transfer.dstOwner)
      (hMidV.symm ▸ ledger.transfer.srcSize ▸ by decide)
      (hMidDst.symm ▸ ledger.transfer.dstSize ▸ by decide)
      (hMidV.symm ▸ UInt64.le_iff_toNat_le.mpr ledger.transfer.debit)
      (hMidDst.symm ▸ ledger.transfer.credit)

private theorem withdrawVault_route_linked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) (sp : UInt64)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let clk : SolanaM UInt64 := fun s =>
      withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10)
        (swapCpi runtime linked s)
    PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp)) =
      (withdrawAction (UInt64.ofNat wm.length)).run clk
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) (vEntry S sp) := by
  dsimp only
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let s0 := vEntry S sp
  let st := swapCpi runtime linked s0
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  obtain ⟨hLen9, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hFull := withdrawVault_required S (by omega) hLen
  have hDec0 := Query.decodeSlots S.slots (l := 9) (withdrawVaultIndex hLen) hFull (t := s0) (fun _ _ => rfl) hLen9
  have hDecSt := Query.decodeSlots S.slots (l := 9) (withdrawVaultIndex hLen) hFull (t := st) (fun _ _ => rfl) hLen9
  have hEnough : decide ((Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len ≥ 9) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    have hIxEq : (Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len.toNat = ix.size :=
      S.slots.ixSlice_len_toNat
    rw [hIxEq]
    exact hLen9
  have hQ0 : (withdrawAction (UInt64.ofNat wm.length)).read.run
      (Query.slotCursor S.slots (withdrawVaultIndex hLen)) s0 = .ok rd s0 := by
    change withdrawQuery.run (Query.slotCursor S.slots (withdrawVaultIndex hLen)) s0 = .ok rd s0
    rw [withdrawQuery.valid hDec0 (withdrawVault_bounded (UInt64.ofNat wm.length) _ hLen9)]
    change Query.result s0 ((withdrawAction (UInt64.ofNat wm.length)).read.eval _) = _
    rw [hRead]
    rfl
  have hQSt : (withdrawAction (UInt64.ofNat wm.length)).read.run
      (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st = .ok rd st := by
    change withdrawQuery.run (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st = .ok rd st
    rw [withdrawQuery.valid hDecSt (withdrawVault_bounded (UInt64.ofNat wm.length) _ hLen9)]
    change Query.result st ((withdrawAction (UInt64.ofNat wm.length)).read.eval _) = _
    rw [hRead]
    rfl
  refine (withdrawVault_route_mem (n := 11 + m) S (by omega) hLen tag sp (st := st) rfl).trans ?_
  unfold Query.CpiUpdate2.run
  rw [bind_ok (require_succeeds _ _ _ hEnough), bind_ok (require_succeeds _ _ _ hEnough),
    bind_ok hQSt, bind_ok hQ0]
  exact bind_same_first _ _ _ _ _ rfl

private def vaultTrailViews (S : Prefix (11 + m) c wm sg ix pid) : List AccountView :=
  List.ofFn fun k : Fin m => S.slots.slotPtr (11 + k.val)

private theorem routeViews_eq_vault (S : Prefix (11 + m) c wm sg ix pid) :
    routeViews S (vaultRoute m) =
      [S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6, S.slots.slotPtr 3,
       S.slots.slotPtr 7, S.slots.slotPtr 8, S.slots.slotPtr 9] ++ vaultTrailViews S := by
  apply List.ext_getElem
  · simp only [routeViews, vaultTrailViews, List.length_ofFn, List.length_append, List.length_cons, List.length_nil]
  · intro i h1 h2
    simp only [routeViews, List.getElem_ofFn, vaultRoute]
    by_cases h7 : i < 7
    · rw [dite_eq_left h7, List.getElem_append_left (show i < [_, _, _, _, _, _, _].length by
        simp only [List.length_cons, List.length_nil]
        omega)]
      rcases vaultRoute_lt7_cases i h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    · rw [dite_eq_right h7, List.getElem_append_right (show [_, _, _, _, _, _, _].length ≤ i by
        simp only [List.length_cons, List.length_nil]
        omega)]
      simp only [vaultTrailViews, List.getElem_ofFn, List.length_cons, List.length_nil]

private theorem routeEntries_eq_vault (S : Prefix (11 + m) c wm sg ix pid) :
    routeEntries S (vaultRoute m) =
      withdrawEntries (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 3)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) ++
      (vaultTrailViews S).map (fun v => (v, (0 : UInt8), (0 : UInt8))) := by
  apply List.ext_getElem
  · simp only [routeEntries, withdrawEntries, vaultTrailViews, List.length_ofFn, List.length_append,
      List.length_cons, List.length_nil, List.length_map]
  · intro i h1 h2
    simp only [routeEntries, List.getElem_ofFn, vaultRoute]
    by_cases h7 : i < 7
    · rw [dite_eq_left h7, List.getElem_append_left (show i < (withdrawEntries ..).length by
        simp only [withdrawEntries, List.length_cons, List.length_nil]
        omega)]
      rcases vaultRoute_lt7_cases i h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    · rw [dite_eq_right h7, List.getElem_append_right (show (withdrawEntries ..).length ≤ i by
        simp only [withdrawEntries, List.length_cons, List.length_nil]
        omega)]
      simp only [List.getElem_map, vaultTrailViews, List.getElem_ofFn, withdrawEntries,
        List.length_cons, List.length_nil]

/-- Staged-CPI context right before `cpiVaultTransfer7`, shared by `vault_core_inputs`,
    `vault_after_run`, and `withdrawVault_cpi_writeback` for both idle (`m = 0`) and open (`m > 0`) portfolios. -/
private structure VaultStagedCtx (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (sp : UInt64) (v : SvmState) : Prop where
  vRoom : StackRoom v 1209
  frameSV : MemStackOr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) v
    (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  cfgSV : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) v
  validSt : ValidSerializedInput (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
    ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size)
  hLenS : 11 + m ≤ S.slots.specs.length
  ndM : ∀ j (hj : j < 11 + m), (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false
  vReg : Region ACC_MEM_LO S.slots.specs 0 (S.slots.dataPtr 0) PvOff.size
  rReg : Region ACC_MEM_LO S.slots.specs 1 (S.slots.dataPtr 1) PvRecOff.size
  headers : ∀ j, j < 11 + m →
    inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
      (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  txInv : TxInv c wm sg ix pid (linkedCore reg (d + 1) fb (caller :: stack) linked) linked v
  distinct : (List.map (accKey v) (routeViews S (vaultRoute m))).Nodup
  slots : ∀ e ∈ routeEntries S (vaultRoute m), AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0)

private abbrev vaultCallLayout (S : Prefix (11 + m) c wm sg ix pid) (sp : UInt64) : CpiBufLayout :=
  TypedVaultCpiForward.layout (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
    (S.slots.slotPtr 3) (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
    (sp - 1208) (vaultTrailViews S)

private theorem vaultCallIdx (S : Prefix (11 + m) c wm sg ix pid) :
    ∀ z ∈ routeViews S (vaultRoute m), ∃ j : Fin (7 + m), S.slots.slotPtr (vaultRoute m j).1.val = z :=
  fun _ hz => List.mem_ofFn.mp hz

private theorem VaultStagedCtx.callHdrs {S : Prefix (11 + m) c wm sg ix pid} {hLenM : 11 + m ≤ wm.length}
    {sp : UInt64} {v : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v) :
    ∀ z ∈ routeViews S (vaultRoute m), inAccMem z 88 := fun z hz =>
  let ⟨j, eq⟩ := vaultCallIdx S z hz
  eq ▸ (ctx.headers _ (vaultRoute m j).1.isLt).1

private theorem VaultStagedCtx.geometry {S : Prefix (11 + m) c wm sg ix pid} {hLenM : 11 + m ≤ wm.length}
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m))) :
    CpiSlotsGeom
      (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr (routeViews S (vaultRoute m)))
      (routeViews S (vaultRoute m)) :=
  serialized_geometry ctx.validSt (v := v) (views := routeViews S (vaultRoute m))
    (fun z hz => let ⟨j, eq⟩ := vaultCallIdx S z hz
      ⟨_, Nat.lt_of_lt_of_le (vaultRoute m j).1.isLt ctx.hLenS, ctx.ndM _ (vaultRoute m j).1.isLt, eq.symm⟩)
    (fun z hz => by
      obtain ⟨j, rfl⟩ := vaultCallIdx S z hz
      exact (HdrEq.of_avoids ctx.frameSV (ctx.headers _ (vaultRoute m j).1.isLt).1
        (ctx.headers _ (vaultRoute m j).1.isLt).2).dataLen)
    ctx.distinct wire.infosEnd

private theorem vault_cpi_preamble
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (hPflSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m))) :
    let inv := (vaultCallLayout S v.stackSp).call.inv u
    let resList := expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr (routeViews S (vaultRoute m))
    resolveCpiInfos u.mem inv = some resList ∧
    (resList.map (cpiInfoKey u.mem)).Nodup ∧
    memReadPubkey u.mem inv.progKeyPtr = (wm[10]'(by omega)).key ∧
    resList.length = 7 + m ∧
    resList.length ≤ 255 ∧
    isIndirectReentrancy inv (caller :: stack) (wm[10]'(by omega)).key = false ∧
    (∀ info ∈ inv.infos, info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  let bM := bundleM S hLenM
  let st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)
  have hMap : (routeEntries S (vaultRoute m)).map Prod.fst = routeViews S (vaultRoute m) := by
    simp [routeEntries, routeViews, List.map_ofFn, Function.comp_def]
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered wire ctx.vRoom.2 ctx.callHdrs hMap ctx.distinct
  have hp := ctx.headers 10 (by omega)
  have hKeyInv : memReadPubkey u.mem ((vaultCallLayout S v.stackSp).call.inv u).progKeyPtr =
      (wm[10]'(by omega)).key :=
    ((wire.programKey_inAccMem hp.1 ctx.vRoom.2).trans
      (HdrEq.of_avoids ctx.frameSV hp.1 hp.2).key).trans (AccountImage.of_input bM (st := st) rfl ⟨10, by omega⟩ rfl).1
  have hInfoLen : (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr
      (routeViews S (vaultRoute m))).length = 7 + m := by
    have hl : ∀ (base : Ptr) (vs : List AccountView), (expectedCpiInfosList v base vs).length = vs.length := by
      intro base vs
      induction vs generalizing base with
      | nil => rfl
      | cons _ _ ih => simp [expectedCpiInfosList, ih]
    rw [hl]
    simp [routeViews]
  have hCount : (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr
      (routeViews S (vaultRoute m))).length ≤ 255 := by
    have := ledger.mktLimit
    omega
  have hStackOk : isIndirectReentrancy ((vaultCallLayout S v.stackSp).call.inv u) (caller :: stack)
      (wm[10]'(by omega)).key = false := by
    change ((caller :: stack).contains (wm[10]'(by omega)).key && (wm[10]'(by omega)).key != caller) = false
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    by_cases eq : (wm[10]'(by omega)).key = caller
    · exact .inr eq
    · have hNoRe := ledger.noReentry
      exact .inl (by simp [eq, hNoRe])
  have hSizes := info_sizes wire ctx.vRoom.2 ctx.callHdrs (by
    intro z hz
    obtain ⟨j, rfl⟩ := vaultCallIdx S z hz
    obtain ⟨hdr, clean⟩ := ctx.headers _ (vaultRoute m j).1.isLt
    rw [(HdrEq.of_avoids ctx.frameSV hdr clean).dataLen]
    have img := (AccountImage.of_input bM (st := st) rfl (vaultRoute m j).1 rfl).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [show S.slots.slotPtr (vaultRoute m j).1.val = bM.slotPtr (vaultRoute m j).1.val from rfl, img.size]
    unfold vaultRoute
    by_cases h7 : j.val < 7
    · simp only [h7, ↓reduceDIte]
      rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
      all_goals simp only [h]
      · exact ledger.dexSize.symm ▸ by decide
      · exact hPflSz.symm ▸ by decide
      · exact ledger.authMax
      · exact ledger.transfer.dstSize.symm ▸ by decide
      · exact ledger.transfer.mintSize.symm ▸ by decide
      · exact ledger.transfer.srcSize.symm ▸ by decide
      · exact ledger.tokenMax
    · simp only [h7, ↓reduceDIte]
      exact ledger.trailMax ⟨j.val - 7, by omega⟩)
  exact ⟨res, nd, hKeyInv, hInfoLen, hCount, hStackOk, hSizes⟩

private theorem vault_core_forwarded
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) inner linked' ret = some cs)
    (j : Fin (7 + m)) :
    let e := vaultRoute m j
    let bM := bundleM S hLenM
    let st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)
    Forwarded st u cs (S.slots.slotPtr e.1.val)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) j.val)
      e.2.1 e.2.2 ∧
    accKey st (S.slots.slotPtr e.1.val) = bM.key e.1 ∧
    AccountImage st (S.slots.slotPtr e.1.val) (bM.acct e.1) := by
  obtain ⟨hdr, clean⟩ := ctx.headers (vaultRoute m j).1.val (vaultRoute m j).1.isLt
  have hMap : (routeEntries S (vaultRoute m)).map Prod.fst = routeViews S (vaultRoute m) := by
    simp [routeEntries, routeViews, List.map_ofFn, Function.comp_def]
  exact ⟨Forwarded.of_ordered wire ctx.vRoom.2 priv hMap ctx.callHdrs ctx.distinct hRun
    (Forwarded.route_entry (fun r : Fin (11 + m) => S.slots.slotPtr r.val) (vaultRoute m) rfl j)
    (HdrEq.of_avoids ctx.frameSV hdr clean) ctx.slots,
    AccountImage.of_input (bundleM S hLenM)
      (st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
      rfl (vaultRoute m j).1 rfl⟩

private theorem vault_core_image
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) inner linked' ret = some cs)
    (j : Fin (7 + m)) (ne0 : (vaultRoute m j).1.val ≠ 0) (ne1 : (vaultRoute m j).1.val ≠ 1)
    {len : UInt64} (sz : ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat) :
    AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) j.val)
      ((bundleM S hLenM).acct (vaultRoute m j).1) := by
  obtain ⟨f, _, img⟩ := vault_core_forwarded S hLenM ctx wire priv hRun j
  let idx := (vaultRoute m j).1
  have regJ := record ctx.validSt (Nat.lt_of_lt_of_le idx.isLt ctx.hLenS) (ctx.ndM idx.val idx.isLt)
    (UInt64.le_of_eq (img.length sz).symm)
  have clean : Avoids (S.slots.dataPtr idx.val) len (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    Avoids.spans₂ (regJ.disjoint ctx.vReg ctx.validSt ne0) (regJ.disjoint ctx.rReg ctx.validSt ne1)
  have hBefore : AccMemUnchanged
      (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) u
      (S.slots.dataPtr idx.val) len := fun ptr within =>
    (ctx.frameSV.accMemUnchanged regJ.span clean ptr within).trans
      (wire.above ptr (Nat.le_trans ctx.vRoom.2 (Nat.le_trans regJ.span.1 within.1))).symm
  exact f.image img sz ⟨Nat.le_trans (by decide) regJ.span.1, regJ.span.2⟩ hBefore

private theorem vaultRoute_idx (m : Nat) :
    vaultRoute m ⟨0, by omega⟩ = (⟨4, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨1, by omega⟩ = (⟨5, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨2, by omega⟩ = (⟨6, by omega⟩, 0, 1) ∧
    vaultRoute m ⟨3, by omega⟩ = (⟨3, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨4, by omega⟩ = (⟨7, by omega⟩, 0, 0) ∧
    vaultRoute m ⟨5, by omega⟩ = (⟨8, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨6, by omega⟩ = (⟨9, by omega⟩, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [vaultRoute]

private theorem routed_image (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {cs : SvmState} {vs : List SerializedAccSpec}
    (hImgOf : ∀ j : Fin (7 + m), (vaultRoute m j).1.val ≠ 0 → (vaultRoute m j).1.val ≠ 1 → ∀ {len : UInt64},
      ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat →
      AccountImage cs (accPtr ACC_MEM_LO vs j.val) ((bundleM S hLenM).acct (vaultRoute m j).1))
    {j : Fin (7 + m)} {r : Fin (11 + m)} {w sgBit : UInt8} (hRt : vaultRoute m j = (r, w, sgBit))
    (ne0 : r.val ≠ 0) (ne1 : r.val ≠ 1) {len : UInt64}
    (sz : (c.acctOrEmpty (wm[r.val]'(Nat.lt_of_lt_of_le r.isLt hLenM)).key).data.size = len.toNat) :
    AccountImage cs (accPtr ACC_MEM_LO vs j.val)
      (c.acctOrEmpty (wm[r.val]'(Nat.lt_of_lt_of_le r.isLt hLenM)).key) := by
  have hEq : (bundleM S hLenM).acct (vaultRoute m j).1 =
      c.acctOrEmpty (wm[r.val]'(Nat.lt_of_lt_of_le r.isLt hLenM)).key := by
    rw [hRt]
    rfl
  exact hEq ▸ hImgOf j (by
    rw [hRt]
    exact ne0) (by
    rw [hRt]
    exact ne1) (hEq.symm ▸ sz)

private theorem collat_checks_of_forwarded
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    {s u cs : SvmState} {vs : List SerializedAccSpec}
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (hPflOwn : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hPflSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hPflMag : (pflOf c (wm[5]'(by omega)).key).magic = MAGIC_PORTFOLIO)
    (hCapFit : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64)
    (posPay : 0 < pay)
    (layout : CalleeEntry cs vs 9) (vlen : vs.length = 7 + m) (hSlotCs : cs.slot = c.slot)
    (hFwd : ∀ j : Fin (7 + m), let e := vaultRoute m j
      let bM := bundleM S hLenM
      Forwarded s u cs (S.slots.slotPtr e.1.val) (accPtr ACC_MEM_LO vs j.val) e.2.1 e.2.2 ∧
      accKey s (S.slots.slotPtr e.1.val) = bM.key e.1 ∧
      AccountImage s (S.slots.slotPtr e.1.val) (bM.acct e.1))
    (hImgOf : ∀ j : Fin (7 + m), (vaultRoute m j).1.val ≠ 0 → (vaultRoute m j).1.val ≠ 1 → ∀ {len : UInt64},
      ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat →
      AccountImage cs (accPtr ACC_MEM_LO vs j.val) ((bundleM S hLenM).acct (vaultRoute m j).1))
    (hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key)
    (hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1) = pay)
    (callerPid : cs.callerProgramId = pubkeyToBytes (wm[10]'(by omega)).key)
    (hBudget : cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)) :
    PromiseCoreDebitFwd.CollatChecks cs vs ∧ PromiseCoreDebitFwd.Payment cs vs := by
  have hGe7 : 7 ≤ vs.length := by omega
  have hLt7 (r : Nat) (hr : r < 7) : r < vs.length := by omega
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := vaultRoute_idx m
  have hKeyEq (j : Fin (7 + m)) : accKey cs (accPtr ACC_MEM_LO vs j.val) =
      (bundleM S hLenM).key (vaultRoute m j).1 :=
    (hFwd j).1.key.trans (hFwd j).2.1
  have hImgDex := routed_image S hLenM hImgOf r0 (show (4 : Nat) ≠ 0 by decide)
    (show (4 : Nat) ≠ 1 by decide) ledger.dexSize
  have hImgPfl := routed_image S hLenM hImgOf r1 (show (5 : Nat) ≠ 0 by decide)
    (show (5 : Nat) ≠ 1 by decide) hPflSz
  have hImgDst := routed_image S hLenM hImgOf r3 (show (3 : Nat) ≠ 0 by decide)
    (show (3 : Nat) ≠ 1 by decide) (len := 165) ledger.transfer.dstSize
  have hImgMint := routed_image S hLenM hImgOf r4 (show (7 : Nat) ≠ 0 by decide)
    (show (7 : Nat) ≠ 1 by decide) (len := 82) ledger.transfer.mintSize
  have hImgV := routed_image S hLenM hImgOf r5 (show (8 : Nat) ≠ 0 by decide)
    (show (8 : Nat) ≠ 1 by decide) (len := 165) ledger.transfer.srcSize
  have hTrailImg (k : Fin m) :
      accKey cs (accPtr ACC_MEM_LO vs (7 + k.val)) = (wm[11 + k.val]'(by omega)).key ∧
      AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val))
        (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key) := by
    have hRt : vaultRoute m ⟨7 + k.val, by omega⟩ = (⟨11 + k.val, by omega⟩, 0, 0) := by
      simp [vaultRoute, show ¬ (7 + k.val < 7) by omega]
    have hSzK : (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data.size =
        (UInt64.ofNat (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data.size).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ledger.trailMax k) (by decide))]
    refine ⟨(hKeyEq ⟨7 + k.val, by omega⟩).trans (by
      rw [hRt]
      rfl),
      routed_image S hLenM hImgOf hRt (show 11 + k.val ≠ 0 by omega) (show 11 + k.val ≠ 1 by omega) hSzK⟩
  have rDex := hImgDex.recordRegion layout (hLt7 0 (by decide)) ledger.dexSize
  have rPfl := hImgPfl.recordRegion layout (hLt7 1 (by decide)) hPflSz
  have hK0 : accKey cs (accPtr ACC_MEM_LO vs 0) = (wm[4]'(by omega)).key :=
    (hKeyEq ⟨0, by omega⟩).trans (by
      rw [r0]
      rfl)
  have hK2 : accKey cs (accPtr ACC_MEM_LO vs 2) = (wm[6]'(by omega)).key :=
    (hKeyEq ⟨2, by omega⟩).trans (by
      rw [r2]
      rfl)
  have hK4 : accKey cs (accPtr ACC_MEM_LO vs 4) = (wm[7]'(by omega)).key :=
    (hKeyEq ⟨4, by omega⟩).trans (by
      rw [r4]
      rfl)
  have hK5 : accKey cs (accPtr ACC_MEM_LO vs 5) = (wm[8]'(by omega)).key :=
    (hKeyEq ⟨5, by omega⟩).trans (by
      rw [r5]
      rfl)
  have hTokKey : accKey cs (accPtr ACC_MEM_LO vs 6) = splTokenProgId :=
    ((hKeyEq ⟨6, by omega⟩).trans (by
      rw [r6]
      rfl)).trans ledger.tokenProg
  have hDexMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO vs 0)) = MAGIC_DEX := by
    have eq1 := rb_u32_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans ledger.dexMagic
  have hPflMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO vs 1)) = MAGIC_PORTFOLIO := by
    have eq1 := rb_u32_of_mem (hImgPfl.data hPflSz) rPfl.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans hPflMag
  have hCapCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.capitalOff) =
      (pflOf c (wm[5]'(by omega)).key).capital :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.capitalOff) (by decide)).symm
  have hLkCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.totalLockedMmOff) =
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.totalLockedMmOff) (by decide)).symm
  have hImCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.totalImOff) =
      (pflOf c (wm[5]'(by omega)).key).totalIm :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.totalImOff) (by decide)).symm
  have hTotFit : ((pflOf c (wm[5]'(by omega)).key).capital - pay).toNat +
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64 := by
    have hLe : pay.toNat ≤ (pflOf c (wm[5]'(by omega)).key).capital.toNat :=
      UInt64.le_iff_toNat_le.mp ledger.pflCapital
    rw [UInt64.toNat_sub_of_le _ _ ledger.pflCapital]
    have hCF : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
        (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64 := hCapFit
    dsimp only [pflOf] at hCF hLe ⊢
    omega
  have hMargin : (pflOf c (wm[5]'(by omega)).key).totalIm ≤
      (pflOf c (wm[5]'(by omega)).key).capital - pay + (pflOf c (wm[5]'(by omega)).key).totalLockedMm := by
    rcases ledger.pflExitGate with h0 | hLe5
    · rw [h0]
      exact UInt64.zero_le
    · refine UInt64.le_trans hLe5 (UInt64.le_iff_toNat_le.mpr ?_)
      have h5 : (5 : UInt64).toNat = 5 := rfl
      rw [UInt64.toNat_div, h5]
      exact Nat.div_le_self _ 5
  have hWr0 : cs.readU8 (accPtr ACC_MEM_LO vs 0 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨0, by omega⟩).1.write (by simp [r0])
  have hWr1 : cs.readU8 (accPtr ACC_MEM_LO vs 1 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨1, by omega⟩).1.write (by simp [r1])
  have hWr3 : cs.readU8 (accPtr ACC_MEM_LO vs 3 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨3, by omega⟩).1.write (by simp [r3])
  have hWr5 : cs.readU8 (accPtr ACC_MEM_LO vs 5 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨5, by omega⟩).1.write (by simp [r5])
  have hSg2 : cs.readU8 (accPtr ACC_MEM_LO vs 2 + ABI.accIsSignerOffset) ≠ 0 :=
    (hFwd ⟨2, by omega⟩).1.sign (by simp [r2])
  have hOwn0 : readPubkey cs (ownerPtr (accPtr ACC_MEM_LO vs 0)) =
      readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) :=
    hImgDex.owner.trans (ledger.dexOwner.trans hProgEq.symm)
  have hOwn1 : readPubkey cs (ownerPtr (accPtr ACC_MEM_LO vs 1)) =
      readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) :=
    hImgPfl.owner.trans (hPflOwn.trans hProgEq.symm)
  refine ⟨⟨layout.valid, hGe7, fun j hj => layout.full j (hLt7 j hj), hSg2,
    fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hWr0
      · exact hWr1,
    fun j hj => match j, hj with
      | 0, _ => hOwn0
      | 1, _ => hOwn1,
    hImgDex.length ledger.dexSize, hDexMagCs, hImgPfl.length hPflSz, hPflMagCs,
    hK0.trans (ledger.pflDex.symm.trans
      (rb_pubkey_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.dexOff) (by decide))),
    hK2.trans (ledger.pflOwner.symm.trans
      (rb_pubkey_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.ownerOff) (by decide))),
    hTokKey,
    hK4.trans (ledger.dexMint.symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.quoteMintOff) (by decide))),
    hK5.trans (ledger.dexVault.symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultPdaOff) (by decide))),
    hImgMint.owner.trans ledger.transfer.mintOwner, hImgV.owner.trans ledger.transfer.srcOwner,
    layout.distinctKeys (hLt7 3 (by decide)) (hLt7 5 (by decide)) (by decide), hAmt ▸ posPay,
    hAmt ▸ hCapCs ▸ ledger.pflCapital, hAmt ▸ hCapCs ▸ hLkCs ▸ hTotFit, hAmt ▸ hCapCs ▸ hLkCs ▸ hImCs ▸ hMargin,
    hAmt ▸ (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.totalCapitalOff) (by decide)) ▸
      ledger.dexTotalCap,
    hAmt ▸ (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultBalanceOff) (by decide)) ▸
      ledger.dexBalance,
    ledger.collatFresh cs vs layout.valid hSlotCs vlen (fun j hj => layout.full j (vlen.symm ▸ hj))
      hProgEq hImgPfl hTrailImg⟩, ?_⟩
  refine ⟨layout.transfer (hLt7 6 (by decide)) (hLt7 5 (by decide)) (hLt7 4 (by decide)) (hLt7 3 (by decide))
    (hLt7 5 (by decide)) (by decide) hTokKey hWr5 hWr3 hImgV hImgMint hImgDst ?_ hBudget hDirect, ?_,
    hK5.symm ▸ ledger.vaultCurve⟩
  · rw [hK4, hK5, hAmt, (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.decimalsOff) (by decide)).symm]
    exact ledger.transfer
  · rw [show readPubkey cs (keyPtr (accPtr ACC_MEM_LO vs 0)) = (wm[4]'(by omega)).key from hK0,
      (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.vaultBumpOff) (by decide)).symm, callerPid, hK5]
    exact ledger.vaultPda

/-- Pure pre-state account size/owner/magic facts required by `cpiVaultTransfer7` (shared between
    Op 3 `WithdrawVault` and Op 9 `SettleMaturedWithdrawVault`). -/
structure VaultCpiFacts (c : Chain) (wm : List TxAccMeta) (hLen : 11 ≤ wm.length) : Prop where
  vaultSize : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat
  recSize : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat
  pflOwner : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key
  pflSize : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat
  pflMagic : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO
  capFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
    (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64

private theorem vault_core_inputs_of_facts
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (facts : VaultCpiFacts c wm (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hAlloc : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hSlotU : u.slot = c.slot)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (bytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true) :
    PromiseCoreDebitFwd.CollatInputs reg d fb caller (wm[10]'(by omega)).key stack linked u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) := by
  intro cs hRun
  obtain ⟨res, nd, _, hInfoLen, _, _, _⟩ := vault_cpi_preamble S hLenM ledger facts.pflSize ctx wire
  have layout : CalleeEntry cs (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) 9 := by
    have l := CalleeEntry.of_marshal hRun res nd
    rw [wire.dataLen] at l
    exact l
  have vlen : (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)).length = 7 + m := by
    rw [cpiCalleeAccSpecs_length res, hInfoLen]
  obtain ⟨_, _, _, callerPid, txAlloc, _⟩ := marshalCpiCalleeStateWith_elim hRun
  have hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) + 8 + 9) =
      (wm[10]'(by omega)).key := by
    have pg := marshalCpiCalleeState_progId hRun
    rw [wire.dataLen] at pg
    exact pg
  have hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans bytes)).2
  have hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
    have hLnk : cs.linkedCalleeProgs = linked := by
      unfold marshalCpiCalleeStateWith at hRun
      split at hRun
      · cases hRun
        rfl
      · cases hRun
    exact hLnk ▸ ledger.directToken
  have hSlotCs : cs.slot = c.slot := (marshalCpiCalleeStateWith_sysvars hRun).1.trans hSlotU
  exact collat_checks_of_forwarded S hLenM ledger facts.pflOwner facts.pflSize facts.pflMagic
    facts.capFit posPay layout vlen hSlotCs (vault_core_forwarded S hLenM ctx wire priv hRun)
    (fun j h0 h1 => vault_core_image S hLenM ctx wire priv hRun j h0 h1)
    hProgEq hAmt callerPid (txAlloc ▸ hAlloc) hDirect

private theorem vault_core_inputs
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hAlloc : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hSlotU : u.slot = c.slot)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (bytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true) :
    PromiseCoreDebitFwd.CollatInputs reg d fb caller (wm[10]'(by omega)).key stack linked u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨_, _, _, _⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  exact vault_core_inputs_of_facts S hLenM
    ⟨hQ.2.1, hQ.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.1⟩
    posPay ledger ctx hAlloc hSlotU wire bytes priv

private theorem withdrawVault_cpi_writeback_of_facts
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (facts : VaultCpiFacts c wm (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {a : Contract} {mid v u t post : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hMidCore :
      a.apply c.acctOrEmpty (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ (a.apply c.acctOrEmpty) mid)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208)
    (hBytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs)
    (hSlotU : u.slot = c.slot) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
      (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
        (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) a
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay) mid post := by
  let midDb := a.apply c.acctOrEmpty
  let bM := bundleM S hLenM
  let L := vaultCallLayout S v.stackSp
  let inv := L.call.inv u
  let cSpecs := cpiCalleeAccSpecs u.mem inv
  have hPflSz := facts.pflSize
  obtain ⟨res, nd, hKeyInv, hInfoLen, hCount, hStackOk, hSizes⟩ :=
    vault_cpi_preamble S hLenM ledger hPflSz ctx hSpec.wire
  have hBounds := marshal_bounds res nd hCount
    (hSpec.wire.dataLen ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (hSizes i (hSpec.wire.infos.symm ▸ hi)).2)
  have hChild : ∃ cs, marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem inv
      (fun m i => (nested reg (d + 1) fb (caller :: stack) linked (wm[10]'(by omega)).key inv m i).1)
      linked (fun m i => (nested reg (d + 1) fb (caller :: stack) linked (wm[10]'(by omega)).key inv m i).2) =
      some cs := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr hBounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨cs, hRun⟩ := hChild
  obtain ⟨hChecks, hPay⟩ := vault_core_inputs_of_facts S hLenM facts posPay ledger ctx
    (cpiStep_txAlloc_le hSpec.ok.run) hSlotU hSpec.wire hBytes hSpec.ok.privileges cs hRun
  obtain ⟨tCal, hRunOk, hDataFrame, hSplFrame, hDebitV, hCreditD⟩ :=
    collat_linked_paid_exact res nd cfg.dispatch hKeyInv hStackOk hSpec.ok.privileges hRun
      (stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy)
      hSpec.wire.dataLen (amount_packet hBytes).1 hChecks hPay
  have hPropEq : proposal L.call u = commitCpiCalleeWritable u.mem inv tCal := by
    have h1 := hSpec.ok.success
    rw [hSpec.wire.handler, ctx.cfgSV.handler] at h1
    exact (Prod.mk.inj (h1.symm.trans hRunOk)).2
  have hCom : cpiModeOf u inv = .committed :=
    cpiModeOf_committed ((isProgInv_iff_readPubkey (wm[10]'(by omega)).key u inv).mpr hKeyInv)
      (by
        rw [hULinked, ctx.cfgSV.linked]
        exact member)
  have hAmtCs : cs.readU64 (afterAccsPtr ACC_MEM_LO cSpecs + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [hSpec.wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans hBytes)).2
  obtain ⟨r0, r1, _, r3, _, r5, _⟩ := vaultRoute_idx m
  obtain ⟨hMidDex0, hMidPfl0, hMidV0, hMidDst0⟩ := hMidCore
  have hMidDex : midDb (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key := hMidDex0
  have hMidPfl : midDb (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key := hMidPfl0
  have hMidV : midDb (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key := hMidV0
  have hMidDst : midDb (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key := hMidDst0
  have hImgOf : ∀ j : Fin (7 + m), (vaultRoute m j).1.val ≠ 0 → (vaultRoute m j).1.val ≠ 1 → ∀ {len : UInt64},
      ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat →
      AccountImage cs (accPtr ACC_MEM_LO cSpecs j.val) ((bundleM S hLenM).acct (vaultRoute m j).1) :=
    fun j h0 h1 {_} sz => vault_core_image S hLenM ctx hSpec.wire hSpec.ok.privileges hRun j h0 h1 sz
  have hImgDex := routed_image S hLenM hImgOf r0 (show (4 : Nat) ≠ 0 by decide)
    (show (4 : Nat) ≠ 1 by decide) ledger.dexSize
  have hImgPfl := routed_image S hLenM hImgOf r1 (show (5 : Nat) ≠ 0 by decide)
    (show (5 : Nat) ≠ 1 by decide) hPflSz
  have hImgDst := routed_image S hLenM hImgOf r3 (show (3 : Nat) ≠ 0 by decide)
    (show (3 : Nat) ≠ 1 by decide) (len := 165) ledger.transfer.dstSize
  have hImgV := routed_image S hLenM hImgOf r5 (show (8 : Nat) ≠ 0 by decide)
    (show (8 : Nat) ≠ 1 by decide) (len := 165) ledger.transfer.srcSize
  have hFwd : ForwardedCpi S hLenM (vaultRoute m) a mid v u t post cs tCal L.call
      (S.slots.slotPtr 10) ⟨v.stackSp - 1208 + 1120, 9⟩ 1208 9 :=
    { spec := hSpec, vRoom := ctx.vRoom.2, vFrame := hVFrame, postMem := hPostMem, propEq := hPropEq,
      committed := hCom, validCs := hChecks.valid, dataFrame := hDataFrame, routeInj := vaultRoute_inj m,
      vHeaders := fun i => HdrEq.of_avoids ctx.frameSV (ctx.headers i.val i.isLt).1 (ctx.headers i.val i.isLt).2,
      geom := ctx.geometry hSpec.wire, midEnc := hMidEnc,
      wrCaller := fun j _ hwMeta =>
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid bM.hB ctx.txInv.cfg.privileges
          (Nat.lt_of_lt_of_le (vaultRoute m j).1.isLt bM.hLen) (bM.hNonDup (vaultRoute m j).1 rfl)).mpr hwMeta }
  have hRk0 : routeKey hLenM (vaultRoute m) ⟨0, by omega⟩ = (wm[4]'(by omega)).key := by simp [routeKey, r0]
  have hRk1 : routeKey hLenM (vaultRoute m) ⟨1, by omega⟩ = (wm[5]'(by omega)).key := by simp [routeKey, r1]
  have hRk3 : routeKey hLenM (vaultRoute m) ⟨3, by omega⟩ = (wm[3]'(by omega)).key := by simp [routeKey, r3]
  have hRk5 : routeKey hLenM (vaultRoute m) ⟨5, by omega⟩ = (wm[8]'(by omega)).key := by simp [routeKey, r5]
  have hW0 := PromiseCoreDebitFwd.words2SplCallee_of_threeDebit (by omega : 7 ≤ 7 + m) hLenM (vaultRoute m) a
    hChecks.valid hChecks.len hChecks.nd hChecks.dexSize hChecks.pflSize
    (fun j hWr => by
      unfold vaultRoute at hWr
      by_cases h7 : j.val < 7
      · simp only [h7, ↓reduceDIte] at hWr
        rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
        all_goals simp only [h] at hWr
        · exact .inl (Fin.ext h)
        · exact .inr (.inl (Fin.ext h))
        · exact absurd rfl hWr
        · exact .inr (.inr (.inr (Fin.ext h)))
        · exact absurd rfl hWr
        · exact .inr (.inr (.inl (Fin.ext h)))
        · exact absurd rfl hWr
      · simp only [h7, ↓reduceDIte] at hWr
        exact absurd rfl hWr)
    (by
      rw [hRk0]
      change (midDb _).data.size = _
      rw [hMidDex]
      exact ledger.dexSize)
    (by
      rw [hRk1]
      change (midDb _).data.size = _
      rw [hMidPfl]
      exact hPflSz)
    (by
      rw [hRk5]
      change (midDb _).data.size = _
      rw [hMidV]
      exact ledger.transfer.srcSize)
    (by
      rw [hRk3]
      change (midDb _).data.size = _
      rw [hMidDst]
      exact ledger.transfer.dstSize)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      rw [hRk0]
      change AccountImage cs _ (midDb _)
      rw [hMidDex]
      exact hImgDex)
    (by
      rw [hRk1]
      change AccountImage cs _ (midDb _)
      rw [hMidPfl]
      exact hImgPfl)
    (by
      rw [hRk5]
      change AccountImage cs _ (midDb _)
      rw [hMidV]
      exact hImgV)
    (by
      rw [hRk3]
      change AccountImage cs _ (midDb _)
      rw [hMidDst]
      exact hImgDst)
    hAmtCs hSplFrame (hAmtCs ▸ hDebitV) (hAmtCs ▸ hCreditD)
  have hW : Words2SplCallee c hLenM (vaultRoute m) a cs (collatStaged cs cSpecs) tCal cSpecs
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩ Dex.size PflOff.size 165 165
      Dex.totalCapitalOff (byteArrayReadU64 (midDb (wm[4]'(by omega)).key).data Dex.totalCapitalOff.toNat - pay)
      Dex.vaultBalanceOff (byteArrayReadU64 (midDb (wm[4]'(by omega)).key).data Dex.vaultBalanceOff.toNat - pay)
      PortfolioHeader.capitalOff (byteArrayReadU64 (midDb (wm[5]'(by omega)).key).data
        PortfolioHeader.capitalOff.toNat - pay) pay := by
    rw [hRk0, hRk1] at hW0
    exact hW0
  have hNdAll (j : Fin (7 + m)) : (cSpecs[j.val]'(by
      rw [cpiCalleeAccSpecs_length res, hInfoLen]
      exact j.isLt)).isDup = false :=
    (CalleeEntry.of_marshal hRun res nd).full j.val (by
      rw [cpiCalleeAccSpecs_length res, hInfoLen]
      exact j.isLt)
  have hWb := CpiWriteback.of_forwarded_words2_spl
    (child := coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
    hFwd
    (fun q hq ndQ hNotWr => by
      have hExcl (j : Fin (7 + m)) (r : Fin (11 + m)) (w sgBit : UInt8)
          (hRt : vaultRoute m j = (r, w, sgBit)) (hw : w ≠ 0) :
          (wm[r.val]'(Nat.lt_of_lt_of_le r.isLt hLenM)).key ≠ (wm[q]'hq).key := by
        have hNeQ : q ≠ r.val := by
          have := hNotWr j (by
            rw [hRt]
            exact hw)
          rwa [hRt] at this
        exact (canonical_key_ne_of_prefix S hLenM hq ndQ r.isLt hNeQ).symm
      have hNotT := trail_metaIsWritable_false (vaultTrailKeys hLenM) (wm[q]'hq).key
      simp only [metaIsWritable] at hNotT
      simp only [coreCollatScope, coreCollatMetas, metaIsWritable, List.any_append, List.any_cons,
        List.any_nil, hNotT, Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨hExcl ⟨0, by omega⟩ ⟨4, by omega⟩ 1 0 r0 (by decide),
             hExcl ⟨1, by omega⟩ ⟨5, by omega⟩ 1 0 r1 (by decide),
             hExcl ⟨3, by omega⟩ ⟨3, by omega⟩ 1 0 r3 (by decide),
             hExcl ⟨5, by omega⟩ ⟨8, by omega⟩ 1 0 r5 (by decide)⟩)
    hNdAll hW
  rw [hRk0, hRk1, hRk3, hRk5] at hWb
  exact hWb

private theorem withdrawVault_cpi_writeback_of
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {a : Contract} {mid v u t post : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hMidCore :
      a.apply c.acctOrEmpty (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ (a.apply c.acctOrEmpty) mid)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208)
    (hBytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs)
    (hSlotU : u.slot = c.slot) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
      (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
        (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) a
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay) mid post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨_, _, _, _⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  exact withdrawVault_cpi_writeback_of_facts S hLenM
    ⟨hQ.2.1, hQ.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.1⟩
    posPay ledger cfg member ctx hMidCore hMidEnc hVFrame hPostMem hSpec hBytes hULinked hSlotU

/-- Exact two-level CPI writeback proof for `PercolatorVault` Op 3 (`WithdrawVault`), delegating
    committed-slot and forwarded-route memory transport to
    `HandlerCpiForwarded.CpiWriteback.of_forwarded_words2_spl` + `collat_linked_paid_exact` +
    `coreCollatContract` for both idle (`m = 0`) and open (`m > 0`) portfolios. -/
theorem withdrawVault_cpi_writeback
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {mid v u t post : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty) mid)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208)
    (hBytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs)
    (hSlotU : u.slot = c.slot) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
      (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
        (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) loc
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (loc.apply c.acctOrEmpty) pay) mid post :=
  withdrawVault_cpi_writeback_of S hLenM en posPay ledger cfg member ctx
    (midCore_eqs S hLenM en) hMidEnc hVFrame hPostMem hSpec hBytes hULinked hSlotU

private theorem mid_mem_frame
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {sp : UInt64} {wClk : SvmState}
    (hClkMem : MemStackOr (vEntry S sp) wClk (fun _ => False))
    (rd : WithdrawRead) (plan : WithdrawPlan) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let st := swapCpi runtime linked (vEntry S sp)
    let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk
      (withdrawVaultWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words
    MemStackOr st mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨_, _, _, _⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  have hValid0 : ValidSerializedInput (vEntry S sp) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    Contract.stack_input sp S.slots.validInput
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNd (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  let bM := bundleM S hLenM
  have hVImg := (AccountImage.of_input bM (st := vEntry S sp) rfl ⟨0, by omega⟩ rfl).2
  have hRImg := (AccountImage.of_input bM (st := vEntry S sp) rfl ⟨1, by omega⟩ rfl).2
  have hVReg := record hValid0 (Nat.lt_of_lt_of_le (by omega : 0 < 11 + m) hLenS) (hNd 0 (by omega))
    (UInt64.le_of_eq (hVImg.length hQ.2.1).symm)
  have hRReg := record hValid0 (Nat.lt_of_lt_of_le (by omega : 1 < 11 + m) hLenS) (hNd 1 (by omega))
    (UInt64.le_of_eq (hRImg.length hQ.2.2.2.1).symm)
  have hFitV : ∀ g ∈ (withdrawVaultWrites rd c.slot plan).words, g.1.toNat + 8 ≤ PvOff.size.toNat := by
    intro g hg
    change g ∈ [(PvOff.totalPendingShares, plan.newVaultPend), (PvOff.totalShares, plan.newTotSh)] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    all_goals
      dsimp only
      decide
  have hFitR : ∀ g ∈ (withdrawReceiptWrites rd c.slot plan).words, g.1.toNat + 8 ≤ PvRecOff.size.toNat := by
    intro g hg
    change g ∈ [(PvRecOff.cumShareSlots, plan.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, plan.newRecSh), (PvRecOff.minShares, plan.newMin),
      (PvRecOff.pendingWithdrawShares, plan.newRecPend), (PvRecOff.withdrawRequestSlot, plan.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, plan.newUnlock), (PvRecOff.exitCapPayout, plan.newExitCap)] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  have hW1 := (writeWords_frame (base := S.slots.dataPtr 0) (sz := PvOff.size.toNat) (t := wClk)
    (fs := (withdrawVaultWrites rd c.slot plan).words) hVReg.span.2 hFitV).2
  have hW2 := (writeWords_frame (base := S.slots.dataPtr 1) (sz := PvRecOff.size.toNat)
    (t := Contract.writeWords (S.slots.dataPtr 0) wClk (withdrawVaultWrites rd c.slot plan).words)
    (fs := (withdrawReceiptWrites rd c.slot plan).words) hRReg.span.2 hFitR).2
  have hMidFrame : MemStackOr wClk
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk
        (withdrawVaultWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words)
      (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    (hW1.weaken fun _ hx => .inl hx).trans_same (hW2.weaken fun _ hx => .inr hx)
  exact (hClkMem.weaken fun _ h => h.elim).trans_same hMidFrame

private theorem writeWords_cfg {base : Ptr} {t : SvmState} {fs : Contract.Words} :
    (Contract.writeWords base t fs).stackSp = t.stackSp ∧
    (Contract.writeWords base t fs).txDataAllocated = t.txDataAllocated ∧
    (Contract.writeWords base t fs).slot = t.slot ∧
    CfgEq t (Contract.writeWords base t fs) := by
  induction fs generalizing t with
  | nil => exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons f tl ih =>
    obtain ⟨hSp, hAl, hSl, hCfg⟩ := ih (t := t.writeU64 (base + f.1) f.2)
    exact ⟨hSp, hAl, hSl, CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfg⟩

private theorem peel_nBox {s : SvmState} {val : UInt64} (room : StackRoom s 1273) :
    ∃ t, StackRoom t 1265 ∧ MemStackOr s t (fun _ => False) ∧ CfgEq s t ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧
      ∀ k : UInt64 → SolanaM Unit,
        (do
          let nBox ← stackAlloc 8
          storeU64 nBox 0 val
          let nMkts ← loadU64 nBox 0
          k nMkts) s = k val t := by
  have lo := room.1
  have hi := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  let s1 : SvmState := { s with stackSp := s.stackSp - 8 }
  let t : SvmState := s1.writeU64 (s1.stackSp + 0) val
  have hAlloc : stackAlloc 8 s = .ok (s.stackSp - 8) s1 := by
    have hF := (fwd_stackAlloc 8 s (room.mono (by decide))).run
    simpa only [show ((8 + 7 : UInt64) &&& (18446744073709551608 : UInt64)) = 8 from by decide] using hF
  have hLoad : t.readU64 (s1.stackSp + 0) = val := SvmState.readU64_writeU64_same s1 (s1.stackSp + 0) val
  have hFrame : MemStackOr s t (fun _ => False) := by
    intro z hz
    have hGe : STACK_MEM_HI.toNat ≤ z.toNat := Nat.le_of_not_lt fun hLt => hz (.inl hLt)
    refine SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
    have hNW : (s1.stackSp + 0).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_0]
      change (s.stackSp - 8).toNat + 8 ≤ 2 ^ 64
      have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      omega
    have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNW).mp hw
    rw [u64_add_0] at hs
    change (s.stackSp - 8).toNat ≤ z.toNat ∧ z.toNat < (s.stackSp - 8).toNat + (8 : UInt64).toNat at hs
    omega
  refine ⟨t, ⟨by
      change 1265 ≤ (s.stackSp - 8).toNat
      omega,
    by
      change (s.stackSp - 8).toNat ≤ _
      omega⟩,
    hFrame, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun k => ?_⟩
  simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, loadU64]
  change k (t.readU64 (s1.stackSp + 0)) t = k val t
  rw [hLoad]

private theorem mem_slot0_of_hdr {s v : SvmState} {W : Ptr → Prop} {a : AccountView}
    (fr : MemStackOr s v W) (hIn : inAccMem a 88) (hAv : Avoids a 88 W) :
    v.mem a = s.mem a := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h0 : inSpan a 88 a := ⟨Nat.le_refl _, by omega⟩
  exact fr a fun bad => bad.elim (Nat.not_lt_of_ge hIn.1) (hAv a h0)

private theorem walk_trail_views
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v) :
    CpiTrail.Walk v (if m > 0 then S.slots.slotPtr 11 else 0) (vaultTrailViews S) := by
  by_cases hm : m > 0
  · simp only [hm, ↓reduceIte]
    suffices ∀ (k : Nat) (hk : k ≤ m),
        CpiTrail.Walk v (S.slots.slotPtr (11 + (m - k)))
          (List.ofFn fun i : Fin k => S.slots.slotPtr (11 + (m - k) + i.val)) by
      simpa only [Nat.sub_self, Nat.add_zero, vaultTrailViews] using this m (Nat.le_refl m)
    intro k
    induction k with
    | zero => exact fun _ => .done
    | succ k ih =>
      intro hk
      have hIdx : 11 + (m - (k + 1)) < 11 + m := by omega
      have hIdxS : 11 + (m - (k + 1)) < S.slots.specs.length := Nat.lt_of_lt_of_le hIdx ctx.hLenS
      have hHdr := HdrEq.of_avoids ctx.frameSV (ctx.headers _ hIdx).1 (ctx.headers _ hIdx).2
      have hMarkEq := mem_slot0_of_hdr ctx.frameSV (ctx.headers _ hIdx).1 (ctx.headers _ hIdx).2
      have hMarkSt : (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)).mem
          (S.slots.slotPtr (11 + (m - (k + 1)))) = ABI.nonDupMarker := by
        have hSv := ctx.validSt.slotsValid _ hIdxS
        simp only [ValidAccSlot, ctx.ndM _ hIdx, Bool.false_eq_true, ↓reduceIte] at hSv
        exact hSv.1
      have hNcV : AccountView.nextCursor (S.slots.slotPtr (11 + (m - (k + 1)))) v =
          .ok (S.slots.slotPtr (11 + (m - (k + 1)) + 1)) v := by
        refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
        rw [show v.readU8 (S.slots.slotPtr (11 + (m - (k + 1)))) =
            (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)).readU8
              (S.slots.slotPtr (11 + (m - (k + 1)))) from hMarkEq, hHdr.dataLen]
        exact ((nextCursor_ok_iff ..).mp (ctx.validSt.nextCursor_at hIdxS)).2
      have hSuccEq : 11 + (m - (k + 1)) + 1 = 11 + (m - k) := by omega
      have hListEq : (List.ofFn fun i : Fin (k + 1) => S.slots.slotPtr (11 + (m - (k + 1)) + i.val)) =
          S.slots.slotPtr (11 + (m - (k + 1))) ::
            (List.ofFn fun i : Fin k => S.slots.slotPtr (11 + (m - k) + i.val)) := by
        rw [List.ofFn_succ]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, Fin.val_succ]
          congr 1
          omega
      rw [hListEq]
      exact .step (ctx.headers _ hIdx).1 (hMarkEq.trans hMarkSt) (hSuccEq ▸ hNcV) (ih (by omega))
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact .done

private theorem readU64_of_readChainAcct
    {post : SvmState} {key : Pubkey} {slot : AccountView} {exe : Bool} {acct : ChainAcct}
    (hEq : readChainAcctFromSlot post key slot exe = acct)
    (hSz : acct.data.size = PflOff.size.toNat)
    (hSpan : SpanValid (dataPtr slot) PflOff.size)
    {off : UInt64} (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
    post.readU64 (dataPtr slot + off) = byteArrayReadU64 acct.data off.toNat := by
  have hLenEq : (post.readU64 (slot + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
    have hD := congrArg (fun a => a.data.size) hEq
    simp only [readChainAcctFromSlot, readByteArray_size] at hD
    exact hD.trans hSz
  have hBytes : ∀ k, k < PflOff.size.toNat → byteArrayRead acct.data k = post.mem (dataPtr slot + UInt64.ofNat k) := by
    intro k hk
    have hD := congrArg (fun a => byteArrayRead a.data k) hEq
    simp only [readChainAcctFromSlot] at hD
    exact hD.symm.trans (byteArrayRead_readByteArray post (dataPtr slot) _ k (hLenEq.symm ▸ hk))
  exact (rb_u64_of_mem hBytes hSpan ho).symm

private theorem vault_cpi_tail_run
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {a : Contract} {mid : SvmState}
    (hMidRoom : StackRoom mid 1273)
    (hMidAlloc : mid.txDataAllocated = 0)
    (hMidSlot : mid.slot = c.slot)
    (hMidCfg : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) mid)
    (hMidFrame : MemStackOr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
      mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)))
    {rd : WithdrawRead} {plan : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM))) c.slot =
      .ok (rd, plan, fs₁, fs₂))
    (hPayEq : plan.payout = pay)
    (hMidCore :
      a.apply c.acctOrEmpty (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ (a.apply c.acctOrEmpty) mid) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    ∃ post,
      withdrawAfter (UInt64.ofNat wm.length) rd c.slot { plan with newRecSh := 1 }
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () post ∧
      Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
        (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
          (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
          (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) a
        (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
          (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay) mid post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let bM := bundleM S hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  have hQ := eval_query_facts S hLenM hEv
  let nVal := if rd.preIm == 0 then UInt64.ofNat wm.length - 11 else (UInt64.ofNat wm.length - 12) >>> 1
  obtain ⟨mid1, hMid1Room, hMid1Frame, hMid1Cfg, hMid1Alloc, hMid1Slot, hPeelN⟩ :=
    peel_nBox (val := nVal) (s := mid) hMidRoom
  obtain ⟨v, hVRoom, hVFrame1, hVCfg1, hVTab, hStage⟩ :=
    stage_forward 1208 (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 3)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) hMid1Room
  have hVFrame : MemStackOr mid v (fun _ => False) := hMid1Frame.trans_same hVFrame1
  have hVAlloc : v.txDataAllocated = 0 := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hMid1Alloc.trans hMidAlloc
  have hVSlot : v.slot = c.slot := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hMid1Slot.trans hMidSlot
  have hFrameSV : MemStackOr st v (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    hMidFrame.trans_same (hVFrame.weaken fun _ h => h.elim)
  have hCfgSV : CfgEq st v := (hMidCfg.trans hMid1Cfg).trans hVCfg1
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := vEntry S sp) rfl (Contract.stack_input sp S.slots.validInput)
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNdM (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  have hVReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 0 < 11 + m) hLenS) (hNdM 0 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).2.length hQ.2.1).symm)
  have hRReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 1 < 11 + m) hLenS) (hNdM 1 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨1, by omega⟩ rfl).2.length hQ.2.2.2.1).symm)
  have hHeaders (j : Nat) (hj : j < 11 + m) :
      inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
        (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    ⟨(slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj)).1.mono (Nat.le_add_right ..),
      (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hVReg).or
        (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hRReg)⟩
  have hTxInv : TxInv c wm sg ix pid runtime linked v := by
    refine ⟨S.bounds, hVRoom.2, CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfgSV, ?_⟩
    intro q hdr
    refine hFrameSV q fun bad => ?_
    rcases bad with low | hit
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (CpiCallerFrame.CallerHeaderByte.input_le hValidSt hdr)) low
    · apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots bM (dirty := [0, 1]) _ hdr
      rcases hit with hv | hr
      · refine ⟨⟨0, by omega⟩, by simp, rfl, hv.1, ?_⟩
        have hEq0 : (bM.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat := hQ.2.1
        exact Nat.lt_of_lt_of_le hv.2 (Nat.add_le_add_left (hEq0.symm ▸ Nat.le_add_right ..) _)
      · refine ⟨⟨1, by omega⟩, by simp, rfl, hr.1, ?_⟩
        have hEq1 : (bM.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat := hQ.2.2.2.1
        exact Nat.lt_of_lt_of_le hr.2 (Nat.add_le_add_left (hEq1.symm ▸ Nat.le_add_right ..) _)
  have hDistinct : (List.map (accKey v) (routeViews S (vaultRoute m))).Nodup := by
    let idxs : List (Fin (11 + m)) := List.ofFn fun j : Fin (7 + m) => (vaultRoute m j).1
    have hMapEq : List.map (accKey v) (routeViews S (vaultRoute m)) =
        idxs.map (fun i => accKey v (bM.slotPtr i.val)) := by
      simp only [idxs, routeViews, List.map_ofFn, Function.comp_def, TxSlotBundle.slotPtr, TxSlotBundle.specs]
    have hIdxsNd : idxs.Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hlt hEq
      have hi' : i < 7 + m := by simpa [idxs] using hi
      have hj' : j < 7 + m := by simpa [idxs] using hj
      have h1 : (vaultRoute m ⟨i, hi'⟩).1 = (vaultRoute m ⟨j, hj'⟩).1 := by
        simpa [idxs] using hEq
      exact Nat.ne_of_lt hlt (congrArg Fin.val (vaultRoute_inj m h1))
    rw [hMapEq]
    exact CpiFunding.callerDistinct bM hTxInv hIdxsNd (fun _ _ => rfl)
  have hSlots : ∀ e ∈ routeEntries S (vaultRoute m), AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0) := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    apply CpiFunding.callerSlot bM hTxInv (i := (vaultRoute m j).1) rfl
    by_cases write : ((vaultRoute m j).2.1 != 0) = true
    · have hEx : (bM.acct (vaultRoute m j).1).executable = false := by
        unfold vaultRoute at write ⊢
        by_cases h7 : j.val < 7
        · simp only [h7, ↓reduceDIte] at write ⊢
          rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
          all_goals simp only [h] at write ⊢
          · exact ledger.dexNonExec
          · exact ledger.pflNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.dstNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.srcNonExec
          · exact absurd write (by decide)
        · simp only [h7, ↓reduceDIte] at write
          exact absurd write (by decide)
      simp only [write, Bool.not_true, Bool.false_or, Bool.not_eq_true']
      exact hEx
    · have hF : ((vaultRoute m j).2.1 != 0) = false := Bool.eq_false_iff.mpr write
      simp [hF]
  let ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v :=
    ⟨hVRoom, hFrameSV, hCfgSV, hValidSt, hLenS, hNdM, hVReg, hRReg, hHeaders, hTxInv, hDistinct, hSlots⟩
  have hMktEq : nVal = UInt64.ofNat m := by
    apply UInt64.toNat_inj.mp
    dsimp only [nVal]
    rw [hQ.2.2.2.2.2.2.2.2.2.2.1, ← ledger.mktCountEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
  have hMktLe : nVal ≤ MAX_LEGS := by
    rw [hMktEq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
      exact ledger.mktLimit)
  have hWLt : wm.length < 2 ^ 64 := by
    have := hValidSt.lenLt64
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using this
  have hNGe : UInt64.ofNat wm.length ≥ 11 + nVal := by
    rw [hMktEq]
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWLt]
    have hm := ledger.mktLimit
    have hAdd : ((11 : UInt64) + UInt64.ofNat m).toNat = 11 + m := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        change 11 + m < 2 ^ 64
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [hAdd]
    exact hLenM
  have hBg : CpiScratchBudget v 1208 (v.stackSp - 1208) :=
    .of_room (hVRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr hVRoom.1)
  have hWrV (a : AccountView) (ha : a ∈ [S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 3, S.slots.slotPtr 8]) :
      SplTokenSpecs.accCallerWritable v a = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hWrIdx (j : Fin (11 + m)) (hw : metaIsWritable wm (bM.key j) = true) :
        SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid bM.hB hTxInv.cfg.privileges
        (Nat.lt_of_lt_of_le j.isLt bM.hLen) (bM.hNonDup j rfl)).mpr hw
    rcases ha with rfl | rfl | rfl | rfl
    · exact hWrIdx ⟨4, by omega⟩ ledger.wrDex
    · exact hWrIdx ⟨5, by omega⟩ ledger.wrPfl
    · exact hWrIdx ⟨3, by omega⟩ ledger.wrDest
    · exact hWrIdx ⟨8, by omega⟩ ledger.wrDexVault
  have hKey0 : inAccMem (keyPtr (S.slots.slotPtr 0)) 32 := by
    have h0 := (hHeaders 0 (by omega)).1
    have h01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := h0.1
    have h02 : (S.slots.slotPtr 0).toNat + 88 < 2 ^ 64 := h0.2
    have hK : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ⟨by omega, by omega⟩
  have hK0V : readPubkey v (keyPtr (S.slots.slotPtr 0)) = (wm[0]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 0 (by omega)).1 (hHeaders 0 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).1
  have hK6V : accKey v (S.slots.slotPtr 6) = (wm[6]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 6 (by omega)).1 (hHeaders 6 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨6, by omega⟩ rfl).1
  have hAcc : TypedVaultCpiForward.Accounts (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 3) (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
      v (vaultTrailViews S) (keyPtr (S.slots.slotPtr 0)) rd.bump :=
    { mems := by
        rw [← routeViews_eq_vault S]
        exact ctx.callHdrs
      caller := fun a ha => by
        rw [← routeViews_eq_vault S] at ha
        obtain ⟨j, rfl⟩ := vaultCallIdx S a ha
        exact CpiFunding.callerAccount bM hTxInv (i := (vaultRoute m j).1) rfl
      distinct := by
        rw [← routeViews_eq_vault S]
        exact hDistinct
      slots := by
        rw [← routeEntries_eq_vault S]
        exact hSlots
      writable := hWrV
      pid := by
        rw [hCfgSV.caller]
        rfl
      key := hKey0
      pda := by
        rw [hK0V, hK6V, hQ.2.2.2.2.2.2.2.2.2.1, hCfgSV.caller]
        exact ledger.authPda
      curve := hK6V.symm ▸ ledger.authCurve
      base := hTxInv.cfg.untracked rfl }
  have hTrailLen : (vaultTrailViews S).length = nVal.toNat := by
    rw [hMktEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
    simp [vaultTrailViews]
  obtain ⟨u, hWireRaw, hBytes, hKept, hUAllocEq, hUSlotEq, hRunCpi⟩ :=
    transfer (program := S.slots.slotPtr 10) (amount := pay) (cur := if m > 0 then S.slots.slotPtr 11 else 0)
      (n := nVal) hBg hVTab hAcc (walk_trail_views S hLenM ctx) hTrailLen hMktLe
  have hSlotU : u.slot = c.slot := hUSlotEq.trans hVSlot
  have hWire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hWireRaw
  have hAdmitted : Admitted v u (vaultCallLayout S v.stackSp).call :=
    PromiseCoreDebitFwd.admitted_of_core_invoke hCfgSV.handler hUAllocEq fun priv => by
      obtain ⟨res, nd, hKeyInv, _, hCount, hStackOk, hSizes⟩ :=
        vault_cpi_preamble S hLenM ledger hQ.2.2.2.2.2.2.1 ctx hWire
      have hAllocU : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
        rw [hUAllocEq, hVAlloc]
        exact UInt64.zero_le
      exact collat_invoke (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := (wm[10]'(by omega)).key)
        (stack := stack) (linked := linked) (vs := routeViews S (vaultRoute m))
        cfg.dispatch hKeyInv priv (stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy)
        hWire.dataLen (amount_packet hBytes).1 res hWire.infos nd (ctx.geometry hWire) hStackOk hCount hSizes
        (vault_core_inputs S hLenM en posPay ledger ctx hAllocU hSlotU hWire hBytes priv)
  obtain ⟨post, hCpiOk, hSpecRaw⟩ := hRunCpi hAdmitted
  have hSpec : CpiForwardSpec v u post (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208 := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hSpecRaw
  have hWb := withdrawVault_cpi_writeback_of S hLenM en posPay ledger cfg member ctx hMidCore hMidEnc hVFrame rfl
    hSpec hBytes hKept.2.2 hSlotU
  have hPostPfl : readChainAcctFromSlot post (wm[5]'(by omega)).key (S.slots.slotPtr 5)
      (c.acctOrEmpty (wm[5]'(by omega)).key).executable =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).apply
        (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key := by
    have h5Lt : 5 < ({ program := pid, metas := wm, signers := sg } : Scope).metas.length := by
      change 5 < wm.length
      omega
    rcases hWb 5 h5Lt ledger.wrPfl (hNdM 5 (by omega)) with ⟨hNotWr, _⟩ | hEq
    · exfalso
      have hWr := (coreCollat_metaWr_iff (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[6]'(by omega)).key
        (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[9]'(by omega)).key
        (vaultTrailKeys hLenM) (wm[5]'(by omega)).key).mpr (.inr (.inl rfl))
      exact Bool.noConfusion (hWr.symm.trans hNotWr)
    · exact hEq
  have hPflReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 5 < 11 + m) hLenS) (hNdM 5 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨5, by omega⟩ rfl).2.length hQ.2.2.2.2.2.2.1).symm)
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  obtain ⟨hMidDex, hMidPfl, hMidV, hMidDst⟩ := hMidCore
  have hPostPflSz : ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).apply
      (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key).data.size =
      PflOff.size.toNat :=
    ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).metadata
      (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key).2.2.2.trans
      (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
  have hGate : pvRequireExitGate (S.slots.dataPtr 5) pay post = .ok () post :=
    collat_post_pfl_exit_gate
      (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
      (hMidV.symm ▸ ledger.transfer.srcSize) (hMidDst.symm ▸ ledger.transfer.dstSize)
      (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
      (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
      (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
      (fun off ho => readU64_of_readChainAcct hPostPfl hPostPflSz hPflReg.span ho)
      (by
        rw [hMidPfl]
        exact hQ.2.2.2.2.2.2.2.2.1)
      (by
        rw [hMidPfl]
        exact ledger.pflCapital)
      (by
        rw [hMidPfl]
        exact ledger.pflExitGate)
  refine ⟨post, ?_, hWb⟩
  dsimp only [withdrawAfter]
  rw [hPayEq]
  simp only [show ((1 : UInt64) == 0) = false from by decide, Bool.false_eq_true, posPay, ↓reduceIte]
  refine (hPeelN _).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hMktLe))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hNGe))).trans ?_
  unfold stage at hStage
  refine (hStage _).trans ?_
  by_cases hm : m > 0
  · have hPosN : nVal > 0 := by
      rw [hMktEq]
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
        exact hm)
    have hGt11 : UInt64.ofNat wm.length > 11 :=
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWLt]
        change 11 < wm.length
        omega)
    simp only [hm, ↓reduceIte] at hCpiOk
    rw [show (decide (UInt64.ofNat wm.length > 11) && decide (nVal > 0)) = true from
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hGt11, decide_eq_true hPosN⟩]
    simp only [↓reduceIte]
    have hHdr10 := HdrEq.of_avoids hFrameSV (hHeaders 10 (by omega)).1 (hHeaders 10 (by omega)).2
    have hMark10 := mem_slot0_of_hdr hFrameSV (hHeaders 10 (by omega)).1 (hHeaders 10 (by omega)).2
    have hNc10 : AccountView.nextCursor (S.slots.slotPtr 10) v = .ok (S.slots.slotPtr 11) v := by
      refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
      rw [show v.readU8 (S.slots.slotPtr 10) = st.readU8 (S.slots.slotPtr 10) from hMark10, hHdr10.dataLen]
      exact ((nextCursor_ok_iff ..).mp (hValidSt.nextCursor_at (by omega))).2
    exact (bind_ok hNc10).trans ((bind_ok hCpiOk).trans hGate)
  · have hm0 : m = 0 := by omega
    have hVal0 : nVal = 0 := by
      rw [hMktEq, hm0]
      rfl
    have hNotPos : ¬ (nVal > 0) := by
      rw [hVal0]
      decide
    simp only [hm, ↓reduceIte] at hCpiOk
    rw [hVal0] at hCpiOk
    rw [show (decide (UInt64.ofNat wm.length > 11) && decide (nVal > 0)) = false from by
      rw [decide_eq_false hNotPos, Bool.and_false]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (bind_ok hCpiOk).trans hGate

/-- Direct two-level Core Op 7 + SPL Token CPI + `#59` exit-gate execution from any local
    post-burn state `mid` (reused directly by Op 9 `SettleMaturedWithdrawVault` without
    requiring `owner ∈ sg` or `withdrawAction`). -/
theorem vault_cpi_transfer7_exec
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (facts : VaultCpiFacts c wm (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {a : Contract} {mid : SvmState} {mktStart : UInt64}
    (hMidRoom : StackRoom mid 1265)
    (hMidAlloc : mid.txDataAllocated = 0)
    (hMidSlot : mid.slot = c.slot)
    (hMidCfg : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) mid)
    (hMidFrame : MemStackOr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
      mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)))
    (hMktStart : m > 0 → mktStart = S.slots.slotPtr 11)
    (hMidCore :
      a.apply c.acctOrEmpty (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key ∧
      a.apply c.acctOrEmpty (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩ (a.apply c.acctOrEmpty) mid) :
    let bump := byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat
    ∃ post,
      (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  (S.slots.slotPtr 4)
        storeU64 accs7 8  (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 6)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 7)
        storeU64 accs7 40 (S.slots.slotPtr 8)
        storeU64 accs7 48 (S.slots.slotPtr 9)
        cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral pay
          (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart (UInt64.ofNat m)
        pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) pay) mid = .ok () post ∧
      Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
        (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
          (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
          (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) a
        (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
          (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay) mid post := by
  let bump := byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat
  let bM := bundleM S hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  obtain ⟨v, hVRoom, hVFrame, hVCfg1, hVTab, hStage⟩ :=
    stage_forward 1208 (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 3)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) hMidRoom
  have hVAlloc : v.txDataAllocated = 0 := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hMidAlloc
  have hVSlot : v.slot = c.slot := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hMidSlot
  have hFrameSV : MemStackOr st v (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    hMidFrame.trans_same (hVFrame.weaken fun _ h => h.elim)
  have hCfgSV : CfgEq st v := hMidCfg.trans hVCfg1
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := vEntry S sp) rfl (Contract.stack_input sp S.slots.validInput)
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNdM (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  have hVReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 0 < 11 + m) hLenS) (hNdM 0 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).2.length facts.vaultSize).symm)
  have hRReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 1 < 11 + m) hLenS) (hNdM 1 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨1, by omega⟩ rfl).2.length facts.recSize).symm)
  have hHeaders (j : Nat) (hj : j < 11 + m) :
      inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
        (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    ⟨(slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj)).1.mono (Nat.le_add_right ..),
      (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hVReg).or
        (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hRReg)⟩
  have hTxInv : TxInv c wm sg ix pid runtime linked v := by
    refine ⟨S.bounds, hVRoom.2, CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfgSV, ?_⟩
    intro q hdr
    refine hFrameSV q fun bad => ?_
    rcases bad with low | hit
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (CpiCallerFrame.CallerHeaderByte.input_le hValidSt hdr)) low
    · apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots bM (dirty := [0, 1]) _ hdr
      rcases hit with hv | hr
      · refine ⟨⟨0, by omega⟩, by simp, rfl, hv.1, ?_⟩
        have hEq0 : (bM.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat := facts.vaultSize
        exact Nat.lt_of_lt_of_le hv.2 (Nat.add_le_add_left (hEq0.symm ▸ Nat.le_add_right ..) _)
      · refine ⟨⟨1, by omega⟩, by simp, rfl, hr.1, ?_⟩
        have hEq1 : (bM.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat := facts.recSize
        exact Nat.lt_of_lt_of_le hr.2 (Nat.add_le_add_left (hEq1.symm ▸ Nat.le_add_right ..) _)
  have hDistinct : (List.map (accKey v) (routeViews S (vaultRoute m))).Nodup := by
    let idxs : List (Fin (11 + m)) := List.ofFn fun j : Fin (7 + m) => (vaultRoute m j).1
    have hMapEq : List.map (accKey v) (routeViews S (vaultRoute m)) =
        idxs.map (fun i => accKey v (bM.slotPtr i.val)) := by
      simp only [idxs, routeViews, List.map_ofFn, Function.comp_def, TxSlotBundle.slotPtr, TxSlotBundle.specs]
    have hIdxsNd : idxs.Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hlt hEq
      have hi' : i < 7 + m := by simpa [idxs] using hi
      have hj' : j < 7 + m := by simpa [idxs] using hj
      have h1 : (vaultRoute m ⟨i, hi'⟩).1 = (vaultRoute m ⟨j, hj'⟩).1 := by simpa [idxs] using hEq
      exact Nat.ne_of_lt hlt (congrArg Fin.val (vaultRoute_inj m h1))
    rw [hMapEq]
    exact CpiFunding.callerDistinct bM hTxInv hIdxsNd (fun _ _ => rfl)
  have hSlots : ∀ e ∈ routeEntries S (vaultRoute m), AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0) := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    apply CpiFunding.callerSlot bM hTxInv (i := (vaultRoute m j).1) rfl
    by_cases write : ((vaultRoute m j).2.1 != 0) = true
    · have hEx : (bM.acct (vaultRoute m j).1).executable = false := by
        unfold vaultRoute at write ⊢
        by_cases h7 : j.val < 7
        · simp only [h7, ↓reduceDIte] at write ⊢
          rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
          all_goals simp only [h] at write ⊢
          · exact ledger.dexNonExec
          · exact ledger.pflNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.dstNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.srcNonExec
          · exact absurd write (by decide)
        · simp only [h7, ↓reduceDIte] at write
          exact absurd write (by decide)
      simp only [write, Bool.not_true, Bool.false_or, Bool.not_eq_true']
      exact hEx
    · have hF : ((vaultRoute m j).2.1 != 0) = false := Bool.eq_false_iff.mpr write
      simp [hF]
  let ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v :=
    ⟨hVRoom, hFrameSV, hCfgSV, hValidSt, hLenS, hNdM, hVReg, hRReg, hHeaders, hTxInv, hDistinct, hSlots⟩
  have hMktLe : UInt64.ofNat m ≤ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
    exact ledger.mktLimit)
  have hBg : CpiScratchBudget v 1208 (v.stackSp - 1208) :=
    .of_room (hVRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr hVRoom.1)
  have hWrV (a0 : AccountView) (ha : a0 ∈ [S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 3, S.slots.slotPtr 8]) :
      SplTokenSpecs.accCallerWritable v a0 = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hWrIdx (j : Fin (11 + m)) (hw : metaIsWritable wm (bM.key j) = true) :
        SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid bM.hB hTxInv.cfg.privileges
        (Nat.lt_of_lt_of_le j.isLt bM.hLen) (bM.hNonDup j rfl)).mpr hw
    rcases ha with rfl | rfl | rfl | rfl
    · exact hWrIdx ⟨4, by omega⟩ ledger.wrDex
    · exact hWrIdx ⟨5, by omega⟩ ledger.wrPfl
    · exact hWrIdx ⟨3, by omega⟩ ledger.wrDest
    · exact hWrIdx ⟨8, by omega⟩ ledger.wrDexVault
  have hKey0 : inAccMem (keyPtr (S.slots.slotPtr 0)) 32 := by
    have h0 := (hHeaders 0 (by omega)).1
    have hK : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by
        have := h0.2
        omega)
    exact ⟨by
      have := h0.1
      omega, by
      have := h0.2
      omega⟩
  have hK0V : readPubkey v (keyPtr (S.slots.slotPtr 0)) = (wm[0]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 0 (by omega)).1 (hHeaders 0 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).1
  have hK6V : accKey v (S.slots.slotPtr 6) = (wm[6]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 6 (by omega)).1 (hHeaders 6 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨6, by omega⟩ rfl).1
  have hAcc : TypedVaultCpiForward.Accounts (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 3) (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
      v (vaultTrailViews S) (keyPtr (S.slots.slotPtr 0)) bump :=
    { mems := by
        rw [← routeViews_eq_vault S]
        exact ctx.callHdrs
      caller := fun a0 ha => by
        rw [← routeViews_eq_vault S] at ha
        obtain ⟨j, rfl⟩ := vaultCallIdx S a0 ha
        exact CpiFunding.callerAccount bM hTxInv (i := (vaultRoute m j).1) rfl
      distinct := by
        rw [← routeViews_eq_vault S]
        exact hDistinct
      slots := by
        rw [← routeEntries_eq_vault S]
        exact hSlots
      writable := hWrV
      pid := by
        rw [hCfgSV.caller]
        rfl
      key := hKey0
      pda := by
        rw [hK0V, hK6V, hCfgSV.caller]
        exact ledger.authPda
      curve := hK6V.symm ▸ ledger.authCurve
      base := hTxInv.cfg.untracked rfl }
  have hWalk : CpiTrail.Walk v mktStart (vaultTrailViews S) := by
    by_cases hm : m > 0
    · rw [hMktStart hm]
      simpa only [hm, ↓reduceIte] using walk_trail_views S hLenM ctx
    · have hm0 : m = 0 := by omega
      subst hm0
      exact .done
  have hTrailLen : (vaultTrailViews S).length = (UInt64.ofNat m).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
    simp [vaultTrailViews]
  obtain ⟨u, hWireRaw, hBytes, hKept, hUAllocEq, hUSlotEq, hRunCpi⟩ :=
    transfer (program := S.slots.slotPtr 10) (amount := pay) (cur := mktStart)
      (n := UInt64.ofNat m) hBg hVTab hAcc hWalk hTrailLen hMktLe
  have hSlotU : u.slot = c.slot := hUSlotEq.trans hVSlot
  have hWire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hWireRaw
  have hAdmitted : Admitted v u (vaultCallLayout S v.stackSp).call := by
    unfold Admitted
    intro inv priv
    obtain ⟨res, nd, hKeyInv, _, hCount, hStackOk, hSizes⟩ :=
      vault_cpi_preamble S hLenM ledger facts.pflSize ctx hWire
    have hAllocU : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
      rw [hUAllocEq, hVAlloc]
      exact UInt64.zero_le
    obtain ⟨prop, hLens, hRunOk, hCommit, hGrowth, hTxAlloc⟩ :=
      collat_invoke (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := (wm[10]'(by omega)).key)
        (stack := stack) (linked := linked) (vs := routeViews S (vaultRoute m))
        cfg.dispatch hKeyInv priv (stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy)
        hWire.dataLen (amount_packet hBytes).1 res hWire.infos nd (ctx.geometry hWire) hStackOk hCount hSizes
        (vault_core_inputs_of_facts S hLenM facts posPay ledger ctx hAllocU hSlotU hWire hBytes priv)
    refine ⟨prop, hLens, ?_, fun _ => hCommit, ?_⟩
    · rw [hCfgSV.handler]
      exact hRunOk
    · change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at hTxAlloc
      rw [hGrowth, u64_add_0, ← hUAllocEq]
      exact ⟨UInt64.le_refl _, hTxAlloc⟩
  obtain ⟨post, hCpiOk, hSpecRaw⟩ := hRunCpi hAdmitted
  have hSpec : CpiForwardSpec v u post (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208 := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hSpecRaw
  have hWb := withdrawVault_cpi_writeback_of_facts S hLenM facts posPay ledger cfg member ctx hMidCore hMidEnc
    hVFrame rfl hSpec hBytes hKept.2.2 hSlotU
  have hPostPfl : readChainAcctFromSlot post (wm[5]'(by omega)).key (S.slots.slotPtr 5)
      (c.acctOrEmpty (wm[5]'(by omega)).key).executable =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).apply
        (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key := by
    have h5Lt : 5 < ({ program := pid, metas := wm, signers := sg } : Scope).metas.length := by
      change 5 < wm.length
      omega
    rcases hWb 5 h5Lt ledger.wrPfl (hNdM 5 (by omega)) with ⟨hNotWr, _⟩ | hEq
    · exfalso
      have hWr := (coreCollat_metaWr_iff (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[6]'(by omega)).key
        (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[9]'(by omega)).key
        (vaultTrailKeys hLenM) (wm[5]'(by omega)).key).mpr (.inr (.inl rfl))
      exact Bool.noConfusion (hWr.symm.trans hNotWr)
    · exact hEq
  have hPflReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 5 < 11 + m) hLenS) (hNdM 5 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨5, by omega⟩ rfl).2.length facts.pflSize).symm)
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  obtain ⟨hMidDex, hMidPfl, hMidV, hMidDst⟩ := hMidCore
  have hPostPflSz : ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).apply
      (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key).data.size = PflOff.size.toNat :=
    ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (a.apply c.acctOrEmpty) pay).metadata
      (a.apply c.acctOrEmpty) (wm[5]'(by omega)).key).2.2.2.trans (hMidPfl.symm ▸ facts.pflSize)
  have hGate : pvRequireExitGate (S.slots.dataPtr 5) pay post = .ok () post :=
    collat_post_pfl_exit_gate
      (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ facts.pflSize)
      (hMidV.symm ▸ ledger.transfer.srcSize) (hMidDst.symm ▸ ledger.transfer.dstSize)
      (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
      (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
      (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
      (fun off ho => readU64_of_readChainAcct hPostPfl hPostPflSz hPflReg.span ho)
      (hMidPfl.symm ▸ facts.capFit) (hMidPfl.symm ▸ ledger.pflCapital) (hMidPfl.symm ▸ ledger.pflExitGate)
  refine ⟨post, ?_, hWb⟩
  unfold stage at hStage
  exact (hStage _).trans ((bind_ok hCpiOk).trans hGate)

private theorem vault_after_run
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {wClk : SvmState}
    (hClkRoom : StackRoom wClk 1273)
    (hClkMem : MemStackOr (vEntry S sp) wClk (fun _ => False))
    (hClkCfg : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) wClk)
    (hClkAlloc : wClk.txDataAllocated = 0)
    (hClkSlot : wClk.slot = c.slot)
    {rd : WithdrawRead} {plan : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM))) c.slot =
      .ok (rd, plan, fs₁, fs₂))
    (hPayEq : plan.payout = pay) (hPartial : plan.newRecSh ≠ 0)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty)
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots
        (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)) wClk fs₁ fs₂)) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    ∃ post,
      (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () post ∧
      Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
        (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
          (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
          (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) loc
        (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
          (wm[8]'(by omega)).key (wm[3]'(by omega)).key (loc.apply c.acctOrEmpty) pay) mid post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hW1Cfg := writeWords_cfg (base := S.slots.dataPtr 0) (t := wClk) (fs := fs₁)
  have hW2Cfg := writeWords_cfg (base := S.slots.dataPtr 1) (t := Contract.writeWords (S.slots.dataPtr 0) wClk fs₁)
    (fs := fs₂)
  have hMidRoom : StackRoom
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂) 1273 :=
    ⟨hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.1, hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.2⟩
  have hMidFrame : MemStackOr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂)
      (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    have hm := mid_mem_frame (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack)
      S hLenM en hClkMem rd plan
    dsimp only [withdrawAction] at hFs1 hFs2
    dsimp only at hm
    rw [hFs1, hFs2] at hm
    exact hm
  obtain ⟨post, hRun, hWb⟩ := vault_cpi_tail_run S hLenM en posPay ledger cfg member hMidRoom
    (hW2Cfg.2.1.trans (hW1Cfg.2.1.trans hClkAlloc)) (hW2Cfg.2.2.1.trans (hW1Cfg.2.2.1.trans hClkSlot))
    ((hClkCfg.trans hW1Cfg.2.2.2).trans hW2Cfg.2.2.2) hMidFrame hEv hPayEq (midCore_eqs S hLenM en) hMidEnc
  refine ⟨post, ?_, hWb⟩
  dsimp only [withdrawAction, withdrawAfter] at hRun ⊢
  rw [beq_false_of_ne hPartial]
  exact hRun

private theorem withdrawVault_disabled_validates {a : Contract} {pda : Pubkey → Pubkey → Prop}
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) (sp : UInt64) (runtime : VerifyCpiHandler) (linked : List (List UInt8))
    (en : ¬ (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hNotEn : ¬ a.Enabled pda ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    a.Validates pda ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp))) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let st := swapCpi runtime linked (vEntry S sp)
  let hFull := withdrawVault_required S (by omega) hLen
  have hErr : ∃ e, (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .error e := by
    cases hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot with
    | error e => exact ⟨e, rfl⟩
    | ok r =>
      exact absurd ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
        (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
        (withdrawVaultIndex hLen) c.slot).mpr ⟨r, hEv⟩) en
  obtain ⟨e, hEv⟩ := hErr
  rw [withdrawVault_route_mem (n := 11 + m) S (by omega) hLen tag sp (st := st) rfl]
  cases hClk : withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
      (S.slots.slotPtr 10) st with
  | ok curClk wClk =>
    have hSlotEq : curClk = c.slot := withdrawClock_slot_of_ok hClk
    obtain ⟨t, hErrRun⟩ := (withdrawAction (UInt64.ofNat wm.length)).run_error (withdrawVault_bounded _)
      (x := Query.inputs c wm sg ix pid (withdrawVaultIndex hLen))
      (p := Query.slotCursor S.slots (withdrawVaultIndex hLen)) S.slots.ixSlice_len_toNat
      (Query.decodeSlots (t := st) S.slots (withdrawVaultIndex hLen) hFull (fun _ _ => rfl))
      (hSlotEq ▸ hClk) hEv
    rw [hErrRun]
    exact .err hNotEn
  | err eClk tClk =>
    unfold Query.CpiUpdate2.run
    by_cases hIx : decide ((Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len ≥ (9 : UInt64)) = true
    · rw [bind_ok (require_succeeds _ _ _ hIx)]
      have hIxGe : (9 : UInt64).toNat ≤ ix.size := by
        have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx)
        change (9 : UInt64).toNat ≤ S.slots.ixSlice.len.toNat at h1
        rwa [S.slots.ixSlice_len_toNat] at h1
      have hDec := Query.decodeSlots (t := st) S.slots (withdrawVaultIndex hLen) hFull (fun _ _ => rfl) hIxGe
      have hValRd := (withdrawAction (UInt64.ofNat wm.length)).read.valid hDec (withdrawVault_bounded _ _ hIxGe)
      cases hRd : (withdrawAction (UInt64.ofNat wm.length)).read.eval
          (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) with
      | error eR =>
        rw [hRd] at hValRd
        simp only [Bind.bind, SolanaM.bind, hValRd, Query.result]
        exact .err hNotEn
      | ok a =>
        rw [hRd] at hValRd
        simp only [Bind.bind, SolanaM.bind, hValRd, Query.result, hClk]
        exact .err hNotEn
    · have hFail :
          SolanaM.require (decide ((Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len ≥ (9 : UInt64)))
            Err.invalidInstructionData st = .err Err.invalidInstructionData st := by
        simp only [SolanaM.require, ite_eq_right hIx, SolanaM.fail]
      simp only [Bind.bind, SolanaM.bind, hFail]
      exact .err hNotEn

/-- Full `Query.CpiUpdate2.verify_cpi` instantiation for positive-payout partial `WithdrawVault`,
    discharging both `after_req` and `after_ok` strictly from pre-state `VaultCoreLedger` +
    `VaultClockReady` (both flat `totalIm = 0` and open `totalIm ≠ 0`, `1 ≤ m ≤ 8` portfolios with
    general Pyth V2 `expo` and pinned/unpinned feed IDs) + `CollatFreshFor` with zero `Admitted`,
    `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises. -/
theorem withdrawVault_cpi_validates
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (clkReady : VaultClockReady c wm m hLenM)
    {sp : UInt64} (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    (vaultWithdrawFull c wm sg ix pid hLenM pay).Validates
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp))) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let hFull := withdrawVault_required S (by omega) hLen
  by_cases en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · obtain ⟨wClk, hClkExec, hClkRoom, hClkCfg, hClkAlloc, hClkSlot⟩ :=
      withdrawClock_of_ready S hLenM en clkReady runtime linked room align
    have hGrantsBody := grants_and_body_enabled S hLenM en ledger
    refine (withdrawAction (UInt64.ofNat wm.length)).verify_cpi
      (prog := fun s => PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked s))
      (withdrawVault_safe _) (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen)
      hFull sp c.slot hClkExec
      (withdrawVault_route_linked (reg := reg) (d := d) (fb := fb) (linked := linked)
        (caller := caller) (stack := stack) S hLenM tag sp en)
      (fun _ _ _ _ _ _ _ => hGrantsBody)
      (fun rd plan fs₁ fs₂ hEv _ _ => by
        have hQ := eval_query_facts S hLenM hEv
        have hPayPlan : plan.payout = pay := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPayEq.symm
        have hPartPlan : plan.newRecSh ≠ 0 := by
          rw [hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          intro h0
          have hSub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hPartial)
          have hLt : (ixReq ix).toNat < (recOf c (wm[1]'(by omega)).key).shares.toNat :=
            UInt64.lt_iff_toNat_lt.mp hPartial
          have hZ : ((recOf c (wm[1]'(by omega)).key).shares - ixReq ix).toNat = 0 := congrArg UInt64.toNat h0
          omega
        have midEnc := ((withdrawAction (UInt64.ofNat wm.length)).run_to_mid (withdrawVault_safe _)
          (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen) hFull sp c.slot hClkExec hEv).2
        exact vault_after_run S hLenM en posPay ledger cfg member hClkRoom hClkExec.mem hClkCfg hClkAlloc hClkSlot
          hEv hPayPlan hPartPlan midEnc)
  · exact withdrawVault_disabled_validates S hLenM tag sp runtime linked en fun hEn =>
      en ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
        (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
        (withdrawVaultIndex hLen) c.slot).mpr
        ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
          (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
          (withdrawVaultIndex hLen) c.slot).mp hEn.1))

private theorem local_burns_apply
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    (∀ x, (loc.apply c.acctOrEmpty x).lamports = (c.acctOrEmpty x).lamports) ∧
    metaIsWritable wm vault = true ∧ metaIsWritable wm receipt = true ∧
    (c.acctOrEmpty vault).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat ∧
    (c.acctOrEmpty pfl).data.size = PflOff.size.toNat ∧
    (recOf c receipt).owner = owner ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty vault).data PvOff.totalShares.toNat =
      (vaultOf c vault).totalShares - ixReq ix ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat =
      (vaultOf c vault).totalPending -
        (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.shares.toNat =
      (recOf c receipt).shares - ixReq ix ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat =
      (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.cumShareSlots.toNat =
      pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares (recOf c receipt).pending c.slot
        (recOf c receipt).lastAccrual ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.lastAccrualSlot.toNat = c.slot := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hSafe := withdrawVault_safe (UInt64.ofNat wm.length) _ _ _ _ _ _ hEv
  have hQ := eval_query_facts S hLenM hEv
  obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hNeVR : (wm[0]'(by omega)).key ≠ (wm[1]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat := hQ.2.1
  have hSzR : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat := hQ.2.2.2.1
  have hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat := hQ.2.2.2.2.2.2.1
  have hOwnR : (recOf c (wm[1]'(by omega)).key).owner = (wm[2]'(by omega)).key := hQ.2.2.2.2.1
  have hLocEq : vaultWithdrawLocal c wm sg ix pid hLen =
      .seq (Contract.words (wm[0]'(by omega)).key fs₁) (Contract.words (wm[1]'(by omega)).key fs₂) := by
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv]
    rfl
  have hW1 : fs₁ = [(PvOff.totalPendingShares, plan.newVaultPend), (PvOff.totalShares, plan.newTotSh)] :=
    hFs1.symm
  have hW2 : fs₂ = [(PvRecOff.cumShareSlots, plan.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, plan.newRecSh), (PvRecOff.minShares, plan.newMin),
      (PvRecOff.pendingWithdrawShares, plan.newRecPend), (PvRecOff.withdrawRequestSlot, plan.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, plan.newUnlock), (PvRecOff.exitCapPayout, plan.newExitCap)] :=
    hFs2.symm
  have hSzPatch (ba : ByteArray) (off : Nat) (v : UInt64) : (patch ba off (u64ToLeBytes v)).size = ba.size :=
    patch_size ..
  have hAppV : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[0]'(by omega)).key =
      (Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty (wm[0]'(by omega)).key := by
    rw [hLocEq]
    exact words_apply_other _ _ _ _ hNeVR
  have hAppR : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[1]'(by omega)).key =
      (Contract.words (wm[1]'(by omega)).key fs₂).apply c.acctOrEmpty (wm[1]'(by omega)).key := by
    rw [hLocEq]
    have hOth := words_apply_other (wm[0]'(by omega)).key (wm[1]'(by omega)).key fs₁ c.acctOrEmpty hNeVR.symm
    change Contract.apply (Contract.words (wm[1]'(by omega)).key fs₂)
      ((Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty) (wm[1]'(by omega)).key = _
    rw [hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte, hOth]
  have hFitV (off : UInt64) (h : off.toNat + 8 ≤ PvOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvOff.size.toNat) : off.toNat + 8 ≤ ba.size := by
    rw [hB]
    exact h
  have hFitR (off : UInt64) (h : off.toNat + 8 ≤ PvRecOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvRecOff.size.toNat) : off.toNat + 8 ≤ ba.size := by
    rw [hB]
    exact h
  refine ⟨fun x => ?_, hSafe.2.1, hSafe.2.2.2.2.1, hSzV, hSzR, hSzP, hOwnR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLocEq]
    simp only [Contract.apply, Contract.words_lamports]
  · rw [hAppV, hW1]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ (by rw [hSzPatch, hSzV]))
  · rw [hAppV, hW1]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [byteArrayReadU64_patch_disjoint (hFitV _ (by decide) _ (by rw [hSzPatch, hSzV])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ hSzV)
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    iterate 5 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    iterate 3 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    iterate 7 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ hSzR)
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    iterate 6 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))

private theorem splOwner_patch_64 (a : ChainAcct) (v : UInt64) (hSz : a.data.size = 165) :
    ({ a with data := patch a.data 64 (u64ToLeBytes v) } : ChainAcct).splOwner = a.splOwner := by
  simp only [ChainAcct.splOwner, byteArrayReadPubkey]
  have hF (off : Nat) (h : off + 8 ≤ 64) :
      byteArrayReadU64 (patch a.data 64 (u64ToLeBytes v)) off = byteArrayReadU64 a.data off :=
    byteArrayReadU64_patch_disjoint (by
      rw [hSz]
      omega) (Or.inl h)
  simp only [hF 32 (by decide), hF 40 (by decide), hF 48 (by decide), hF 56 (by decide)]

/-- Shared 7-effect settlement conclusion (including exact `Nat` Core source debits via
    `coreCollatContract_apply_nat_exact`) for positive-payout partial `WithdrawVault`. -/
def WithdrawSettled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) (pay : UInt64) : Prop :=
  let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  Contract.succeeded
    (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
  c'.accts = (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c ∧
  (vaultOf c' vault).totalShares = (vaultOf c vault).totalShares - ixReq ix ∧
  (vaultOf c' vault).totalPending = (vaultOf c vault).totalPending -
    (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
  (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
  (recOf c' receipt).pending =
    (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
  (recOf c' receipt).cum = pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares
    (recOf c receipt).pending c.slot (recOf c receipt).lastAccrual ∧
  (recOf c' receipt).lastAccrual = c.slot ∧
  byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat - pay.toNat ∧
  byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat - pay.toNat ∧
  byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat - pay.toNat ∧
  (c'.acctOrEmpty dexVault).splAmount = (c.acctOrEmpty dexVault).splAmount - pay ∧
  (c'.acctOrEmpty dexVault).splAmount.toNat = (c.acctOrEmpty dexVault).splAmount.toNat - pay.toNat ∧
  (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
  (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
  (c'.acctOrEmpty dest).splOwner = owner ∧ (recOf c receipt).owner = owner ∧
  LedgerFunds c' ∧
  (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
    Contract.Protects foreignOwner c c'.accts)

/-- Shared Core Op 7 -> SPL Token post-state accounting helper for both partial and full-burn
    positive-payout `WithdrawVault` settlement theorems. -/
theorem withdrawVault_core_effects
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hCoreTok : (wm[10]'(by omega)).key ≠ splTokenProgId)
    {preDb : AccountDb} {c' : Chain}
    (hPreDex : preDb (wm[4]'(by omega)).key = c.acctOrEmpty (wm[4]'(by omega)).key)
    (hPrePfl : preDb (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key)
    (hPreV : preDb (wm[8]'(by omega)).key = c.acctOrEmpty (wm[8]'(by omega)).key)
    (hPreDst : preDb (wm[3]'(by omega)).key = c.acctOrEmpty (wm[3]'(by omega)).key)
    (hDexPost : c'.acctOrEmpty (wm[4]'(by omega)).key =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key preDb pay).apply preDb (wm[4]'(by omega)).key)
    (hPflPost : c'.acctOrEmpty (wm[5]'(by omega)).key =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key preDb pay).apply preDb (wm[5]'(by omega)).key)
    (hVPost : c'.acctOrEmpty (wm[8]'(by omega)).key =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key preDb pay).apply preDb (wm[8]'(by omega)).key)
    (hDstPost : c'.acctOrEmpty (wm[3]'(by omega)).key =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key preDb pay).apply preDb (wm[3]'(by omega)).key) :
    let owner := (wm[2]'(by omega)).key
    let dest := (wm[3]'(by omega)).key
    let dex := (wm[4]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    let auth := (wm[6]'(by omega)).key
    let mint := (wm[7]'(by omega)).key
    let dexVault := (wm[8]'(by omega)).key
    let core := (wm[10]'(by omega)).key
    let body := coreCollatContract dex pfl mint dexVault dest preDb pay
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat - pay ∧
    (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat =
      (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat - pay.toNat ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
    (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat =
      (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat - pay.toNat ∧
    byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat - pay ∧
    (byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat =
      (byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat - pay.toNat ∧
    (c'.acctOrEmpty dexVault).splAmount = (c.acctOrEmpty dexVault).splAmount - pay ∧
    (c'.acctOrEmpty dexVault).splAmount.toNat = (c.acctOrEmpty dexVault).splAmount.toNat - pay.toNat ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
    (c'.acctOrEmpty dest).splOwner = owner ∧
    body.SplNativeSafe
      (coreCollatScope core dex pfl auth dest mint dexVault (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) preDb ∧
    (∀ k, k ≠ dex → k ≠ pfl → k ≠ dexVault → k ≠ dest → body.apply preDb k = preDb k) := by
  let owner := (wm[2]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let auth := (wm[6]'(by omega)).key
  let mint := (wm[7]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  let body := coreCollatContract dex pfl mint dexVault dest preDb pay
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  have hEff := PromiseCoreDebitFwd.coreCollatContract_apply_effects
    (db := preDb) (dex := dex) (pfl := pfl) (mint := mint) (vault := dexVault) (dst := dest) (amt := pay)
    (hPreDex.symm ▸ ledger.dexSize) (hPrePfl.symm ▸ hSzP)
    (hPreV.symm ▸ ledger.transfer.srcSize) (hPreDst.symm ▸ ledger.transfer.dstSize)
    (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
    (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
    (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
  have hNat := PromiseCoreDebitFwd.coreCollatContract_apply_nat_exact
    (db := preDb) (dex := dex) (pfl := pfl) (mint := mint) (vault := dexVault) (dst := dest) (amt := pay)
    (hPreDex.symm ▸ ledger.dexSize) (hPrePfl.symm ▸ hSzP)
    (hPreV.symm ▸ ledger.transfer.srcSize) (hPreDst.symm ▸ ledger.transfer.dstSize)
    (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
    (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
    (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
    (hPreDex.symm ▸ ledger.dexTotalCap) (hPreDex.symm ▸ ledger.dexBalance)
    (hPrePfl.symm ▸ ledger.pflCapital) (hPreV.symm ▸ UInt64.le_iff_toNat_le.mpr ledger.transfer.debit)
    (hPreDst.symm ▸ ledger.transfer.credit)
  let dW := Contract.words dex
    [(Dex.totalCapitalOff, byteArrayReadU64 (preDb dex).data Dex.totalCapitalOff.toNat - pay),
     (Dex.vaultBalanceOff, byteArrayReadU64 (preDb dex).data Dex.vaultBalanceOff.toNat - pay)]
  let pW := Contract.words pfl
    [(PortfolioHeader.capitalOff, byteArrayReadU64 (preDb pfl).data PortfolioHeader.capitalOff.toNat - pay)]
  have hPreDV2 : pW.apply (dW.apply preDb) dexVault = c.acctOrEmpty dexVault := by
    rw [words_apply_other pfl dexVault _ _ (hKn 8 5 (by omega) (by omega) (by decide)),
      words_apply_other dex dexVault _ _ (hKn 8 4 (by omega) (by omega) (by decide)), hPreV]
  have hPreDst2 : pW.apply (dW.apply preDb) dest = c.acctOrEmpty dest := by
    rw [words_apply_other pfl dest _ _ (hKn 3 5 (by omega) (by omega) (by decide)),
      words_apply_other dex dest _ _ (hKn 3 4 (by omega) (by omega) (by decide)), hPreDst]
  have hDestOwn : (c'.acctOrEmpty dest).splOwner = owner := by
    rw [hDstPost]
    have hD1 : body.apply preDb dest =
        { c.acctOrEmpty dest with
          data := patch (c.acctOrEmpty dest).data 64 (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) } := by
      have hNe38 : (dest = dexVault) = False := eq_false (hKn 3 8 (by omega) (by omega) (by decide))
      dsimp only [body, coreCollatContract, Contract.splTransfer, Contract.apply]
      change ((Contract.store dest 64 (u64ToLeBytes ((preDb dest).splAmount + pay))).apply
        ((Contract.store dexVault 64 (u64ToLeBytes ((preDb dexVault).splAmount - pay))).apply
          (pW.apply (dW.apply preDb)))) dest = _
      simp only [Contract.apply, hNe38, hPreDst2, ↓reduceIte]
      rw [hPreDst]
    rw [hD1]
    exact (splOwner_patch_64 _ _ ledger.transfer.dstSize).trans ledger.destOwner
  have hSafeBody : body.SplNativeSafe
      (coreCollatScope core dex pfl auth dest mint dexVault (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) preDb := by
    refine .seq (.foreign ⟨hCoreTok, hCoreTok, hCoreTok⟩)
      (.seq (.foreign ⟨hCoreTok, hCoreTok⟩) (.invoke ?_))
    have hSplEq : Contract.splTransfer preDb dexVault dest pay =
        Contract.splTransfer (pW.apply (dW.apply preDb)) dexVault dest pay := by
      simp only [Contract.splTransfer, hPreDV2, hPreDst2]
      rw [hPreV, hPreDst]
    rw [hSplEq]
    exact Contract.splTransfer_splNativeSafe
      (fun hNat0 => by
        rw [hPreDV2] at hNat0
        have hN := hNat0.2.2
        rw [ledger.transfer.srcNative] at hN
        exact absurd hN (by decide))
      (fun hNat0 => by
        rw [hPreDst2] at hNat0
        have hN := hNat0.2.2
        rw [ledger.transfer.dstNative] at hN
        exact absurd hN (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDestOwn, hSafeBody, hEff.2.2.2.2.2.2.2⟩
  · rw [hDexPost, ← hPreDex]
    exact hEff.1
  · rw [hDexPost, ← hPreDex]
    exact hNat.1
  · rw [hDexPost, ← hPreDex]
    exact hEff.2.1
  · rw [hDexPost, ← hPreDex]
    exact hNat.2.1
  · rw [hPflPost, ← hPrePfl]
    exact hEff.2.2.1
  · rw [hPflPost, ← hPrePfl]
    exact hNat.2.2.1
  · rw [hVPost, ← hPreV]
    exact hEff.2.2.2.2.2.1
  · rw [hVPost, ← hPreV]
    exact hNat.2.2.2.1
  · rw [hDstPost, ← hPreDst]
    exact hEff.2.2.2.2.2.2.1
  · rw [hDstPost, ← hPreDst]
    exact hNat.2.2.2.2

/-- Full 7-effect settlement theorem for positive-payout partial `WithdrawVault` (`#200`, `#230`,
    `#246`), strictly from pre-state `VaultCoreLedger` + `VaultClockReady` (covering both flat
    `totalIm = 0` portfolios with active-flat legs/`posPnl ≥ 0` and open `totalIm ≠ 0`, `1 ≤ m ≤ 8`
    portfolios with live Pyth V2 `expo ≤ 6` / `expo = -8` pinned or unpinned feeds) +
    `CollatFreshFor` with zero `Admitted`, `CalleeFunds`, post-call `ExitGate`, or `CoreRely`
    premises:
    1. Vault `totalShares` and `totalPending` debit cleanly.
    2. Receipt `shares`, `pending`, `cum`, and `lastAccrual` update cleanly.
    3. Core DEX `totalCapital` and `vaultBalance` debit `pay`, and `vaultPfl.capital` debits `pay`
       (in both `UInt64` and exact `Nat`, via `coreCollatContract_apply_nat_exact`).
    4. DEX-vault SPL balance debits `pay`, and recipient SPL balance credits `pay` (in both
       `UInt64` and exact `Nat`), tied to `dest.splOwner = owner = receipt.owner`.
    5. `LedgerFunds` is preserved (`CpiUpdate2.ledger_cpi`) and every third-party owner outside
       `{pid, core, splTokenProgId}` satisfies `Contract.Protects` (`CpiUpdate2.protects_cpi`). -/
theorem withdrawVault_cpi_settled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawSettled c wm sg ix pid hLenM (linkedCore reg (d + 1) fb (caller :: stack) linked) linked pay := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let auth := (wm[6]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  have hCoreTok : core ≠ splTokenProgId := fun h => cfg.token (List.mem_cons.mpr (Or.inl h.symm))
  have hVal := withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clkReady
    (sp := STACK_MEM_HI) (by decide) (by decide)
  have hRef := Contract.refines (prog := prog) (ix := ix) hVal
  have hEnLoc : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
      (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en)
  have hEnFull : (vaultWithdrawFull c wm sg ix pid hLenM pay).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    ⟨hEnLoc, grants_and_body_enabled S hLenM en ledger⟩
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx c wm sg ix pid)) = true := hRef.1.mpr hEnFull
  have hAccts : c'.accts = (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  obtain ⟨hLocLam, hWrV, hWrR, hSzV, hSzR, hSzP, hOwnR, hVSh, hVPend, hRSh, hRPend, hRCum, hRLast⟩ :=
    local_burns_apply S hLenM en
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  obtain ⟨hMidDex, hMidPfl, hMidDV, hMidDst⟩ := midCore_eqs S hLenM en
  have hFullLam (key : Pubkey) :
      ((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty key).lamports =
        (c.acctOrEmpty key).lamports := by
    simp only [vaultWithdrawFull, coreCollatContract, Contract.apply, splTransfer_lamports, Contract.words_lamports]
    exact hLocLam key
  have hC'Acct (key : Pubkey) (hWr : metaIsWritable wm key = true) (hLive : (c.acctOrEmpty key).lamports ≠ 0) :
      c'.acctOrEmpty key = (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty key :=
    commit_acctOrEmpty_live hAccts hWr (hFullLam key) hLive
  have hLiveV : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzV]
    decide)
  have hLiveR : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzR]
    decide)
  have hLiveDex : (c.acctOrEmpty dex).lamports ≠ 0 := live_of_data_pos funded (by
    rw [ledger.dexSize]
    decide)
  have hLivePfl : (c.acctOrEmpty pfl).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzP]
    decide)
  have hLiveDV : (c.acctOrEmpty dexVault).lamports ≠ 0 := live_of_data_pos funded (by
    rw [ledger.transfer.srcSize]
    decide)
  have hLiveDst : (c.acctOrEmpty dest).lamports ≠ 0 := live_of_data_pos funded (by
    rw [ledger.transfer.dstSize]
    decide)
  obtain ⟨hDexCap, hDexCapN, hDexBal, hDexBalN, hPflCap, hPflCapN, hVBal, hVBalN, hDstBal, hDstBalN,
      hDestOwn, hSafeBody, hBodyOther⟩ :=
    withdrawVault_core_effects S hLenM ledger hSzP hCoreTok hMidDex hMidPfl hMidDV hMidDst
      (hC'Acct dex ledger.wrDex hLiveDex) (hC'Acct pfl ledger.wrPfl hLivePfl)
      (hC'Acct dexVault ledger.wrDexVault hLiveDV) (hC'Acct dest ledger.wrDest hLiveDst)
  have hFullVault : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty vault =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault :=
    hBodyOther vault
      (hKn 0 4 (by omega) (by omega) (by decide)) (hKn 0 5 (by omega) (by omega) (by decide))
      (hKn 0 8 (by omega) (by omega) (by decide)) (hKn 0 3 (by omega) (by omega) (by decide))
  have hFullRec : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt :=
    hBodyOther receipt
      (hKn 1 4 (by omega) (by omega) (by decide)) (hKn 1 5 (by omega) (by omega) (by decide))
      (hKn 1 8 (by omega) (by omega) (by decide)) (hKn 1 3 (by omega) (by omega) (by decide))
  have hLedger : LedgerFunds c' :=
    (withdrawAction (UInt64.ofNat wm.length)).ledger_cpi (prog := prog) (withdrawVaultIndex hLen) c.slot
      hVal hPidTok hSafeBody funded
  have hProt : ∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts := fun foreignOwner hP hC hT =>
    (withdrawAction (UInt64.ofNat wm.length)).protects_cpi (owner := foreignOwner) (prog := prog)
      (withdrawVaultIndex hLen) c.slot hVal hP (PromiseCoreDebitFwd.coreCollatContract_foreign hC hT) funded
  refine ⟨hSucc, hAccts, ?_, ?_, ?_, ?_, ?_, ?_,
    hDexCap, hDexCapN, hDexBal, hDexBalN, hPflCap, hPflCapN, hVBal, hVBalN, hDstBal, hDstBalN,
    hDestOwn, hOwnR, hLedger, hProt⟩
  · show byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalShares.toNat = _
    rw [(hC'Acct vault hWrV hLiveV).trans hFullVault]
    exact hVSh
  · show byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalPendingShares.toNat = _
    rw [(hC'Acct vault hWrV hLiveV).trans hFullVault]
    exact hVPend
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.shares.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRSh
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRPend
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.cumShareSlots.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRCum
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.lastAccrualSlot.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRLast

private theorem withdrawVault_checked_of_validates {a : Contract} {pda : Pubkey → Pubkey → Prop}
    (S : Prefix (11 + m) c wm sg ix pid) (runtime : VerifyCpiHandler) (linked : List (List UInt8))
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (swapCpi runtime linked (vEntry S sp)))
    (hValSp : a.Validates pda ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp))))
    (hValHi : a.Validates pda ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S STACK_MEM_HI)))) :
    Contract.CheckedResult art inp a pda ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded
        (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid (fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s)) wm sg ix).accts := by
  have hChecked : Contract.CheckedResult art inp a pda ⟨pid, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact hValSp
  have hModel := Contract.refines (prog := fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s))
    (ix := ix) hValHi
  exact ⟨hChecked, fun _ halt => hChecked.agrees hModel halt⟩

/-- Certified-ELF lift for positive-payout partial `WithdrawVault` (`#230`) via `HandlerCertified`:
    at the actual entry stack `sp`, the pinned `percolator_vault.so` binary realizes `vaultWithdrawFull`
    deterministically and without trapping, committing the exact two-level CPI database. -/
theorem withdrawVault_cpi_checked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (clkReady : VaultClockReady c wm m hLenM)
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    Contract.CheckedResult art inp (vaultWithdrawFull c wm sg ix pid hLenM pay)
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded
        (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid (fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s)) wm sg ix).accts := by
  exact withdrawVault_checked_of_validates S _ linked art ptr obs
    (withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clkReady room align)
    (withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clkReady
      (sp := STACK_MEM_HI) (by decide) (by decide))

/-- Static pre-state local checks for `WithdrawVault` excluding the delayed-queue obligations
    (`0 < pending`, `burnSh ≤ pending`, `unlock ≤ slot`, `burnSh ≤ shares`) that
    `vault_request_matures_after_delay` establishes from a committed `RequestWithdrawVault`. -/
structure VaultWithdrawBase (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Prop where
  ixLen : 9 ≤ ix.size
  signed : (wm[2]'(by omega)).key ∈ sg
  wrVault : metaIsWritable wm (wm[0]'(by omega)).key = true
  wrRec : metaIsWritable wm (wm[1]'(by omega)).key = true
  wrOwner : metaIsWritable wm (wm[2]'(by omega)).key = true
  vaultOwner : (c.acctOrEmpty (wm[0]'(by omega)).key).owner = pid
  vaultSize : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat
  vaultMagic : (vaultOf c (wm[0]'(by omega)).key).magic = MAGIC_PVAULT
  vaultPerc : (vaultOf c (wm[0]'(by omega)).key).percProg = (wm[10]'(by omega)).key
  vaultDex : byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.dex.toNat =
    (wm[4]'(by omega)).key
  tokProg : (wm[9]'(by omega)).key = splTokenProgId ∨ (wm[9]'(by omega)).key = splToken2022ProgId
  recOwner : (c.acctOrEmpty (wm[1]'(by omega)).key).owner = pid
  recSize : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat
  recMagic : (recOf c (wm[1]'(by omega)).key).magic = MAGIC_PVREC
  recVault : (recOf c (wm[1]'(by omega)).key).vault = (wm[0]'(by omega)).key
  recHolder : (recOf c (wm[1]'(by omega)).key).owner = (wm[2]'(by omega)).key
  vaultPfl : (vaultOf c (wm[0]'(by omega)).key).portfolio = (wm[5]'(by omega)).key
  pflOwner : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key
  pflSize : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat
  pflMagic : (pflOf c (wm[5]'(by omega)).key).magic = MAGIC_PORTFOLIO
  lockupFit : (recOf c (wm[1]'(by omega)).key).lastDeposit.toNat +
    (byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat).toNat < 2 ^ 64
  lockupDone : (recOf c (wm[1]'(by omega)).key).lastDeposit +
    byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat ≤ c.slot
  sameSlotOk : (pflOf c (wm[5]'(by omega)).key).totalIm = 0 ∨
    (recOf c (wm[1]'(by omega)).key).lastDeposit < c.slot
  pendCover : (if ixReq ix ≥ (recOf c (wm[1]'(by omega)).key).pending
      then (recOf c (wm[1]'(by omega)).key).pending else ixReq ix) ≤
    (vaultOf c (wm[0]'(by omega)).key).totalPending
  burnPos : 0 < ixReq ix
  totCover : (recOf c (wm[1]'(by omega)).key).shares ≤ (vaultOf c (wm[0]'(by omega)).key).totalShares
  deadKeep : DEAD_PV_SHARES ≤ (vaultOf c (wm[0]'(by omega)).key).totalShares - ixReq ix
  capFit : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
    (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64
  liveFit : (ixReq ix).toNat *
      ((pflOf c (wm[5]'(by omega)).key).capital + (pflOf c (wm[5]'(by omega)).key).totalLockedMm).toNat /
      (vaultOf c (wm[0]'(by omega)).key).totalShares.toNat < 2 ^ 64
  capQuotFit :
    let needCap := pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
      (recOf c (wm[1]'(by omega)).key).shares (ixReq ix) (recOf c (wm[1]'(by omega)).key).pending
    (if needCap != 0 then ixReq ix else (0 : UInt64)).toNat * (recOf c (wm[1]'(by omega)).key).exitCap.toNat /
      (if needCap != 0 then (recOf c (wm[1]'(by omega)).key).pending else (1 : UInt64)).toNat < 2 ^ 64

/-- Pre-state enablement of `vaultWithdrawLocal` from `VaultWithdrawBase` plus distinctness and
    delayed-queue checks. -/
theorem vaultWithdrawLocal_enabled_of_base
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLeSh : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot)) :
    (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  apply (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
    (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr
  have hNeVR : (wm[0]'(by omega)).key ≠ (wm[1]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hNeRO : (wm[1]'(by omega)).key ≠ (wm[2]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hTotPos : (vaultOf c (wm[0]'(by omega)).key).totalShares ≠ 0 := by
    intro h0
    have h1 := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hBurnLeSh base.totCover)
    have h2 := UInt64.lt_iff_toNat_lt.mp base.burnPos
    have h3 : (vaultOf c (wm[0]'(by omega)).key).totalShares.toNat = 0 := congrArg UInt64.toNat h0
    omega
  have hPendDenPos : (if pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
      (recOf c (wm[1]'(by omega)).key).shares (ixReq ix) (recOf c (wm[1]'(by omega)).key).pending != 0
      then (recOf c (wm[1]'(by omega)).key).pending else (1 : UInt64)) ≠ 0 := by
    split
    · rename_i hNeed
      have hPPos : (0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending := by
        by_cases hD : (vaultOf c (wm[0]'(by omega)).key).delay > 0
        · rcases hDelayOk with hD0 | ⟨hPos, _, _⟩
          · exfalso
            rw [hD0] at hD
            exact absurd hD (by decide)
          · exact hPos
        · unfold pvNeedCap at hNeed
          simp only [hD, ↓reduceIte] at hNeed
          split at hNeed
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            exact hCond.1.2
          · exact absurd hNeed (by decide)
      intro h0
      have hLt := UInt64.lt_iff_toNat_lt.mp hPPos
      have hZ : (recOf c (wm[1]'(by omega)).key).pending.toNat = 0 := congrArg UInt64.toNat h0
      omega
    · decide
  let rd : WithdrawRead :=
    ⟨ixReq ix,
     byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat,
     (vaultOf c (wm[0]'(by omega)).key).totalPending,
     (vaultOf c (wm[0]'(by omega)).key).totalShares,
     (vaultOf c (wm[0]'(by omega)).key).delay,
     byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat,
     (recOf c (wm[1]'(by omega)).key).lastDeposit,
     (recOf c (wm[1]'(by omega)).key).pending,
     (recOf c (wm[1]'(by omega)).key).shares,
     (recOf c (wm[1]'(by omega)).key).unlock,
     (recOf c (wm[1]'(by omega)).key).requestSlot,
     (recOf c (wm[1]'(by omega)).key).exitCap,
     (recOf c (wm[1]'(by omega)).key).minShares,
     (recOf c (wm[1]'(by omega)).key).lastAccrual,
     (recOf c (wm[1]'(by omega)).key).cum,
     (pflOf c (wm[5]'(by omega)).key).totalIm,
     (pflOf c (wm[5]'(by omega)).key).capital,
     (pflOf c (wm[5]'(by omega)).key).totalLockedMm⟩
  let pendDec := if rd.burnSh ≥ rd.pendingSh then rd.pendingSh else rd.burnSh
  let newVaultPend := rd.curPend - pendDec
  let cap := rd.freeCap + rd.lockedMm
  let livePayout := proRata rd.burnSh cap rd.totSh
  let needCap := pvNeedCap rd.delay rd.curSh rd.burnSh rd.pendingSh
  let capNum := if needCap != 0 then rd.burnSh else 0
  let capDen := if needCap != 0 then rd.pendingSh else 1
  let usedCap := proRata capNum rd.exitCap capDen
  let payout := if rd.delay > 0 then (if livePayout ≤ usedCap then livePayout else usedCap) else livePayout
  let plan := mkWithdrawPlan rd c.slot newVaultPend payout usedCap
  refine ⟨(rd, plan, (withdrawVaultWrites rd c.slot plan).words, (withdrawReceiptWrites rd c.slot plan).words),
    (Query.CpiUpdate2.eval_ok ..).mpr ⟨base.ixLen, ?_, ?_, rfl, rfl⟩⟩
  · svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg]
    refine ⟨decide_eq_true base.signed, base.wrVault, base.wrRec, base.wrOwner,
      by simp only [Query.inputs, withdrawVaultIndex, hNeVR, decide_false, Bool.not_false],
      by simp only [Query.inputs, withdrawVaultIndex, hNeRO, decide_false, Bool.not_false],
      ⟨decide_eq_true base.vaultOwner, congrArg UInt64.ofNat base.vaultSize, base.vaultMagic⟩,
      decide_eq_true base.vaultPerc.symm, decide_eq_true base.vaultDex.symm,
      base.tokProg, decide_eq_true base.recOwner, congrArg UInt64.ofNat base.recSize, base.recMagic,
      decide_eq_true base.recVault, decide_eq_true base.recHolder, decide_eq_true base.vaultPfl.symm,
      decide_eq_true base.pflOwner, congrArg UInt64.ofNat base.pflSize, base.pflMagic, rfl⟩
  · dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec]
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit]
    have hSame : (rd.preIm == 0 || decide (c.slot > rd.lastDepSlot)) = true := by
      rcases base.sameSlotOk with h0 | hLt
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hLt))
    have hDelay1 : (rd.delay == 0 || decide (rd.pendingSh > 0)) = true := by
      rcases hDelayOk with h0 | ⟨hPos, _, _⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hPos))
    have hDelay2 : (rd.delay == 0 || decide (rd.burnSh ≤ rd.pendingSh)) = true := by
      rcases hDelayOk with h0 | ⟨_, hLe, _⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hLe))
    have hDelay3 : (rd.delay == 0 || decide (c.slot ≥ rd.unlockSlot)) = true := by
      rcases hDelayOk with h0 | ⟨_, _, hMat⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hMat))
    have hReq (b : Bool) (e : UInt64) (hb : b = true) : (Query.Scalar.require b e).eval = .ok () := by
      simp only [Query.Scalar.require, hb, ↓reduceIte]
    refine ⟨rd.lastDepSlot + rd.lockup, ?_, hReq _ _ (decide_eq_true base.lockupDone), hReq _ _ hSame,
      newVaultPend, ?_, hReq _ _ ?_, cap, ?_, livePayout, ?_,
      hReq _ _ hDelay1, hReq _ _ hDelay2, hReq _ _ hDelay3, usedCap, ?_, rfl⟩
    · simp only [Query.Scalar.add, rd, base.lockupFit, ↓reduceIte]
    · simp only [Query.Scalar.sub, pendDec, newVaultPend, rd, base.pendCover, ↓reduceIte]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨base.burnPos, hBurnLeSh⟩, base.totCover⟩, base.deadKeep⟩
    · simp only [Query.Scalar.add, cap, rd, base.capFit, ↓reduceIte]
    · dsimp only [Query.Scalar.mulDiv, livePayout, proRata, cap, rd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hTotPos, base.liveFit⟩)]
      rfl
    · dsimp only [Query.Scalar.mulDiv, usedCap, proRata, capNum, capDen, needCap, rd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hPendDenPos, base.capQuotFit⟩)]
      rfl

/-- Account metas for a real `Percolator.Core.dispatch` Op 10 (`RefreshLeg`) crank transaction. -/
def refreshMetas (dex mkt pfl : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

/-- Zero or more real `Percolator.Core.dispatch` Op 10 (`RefreshLeg`) transactions executed on
    `refreshMetas dex mkt pfl` without touching `receipt` (`0` steps for flat vaults, `≥ 1` steps
    for open-leg vaults to stamp `L.lastRefreshSlot := next.slot` after `advanceSlot`, `#253`). -/
inductive CoreRefreshTrace (P : AgavePolicy) (receipt : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : CoreRefreshTrace P receipt c c
  | step {c cEnd : Chain} {corePid dex mkt pfl : Pubkey} {sg : List Pubkey} {ix : ByteArray}
      (S : LocalTxSetup c (refreshMetas dex mkt pfl) sg ix corePid) {t : SvmState}
      (hLen : ix.size = 1) (hTag : byteArrayRead ix 0 = IxOp.refreshLeg)
      (hStep : ExitStep P corePid Percolator.Core.dispatch S
        [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
         ⟨2, Nat.lt_succ_self 2⟩] t)
      (hNeDex : receipt ≠ dex) (hNeMkt : receipt ≠ mkt) (hNePfl : receipt ≠ pfl)
      (rest : CoreRefreshTrace P receipt
        (commitTx c (refreshMetas dex mkt pfl) sg t) cEnd) :
      CoreRefreshTrace P receipt c cEnd

theorem CoreRefreshTrace.slot_eq {P : AgavePolicy} {receipt : Pubkey} {c0 c1 : Chain}
    (h : CoreRefreshTrace P receipt c0 c1) : c1.slot = c0.slot := by
  induction h with
  | refl _ => rfl
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem CoreRefreshTrace.accts_receipt {P : AgavePolicy} {receipt : Pubkey} {c0 c1 : Chain}
    (h : CoreRefreshTrace P receipt c0 c1) : c1.accts receipt = c0.accts receipt := by
  induction h with
  | refl _ => rfl
  | @step _ _ _ dex mkt pfl _ _ _ _ _ _ hStep hNeDex hNeMkt hNePfl _ ih =>
    have hNotMem : receipt ∉ (refreshMetas dex mkt pfl).map TxAccMeta.key := by
      simp [refreshMetas, hNeDex, hNeMkt, hNePfl]
    exact ih.trans (hStep.lookup hNotMem)

theorem CoreRefreshTrace.recOf_eq {P : AgavePolicy} {receipt : Pubkey} {c0 c1 : Chain}
    (h : CoreRefreshTrace P receipt c0 c1) :
    recOf c1 receipt = recOf c0 receipt := by
  unfold recOf Chain.acctOrEmpty
  rw [h.accts_receipt]

/-- End-to-end delayed vault settlement from pre-state ledger facts (`#230`, `#253`):
    composes Op 5 (`RequestWithdrawVault`, via `vault_request_matures_after_delay`), monotonic
    cooldown wait (`advanceSlot`), an explicit `CoreRefreshTrace` of zero (flat) or more
    (open-leg) real `Percolator.Core.dispatch` Op 10 (`RefreshLeg`) transactions (`next → cRef`),
    and matured positive-payout partial Op 3 (`WithdrawVault`, via `withdrawVault_cpi_settled`),
    deriving `cRef.slot = next.slot`, `recOf cRef receipt = ticket`, pending shares, unlock slot,
    and share cover directly from the committed request ticket and refresh trace with zero
    `Admitted`, `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises. -/
theorem delayed_settlement_of_ledger
    {P : AgavePolicy} {c : Chain} {vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
    {ixReq0 : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) [owner] ixReq0 pid)
    (signed : P.Signed [owner])
    (fundedReq : Funded c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)))
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tagReq : byteArrayRead ixReq0 0 = 5) (lenReq : 9 ≤ ixReq0.size)
    (posReq : 0 < ixReq ixReq0) (leReq : ixReq ixReq0 ≤ (recOf c receipt).shares)
    (totReq : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (deadReq : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ixReq0)
    (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ixReq0).toNat < 2 ^ 64) :
    let RM := exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
    let ticket := requested c vault pfl ixReq0 (recOf c receipt)
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    ∃ t next, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      next = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      0 < (recOf next receipt).pending ∧
      (recOf next receipt).unlock ≤ next.slot ∧
      ∀ {cRef : Chain} {m : Nat} {wm : List TxAccMeta} {sg : List Pubkey} {ixW : ByteArray}
        (S2 : Prefix (11 + m) cRef wm sg ixW pid) (hLenM : 11 + m ≤ wm.length),
        let core := (wm[10]'(by omega)).key
        let pay := vaultWithdrawPayout cRef vault receipt pfl ixW
        CoreRefreshTrace P receipt next cRef →
        (wm[0]'(by omega)).key = vault →
        (wm[1]'(by omega)).key = receipt →
        (wm[2]'(by omega)).key = owner →
        (wm[5]'(by omega)).key = pfl →
        byteArrayRead ixW 0 = 3 →
        VaultWithdrawBase cRef wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) →
        ixReq ixW ≤ ixReq ixReq0 →
        ixReq ixW < (recOf cRef receipt).shares →
        0 < pay →
        LedgerFunds cRef →
        VaultCoreLedger S2 hLenM stack linked pay →
        Registered core reg fb caller stack →
        pubkeyToBytes core ∈ linked →
        VaultClockReady cRef wm m hLenM →
        pid ≠ splTokenProgId →
        WithdrawSettled cRef wm sg ixW pid hLenM runtime linked pay := by
  intro RM ticket runtime
  obtain ⟨t, next, step, wait, later, stored, hPendPos, hMature⟩ :=
    vault_request_matures_after_delay S signed fundedReq R N F navFit tagReq lenReq posReq leReq totReq
      deadReq idle due fitPend
  refine ⟨t, next, step, wait, later, stored, hPendPos, hMature, ?_⟩
  intro cRef m wm sg ixW S2 hLenM core pay hRef hV hR hO hP tagW base hBurnLeReq
    hPartial hPayPos funded ledger cfg member clkReady hPidTok
  have hRecEq : recOf cRef receipt = recOf next receipt := hRef.recOf_eq
  have hRecRef : recOf cRef receipt = ticket := hRecEq.trans stored
  have hPendEq : (recOf cRef receipt).pending = ixReq ixReq0 := by
    rw [hRecRef]
    rfl
  have hPendPosRef : 0 < (recOf cRef receipt).pending := hRecEq ▸ hPendPos
  have hMatureRef : (recOf cRef receipt).unlock ≤ cRef.slot := by
    rw [hRecEq, hRef.slot_eq]
    exact hMature
  have hBurnLePend : ixReq ixW ≤ (recOf cRef (wm[1]'(by omega)).key).pending := by
    rw [hR, hPendEq]
    exact hBurnLeReq
  have hEn : (vaultWithdrawLocal cRef wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ cRef.acctOrEmpty :=
    vaultWithdrawLocal_enabled_of_base S2 hLenM base (UInt64.le_of_lt (hR.symm ▸ hPartial))
      (Or.inr ⟨hR.symm ▸ hPendPosRef, hBurnLePend, hR.symm ▸ hMatureRef⟩)
  have hPayEq : pay = vaultWithdrawPayout cRef (wm[0]'(by omega)).key (wm[1]'(by omega)).key
      (wm[5]'(by omega)).key ixW := by
    rw [hV, hR, hP]
  exact withdrawVault_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S2 hLenM tagW hEn hPayPos hPayEq (hR.symm ▸ hPartial)
    funded ledger cfg member clkReady hPidTok

/-! ### Full-Burn `WithdrawVault` (`burn = receipt.shares`, Issue #242): Zero-Payout & Positive-Payout -/

/-- Closed-receipt 152-byte payload written by `pvCloseReceipt` (`MAGIC_CLOSED` at offset 0,
    remaining 148 bytes zeroed). -/
def closedReceiptBytes : List UInt8 :=
  u32ToLeBytes MAGIC_CLOSED ++ List.replicate (PvRecOff.size.toNat - 4) 0

/-- Functional contract for `pvCloseReceipt`: zeroes `receipt` data, writes `MAGIC_CLOSED` at
    offset 0, and transfers all `receipt` lamports to `owner` (outer `commit` reaps `receipt`). -/
def pvCloseReceiptContract (receipt owner : Pubkey) (recLam : UInt64) : Contract :=
  .seq (.store receipt 0 closedReceiptBytes) (.transfer receipt owner recLam)

/-- Full-burn zero-payout contract (`burn = receipt.shares`, `payout = 0`): local vault/receipt
    share burn followed by receipt closure and full rent refund to `owner`. -/
def vaultWithdrawFullZero (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Contract :=
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  .seq (vaultWithdrawLocal c wm sg ix pid hLen)
    (pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports)

/-- Full-burn positive-payout contract (`burn = receipt.shares`, `0 < payout`): local share burn,
    receipt closure + rent refund to `owner`, and Core Op 7 -> SPL Token payout CPI. -/
def vaultWithdrawFullBurn (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) {m : Nat} (hLenM : 11 + m ≤ wm.length) (pay : UInt64) : Contract :=
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let pre := vaultWithdrawFullZero c wm sg ix pid hLen
  .seq pre (.invoke (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key
      (wm[5]'(by omega)).key (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
    (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (pre.apply c.acctOrEmpty) pay))

private theorem u64_ofNat_size_eq {n : Nat} {k : UInt64} (h : UInt64.ofNat n = k) (hLt : n < 2 ^ 64) :
    n = k.toNat := by
  have h1 := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat'] at h1
  exact (Nat.mod_eq_of_lt (show n < 2 ^ 64 from hLt)).symm.trans h1

private theorem closedReceiptBytes_length : closedReceiptBytes.length = PvRecOff.size.toNat := by
  simp only [closedReceiptBytes, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  decide

private theorem mem_writeU32_eq {s : SvmState} {p x : Ptr} {v : UInt32} (hFit : p.toNat + 4 < 2 ^ 64) :
    (s.writeU32 p v).mem x =
      if p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4 then (u32ToLeBytes v)[x.toNat - p.toNat]?.getD 0
      else s.mem x := by
  have hEq (k : Nat) (hk : k < 4) : (x == p + UInt64.ofNat k) = decide (x.toNat = p.toNat + k) := by
    by_cases h : x.toNat = p.toNat + k
    · have hx : x = p + UInt64.ofNat k := UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        exact h)
      rw [decide_eq_true h, hx, beq_self_eq_true]
    · have hne : x ≠ p + UInt64.ofNat k := fun he => h (by
        have := congrArg UInt64.toNat he
        rwa [u64_add_ofNat_toNat_noWrap (by omega)] at this)
      rw [beq_false_of_ne hne, decide_eq_false h]
  have h0 : (x == p) = decide (x.toNat = p.toNat) := by simpa [u64_add_0] using hEq 0 (by decide)
  have h1 : (x == p + 1) = decide (x.toNat = p.toNat + 1) := hEq 1 (by decide)
  have h2 : (x == p + 2) = decide (x.toNat = p.toNat + 2) := hEq 2 (by decide)
  have h3 : (x == p + 2 + 1) = decide (x.toNat = p.toNat + 3) := by
    rw [u64_add_assoc]
    exact hEq 3 (by decide)
  have hb0 : v.toUInt16.toUInt8 = v.toUInt8 :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [UInt32.toBitVec_toUInt8, hi])
  have hb1 : (v.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
        hi, show 8 + i < 16 by omega])
  have hb2 : (v >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, hi])
  have hb3 : ((v >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 :=
    UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp [UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
        hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega])
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  rw [h3, h2, h1, h0]
  by_cases c3 : x.toNat = p.toNat + 3
  · simp only [decide_eq_true c3, ↓reduceIte]
    rw [ite_eq_left ⟨by omega, by omega⟩, show x.toNat - p.toNat = 3 by omega]
    exact hb3
  · simp only [decide_eq_false c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : x.toNat = p.toNat + 2
    · simp only [decide_eq_true c2, ↓reduceIte]
      rw [ite_eq_left ⟨by omega, by omega⟩, show x.toNat - p.toNat = 2 by omega]
      exact hb2
    · simp only [decide_eq_false c2, Bool.false_eq_true, ↓reduceIte]
      by_cases c1 : x.toNat = p.toNat + 1
      · simp only [decide_eq_true c1, ↓reduceIte]
        rw [ite_eq_left ⟨by omega, by omega⟩, show x.toNat - p.toNat = 1 by omega]
        exact hb1
      · simp only [decide_eq_false c1, Bool.false_eq_true, ↓reduceIte]
        by_cases c0 : x.toNat = p.toNat
        · simp only [decide_eq_true c0, ↓reduceIte]
          rw [ite_eq_left ⟨by omega, by omega⟩, show x.toNat - p.toNat = 0 by omega]
          exact hb0
        · simp only [decide_eq_false c0, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (by omega)]

private theorem mem_writeU64_in {s : SvmState} {p x : Ptr} {v : UInt64}
    (hFit : p.toNat + 8 < 2 ^ 64) (hLo : p.toNat ≤ x.toNat) (hHi : x.toNat < p.toNat + 8) :
    (s.writeU64 p v).mem x = u64Byte v (x.toNat - p.toNat) := by
  have hp4 : (p + 4).toNat = p.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  unfold SvmState.writeU64
  dsimp only
  rw [mem_writeU32_eq (by omega)]
  by_cases hGe4 : p.toNat + 4 ≤ x.toNat
  · rw [ite_eq_left ⟨by omega, by omega⟩]
    have hSub : x.toNat - (p + 4).toNat = x.toNat - p.toNat - 4 := by omega
    have hCases : x.toNat - p.toNat = 4 ∨ x.toNat - p.toNat = 5 ∨
        x.toNat - p.toNat = 6 ∨ x.toNat - p.toNat = 7 := by omega
    rcases hCases with h | h | h | h
    · rw [hSub, h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hi])
    · rw [hSub, h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 8 + i < 32 by omega, show 32 + (8 + i) = 40 + i by omega])
    · rw [hSub, h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega])
    · rw [hSub, h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 24 + i < 32 by omega, show 32 + (24 + i) = 56 + i by omega])
  · rw [ite_eq_right (by omega), mem_writeU32_eq (by omega), ite_eq_left ⟨hLo, by omega⟩]
    have hCases : x.toNat - p.toNat = 0 ∨ x.toNat - p.toNat = 1 ∨
        x.toNat - p.toNat = 2 ∨ x.toNat - p.toNat = 3 := by omega
    rcases hCases with h | h | h | h
    · rw [h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt64.toBitVec_toUInt8, hi])
    · rw [h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 8 + i < 32 by omega])
    · rw [h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 16 + i < 32 by omega])
    · rw [h]
      exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
        simp [u32ToLeBytes, u64Byte, UInt32.toBitVec_shiftRight, UInt64.toBitVec_toUInt8,
          UInt64.toBitVec_shiftRight, hi, show 24 + i < 32 by omega])

theorem u64Byte_zero (k : Nat) : u64Byte 0 k = 0 := by
  unfold u64Byte
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi])

private theorem zeroWords_fwd (base off nWords : UInt64) (s : SvmState)
    (hNW : base.toNat + off.toNat + nWords.toNat * 8 < 2 ^ 64) :
    ∃ t, CPI.zeroWords base off nWords s = .ok () t ∧
      (∀ x, (base.toNat + off.toNat ≤ x.toNat ∧ x.toNat < base.toNat + off.toNat + nWords.toNat * 8) → t.mem x = 0) ∧
      (∀ x, ¬ (base.toNat + off.toNat ≤ x.toNat ∧ x.toNat < base.toNat + off.toNat + nWords.toNat * 8) →
        t.mem x = s.mem x) ∧
      t.stackSp = s.stackSp ∧ t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧ CfgEq s t := by
  suffices ∀ (k : Nat) (o nw : UInt64) (st : SvmState), nw.toNat = k →
      base.toNat + o.toNat + k * 8 < 2 ^ 64 →
      ∃ t, CPI.zeroWords base o nw st = .ok () t ∧
        (∀ x, (base.toNat + o.toNat ≤ x.toNat ∧ x.toNat < base.toNat + o.toNat + k * 8) → t.mem x = 0) ∧
        (∀ x, ¬ (base.toNat + o.toNat ≤ x.toNat ∧ x.toNat < base.toNat + o.toNat + k * 8) → t.mem x = st.mem x) ∧
        t.stackSp = st.stackSp ∧ t.txDataAllocated = st.txDataAllocated ∧ t.slot = st.slot ∧ CfgEq st t from
    this nWords.toNat off nWords s rfl hNW
  intro k
  induction k with
  | zero =>
    intro o nw st hk _
    have h0 : nw = 0 := UInt64.toNat_inj.mp hk
    subst h0
    refine ⟨st, ?_, fun _ hx => by omega, fun _ _ => rfl, rfl, rfl, rfl, CfgEq.refl st⟩
    rw [CPI.zeroWords.eq_def]
    rfl
  | succ n ih =>
    intro o nw st hk hBound
    have hNe : (nw == 0) = false := beq_false_of_ne fun h0 => by
      rw [h0] at hk
      exact Nat.noConfusion hk
    have hAddO : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hO8 : (o + 8).toNat = o.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hSub1 : (nw - 1).toNat = n := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_sub_toNat_noWrap (by omega), hk, h1]
      omega
    let st1 := st.writeU64 (base + o) 0
    obtain ⟨t, hRec, hZero, hOut, hSp, hAlloc, hSlot, hCfg⟩ := ih (o + 8) (nw - 1) st1 hSub1 (by omega)
    refine ⟨t, ?_, fun x hx => ?_, fun x hx => ?_, hSp, hAlloc, hSlot, hCfg⟩
    · rw [CPI.zeroWords.eq_def]
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte]
      exact (bind_ok (show storeU64 base o 0 st = .ok () st1 from rfl)).trans hRec
    · by_cases hLow : x.toNat < base.toNat + o.toNat + 8
      · have hNotHi : ¬ (base.toNat + (o + 8).toNat ≤ x.toNat ∧ x.toNat < base.toNat + (o + 8).toNat + n * 8) := by
          omega
        rw [hOut x hNotHi, mem_writeU64_in (by omega) (by omega) (by omega)]
        exact u64Byte_zero _
      · exact hZero x ⟨by omega, by omega⟩
    · have hNotHi : ¬ (base.toNat + (o + 8).toNat ≤ x.toNat ∧ x.toNat < base.toNat + (o + 8).toNat + n * 8) := by
        omega
      rw [hOut x hNotHi]
      exact mem_writeU64_disj (by omega) (by omega)

theorem pvCloseReceipt_fwd {rSlot oSlot : AccountView} {s : SvmState}
    (hRBound : rSlot.toNat + 88 + PvRecOff.size.toNat < 2 ^ 64)
    (hOBound : oSlot.toNat + 88 < 2 ^ 64)
    (hDisjRO : rSlot.toNat + 88 + PvRecOff.size.toNat ≤ oSlot.toNat ∨
      oSlot.toNat + 88 ≤ rSlot.toNat)
    (hLamFit : (s.readU64 (oSlot + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rSlot + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    let rData := AccountView.dataPtr rSlot
    let recLam := s.readU64 (rSlot + ABI.accLamportsOffset)
    let ownLam := s.readU64 (oSlot + ABI.accLamportsOffset)
    ∃ t, pvCloseReceipt rSlot oSlot s = .ok () t ∧
      (∀ x, (rData.toNat ≤ x.toNat ∧ x.toNat < rData.toNat + PvRecOff.size.toNat) →
        t.mem x = closedReceiptBytes[x.toNat - rData.toNat]?.getD 0) ∧
      (∀ x, ((oSlot + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (oSlot + ABI.accLamportsOffset).toNat + 8) →
        t.mem x = u64Byte (ownLam + recLam) (x.toNat - (oSlot + ABI.accLamportsOffset).toNat)) ∧
      (∀ x, ((rSlot + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (rSlot + ABI.accLamportsOffset).toNat + 8) →
        t.mem x = 0) ∧
      (∀ x, ¬ (rData.toNat ≤ x.toNat ∧ x.toNat < rData.toNat + PvRecOff.size.toNat) →
        ¬ ((oSlot + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (oSlot + ABI.accLamportsOffset).toNat + 8) →
        ¬ ((rSlot + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (rSlot + ABI.accLamportsOffset).toNat + 8) →
        t.mem x = s.mem x) ∧
      t.stackSp = s.stackSp ∧ t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧ CfgEq s t := by
  let rData := AccountView.dataPtr rSlot
  have hRD : rData.toNat = rSlot.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hRL : (rSlot + ABI.accLamportsOffset).toNat = rSlot.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hOL : (oSlot + ABI.accLamportsOffset).toNat = oSlot.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hSz152 : PvRecOff.size.toNat = 152 := rfl
  have hNW : rData.toNat + (0 : UInt64).toNat + (PvRecOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    change rData.toNat + 0 + 19 * 8 < 2 ^ 64
    omega
  obtain ⟨t1, hZ, hZIn, hZOut, hSp1, hAl1, hSl1, hCfg1⟩ := zeroWords_fwd rData 0 (PvRecOff.size >>> 3) s hNW
  have hMag0 : rData + PvRecOff.magic = rData := u64_add_0 rData
  let t2 := t1.writeU32 rData MAGIC_CLOSED
  have hRLRead : t2.readU64 (rSlot + ABI.accLamportsOffset) = s.readU64 (rSlot + ABI.accLamportsOffset) := by
    refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
    have h2 : t2.mem z = t1.mem z := by
      rw [mem_writeU32_eq (by omega)]
      exact ite_eq_right (by omega)
    exact h2.trans (hZOut z (by
      change ¬ (rData.toNat + 0 ≤ z.toNat ∧ z.toNat < rData.toNat + 0 + 19 * 8)
      omega))
  have hOLRead : t2.readU64 (oSlot + ABI.accLamportsOffset) = s.readU64 (oSlot + ABI.accLamportsOffset) := by
    refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
    have h2 : t2.mem z = t1.mem z := by
      rw [mem_writeU32_eq (by omega)]
      exact ite_eq_right (by omega)
    exact h2.trans (hZOut z (by
      change ¬ (rData.toNat + 0 ≤ z.toNat ∧ z.toNat < rData.toNat + 0 + 19 * 8)
      omega))
  let t3 := t2.writeU64 (oSlot + ABI.accLamportsOffset)
    (s.readU64 (oSlot + ABI.accLamportsOffset) + s.readU64 (rSlot + ABI.accLamportsOffset))
  let t4 := t3.writeU64 (rSlot + ABI.accLamportsOffset) 0
  refine ⟨t4, ?_, fun x ⟨hx1, hx2⟩ => ?_, fun x ⟨hx1, hx2⟩ => ?_, fun x ⟨hx1, hx2⟩ => ?_, fun x h1 h2 h3 => ?_,
    hSp1, hAl1, hSl1, hCfg1⟩
  · unfold pvCloseReceipt
    refine (bind_ok hZ).trans ?_
    refine (bind_ok (show storeU32 rData PvRecOff.magic MAGIC_CLOSED t1 = .ok () t2 from by
      show SvmStep.ok () (t1.writeU32 (rData + PvRecOff.magic) MAGIC_CLOSED) = SvmStep.ok () t2
      rw [hMag0])).trans ?_
    refine (bind_ok (show AccountView.lamports rSlot t2 =
      .ok (t2.readU64 (rSlot + ABI.accLamportsOffset)) t2 from rfl)).trans ?_
    refine (bind_ok (show AccountView.lamports oSlot t2 =
      .ok (t2.readU64 (oSlot + ABI.accLamportsOffset)) t2 from rfl)).trans ?_
    rw [hRLRead, hOLRead]
    refine (bind_ok (fwd_checkedAdd64 _ _ t2 hLamFit).run).trans ?_
    exact (bind_ok (show AccountView.setLamports oSlot _ t2 = .ok () t3 from rfl)).trans rfl
  · have hIn1 : (AccountView.dataPtr rSlot).toNat ≤ x.toNat := hx1
    have hIn2 : x.toNat < (AccountView.dataPtr rSlot).toNat + 152 := hSz152 ▸ hx2
    have hRDEq : (AccountView.dataPtr rSlot).toNat = rSlot.toNat + 88 := hRD
    rw [mem_writeU64_disj (by omega) (by omega), mem_writeU64_disj (by omega) (by omega)]
    rw [mem_writeU32_eq (by omega)]
    by_cases h4 : x.toNat - (AccountView.dataPtr rSlot).toNat < 4
    · rw [ite_eq_left ⟨hIn1, by omega⟩]
      unfold closedReceiptBytes
      rw [List.getElem?_append_left (by
        simp [u32ToLeBytes]
        omega)]
    · rw [ite_eq_right (by omega),
        hZIn x ⟨by
            change (AccountView.dataPtr rSlot).toNat + 0 ≤ x.toNat
            omega,
          by
            change x.toNat < (AccountView.dataPtr rSlot).toNat + 0 + 19 * 8
            omega⟩]
      unfold closedReceiptBytes
      rw [List.getElem?_append_right (by
        simp [u32ToLeBytes]
        omega)]
      simp only [u32ToLeBytes, List.length_cons, List.length_nil]
      rw [List.getElem?_replicate, ite_eq_left (by omega)]
      rfl
  · rw [mem_writeU64_disj (by omega) (by omega)]
    exact mem_writeU64_in (by omega) hx1 hx2
  · rw [mem_writeU64_in (by omega) hx1 hx2]
    exact u64Byte_zero _
  · have hRDEq : (AccountView.dataPtr rSlot).toNat = rSlot.toNat + 88 := hRD
    have hNotR : ¬ ((AccountView.dataPtr rSlot).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr rSlot).toNat + 152) := by
      simpa only [hSz152] using h1
    rw [mem_writeU64_disj (by omega) (by omega), mem_writeU64_disj (by omega) (by omega)]
    rw [mem_writeU32_eq (by omega), ite_eq_right (by omega)]
    exact hZOut x (by
      change ¬ ((AccountView.dataPtr rSlot).toNat + 0 ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr rSlot).toNat + 0 + 19 * 8)
      omega)

theorem slot_disj_of_nonDup {n : Nat} (S : Prefix n c wm sg ix pid)
    {a b : Nat} (ha : a < wm.length) (hb : b < wm.length) (hne : a ≠ b)
    (hnda : ((txAccSpecs c wm sg)[a]'(txAccSpecs_length c wm sg ▸ ha)).isDup = false)
    (hndb : ((txAccSpecs c wm sg)[b]'(txAccSpecs_length c wm sg ▸ hb)).isDup = false) :
    (accPtr ACC_MEM_LO (txAccSpecs c wm sg) a).toNat + 88 + (c.acctOrEmpty (wm[a]'ha).key).data.size ≤
      (accPtr ACC_MEM_LO (txAccSpecs c wm sg) b).toNat ∨
    (accPtr ACC_MEM_LO (txAccSpecs c wm sg) b).toNat + 88 + (c.acctOrEmpty (wm[b]'hb).key).data.size ≤
      (accPtr ACC_MEM_LO (txAccSpecs c wm sg) a).toNat := by
  have hHv := S.slots.validInput
  have hStep (i j : Nat) (hi : i < wm.length) (hj : j < wm.length) (hlt : i < j)
      (hndi : ((txAccSpecs c wm sg)[i]'(txAccSpecs_length c wm sg ▸ hi)).isDup = false) :
      (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i).toNat + 88 + (c.acctOrEmpty (wm[i]'hi).key).data.size ≤
        (accPtr ACC_MEM_LO (txAccSpecs c wm sg) j).toNat := by
    have hiS : i < S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hi
    have hjS : j < S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj
    have hBi := slot_bounds hHv hiS hndi
    have hMono := accOffsetNat_mono (accs := S.slots.specs) (show i + 1 ≤ j by omega) (Nat.le_of_lt hjS)
    rw [accOffsetNat_succ hiS] at hMono
    have hPi := hHv.accPtr_toNat (k := i) (Nat.le_of_lt hiS)
    have hPj := hHv.accPtr_toNat (k := j) (Nat.le_of_lt hjS)
    have hIi := serializeTx_slot_info c wm sg ix pid S.bounds (j := i) hi hndi
    have hDlNat : (S.slots.sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[i]'hi).key).data.size := by
      have hdl := hIi.2.2.2.2.2.2.1
      change S.slots.sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (wm[i]'hi).key).data.size at hdl
      rw [hdl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[i] (List.getElem_mem hi))
    have h1 := hBi.1.2
    have h2 := hBi.2
    simp only [TxSlotBundle.specs] at hPi hPj hMono h1 h2
    omega
  by_cases hlt : a < b
  · exact .inl (hStep a b ha hb hlt hnda)
  · exact .inr (hStep b a hb ha (by omega) hndb)

private theorem local_lamports_eq {hLen : 11 ≤ wm.length}
    (en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (k : Pubkey) :
    ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  dsimp only [vaultWithdrawLocal, Query.CpiUpdate2.localModel]
  rw [hEv]
  change ((Contract.words _ fs₂).apply ((Contract.words _ fs₁).apply c.acctOrEmpty) k).lamports = _
  have hW (key : Pubkey) (fs : Contract.Words) (db : AccountDb) (x : Pubkey) :
      ((Contract.words key fs).apply db x).lamports = (db x).lamports := by
    induction fs generalizing db with
    | nil => rfl
    | cons w rest ih =>
      refine (ih _).trans ?_
      simp only [Contract.apply]
      by_cases hx : x = key
      · simp [hx]
      · simp [hx]
  exact (hW ..).trans (hW ..)

private theorem mid_close_geom {n : Nat} (S : Prefix n c wm sg ix pid) (hn : 11 ≤ n)
    (hLen : n ≤ wm.length) {mid : SvmState}
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans hn hLen)).apply c.acctOrEmpty) mid)
    (hLocLam : ∀ k, ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans hn hLen)).apply c.acctOrEmpty k).lamports =
      (c.acctOrEmpty k).lamports)
    (hWrR : metaIsWritable wm (wm[1]'(by omega)).key = true)
    (hWrO : metaIsWritable wm (wm[2]'(by omega)).key = true)
    (hSzR : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat) :
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    mid.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt).lamports ∧
    mid.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = (c.acctOrEmpty owner).lamports ∧
    (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 ∧
    (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size < 2 ^ 64 ∧
    ((S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ≤ (S.slots.slotPtr 2).toNat ∨
     (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size ≤ (S.slots.slotPtr 1).toNat) := by
  have hNd (j : Nat) (hj : j < n) : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸
      Nat.lt_of_lt_of_le hj hLen)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ hj)
  have hInfo1 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 1) (by omega) (hNd 1 (by omega))
  have hInfo2 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 2) (by omega) (hNd 2 (by omega))
  refine ⟨(congrArg ChainAcct.lamports (hMidEnc 1 (by
      change 1 < wm.length
      omega) hWrR (hNd 1 (by omega)))).trans (hLocLam _),
    (congrArg ChainAcct.lamports (hMidEnc 2 (by
      change 2 < wm.length
      omega) hWrO (hNd 2 (by omega)))).trans (hLocLam _), ?_, ?_, ?_⟩
  · have := hInfo1.2.1
    change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty wm[1].key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at this
    rw [hSzR] at this
    omega
  · have := hInfo2.2.1
    change (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty wm[2].key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at this
    omega
  · have hSz1 : (c.acctOrEmpty wm[1].key).data.size = PvRecOff.size.toNat := hSzR
    simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hSz1] using
      slot_disj_of_nonDup S (a := 1) (b := 2) (by omega) (by omega) (by decide) (hNd 1 (by omega)) (hNd 2 (by omega))

theorem pvCloseReceipt_encodes {n : Nat} (S : Prefix n c wm sg ix pid) (hn : 11 ≤ n)
    (hLen : n ≤ wm.length) {mid t : SvmState}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans hn hLen)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans hn hLen)).apply c.acctOrEmpty) mid)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (hClose : pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) mid = .ok () t) :
    Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawFullZero c wm sg ix pid (Nat.le_trans hn hLen)).apply c.acctOrEmpty) t := by
  let h11 : 11 ≤ wm.length := Nat.le_trans hn hLen
  let loc := vaultWithdrawLocal c wm sg ix pid h11
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let midDb := loc.apply c.acctOrEmpty
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex h11) c.slot).mp en
  have hWrR : metaIsWritable wm receipt = true := (withdrawVault_safe _ _ _ _ _ _ _ hEv).2.2.2.2.1
  have hWrO : metaIsWritable wm owner = true := by
    obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    exact hRead.2.2.2.1
  have hSzR : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat := by
    obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, szR, _⟩ := hRead
    dsimp only [Query.inputs, withdrawVaultIndex] at szR
    exact u64_ofNat_size_eq szR (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (S.bounds.2.1 wm[1] (List.getElem_mem (by omega))))
  have hNeRO : receipt ≠ owner := prefix_key_ne S hLen (by omega) (by omega) (by decide)
  have hLocLam := local_lamports_eq en
  have hNd (j : Nat) (hj : j < n) : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸
      Nat.lt_of_lt_of_le hj hLen)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ hj)
  have hEnc1 := hMidEnc 1 (by
    change 1 < wm.length
    omega) hWrR (hNd 1 (by omega))
  have hEnc2 := hMidEnc 2 (by
    change 2 < wm.length
    omega) hWrO (hNd 2 (by omega))
  have hInfo2 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 2) (by omega) (hNd 2 (by omega))
  obtain ⟨hMidRLam, hMidOLam, hB1, hB2Full, hDisj12'⟩ :=
    mid_close_geom S hn hLen hMidEnc hLocLam hWrR hWrO hSzR
  change (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ≤ (S.slots.slotPtr 2).toNat ∨
    (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size ≤ (S.slots.slotPtr 1).toNat at hDisj12'
  have hB2 : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := by omega
  have hSz152 : PvRecOff.size.toNat = 152 := rfl
  obtain ⟨t', hRun', hInR, hInOL, hInRL, hOut, _, _, _, _⟩ :=
    pvCloseReceipt_fwd (rSlot := S.slots.slotPtr 1) (oSlot := S.slots.slotPtr 2) (s := mid)
      hB1 hB2 (by
        rcases hDisj12' with h | h
        · exact .inl h
        · exact .inr (by omega))
      (by
        rw [hMidOLam, hMidRLam]
        exact hLamFit)
  cases (hClose.symm.trans hRun')
  intro q hq
  dsimp only
  intro wr nd
  have hqW : q < wm.length := hq
  let key := (wm[q]'hqW).key
  let ptr := accPtr ACC_MEM_LO (txAccSpecs c wm sg) q
  have hInfoQ := serializeTx_slot_info c wm sg ix pid S.bounds (j := q) hqW nd
  have hEncQ := hMidEnc q hq wr nd
  have hLenQ : (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty key).data.size := by
    have hSz := congrArg (fun a : ChainAcct => a.data.size) hEncQ
    simp only [readChainAcctFromSlot, readByteArray_size] at hSz
    exact hSz.trans (loc.metadata c.acctOrEmpty key).2.2.2
  have hQBound : ptr.toNat + 88 + (c.acctOrEmpty key).data.size < 2 ^ 64 := by
    have hI := hInfoQ.2.1
    change ptr.toNat + 88 + (c.acctOrEmpty key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI
    omega
  have hRData : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hRL : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hOL : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hQMemOut (hq1 : q ≠ 1) (hq2 : q ≠ 2) :
      readChainAcctFromSlot t key ptr (c.acctOrEmpty key).executable =
      readChainAcctFromSlot mid key ptr (c.acctOrEmpty key).executable := by
    have hD1 : ptr.toNat + 88 + (c.acctOrEmpty key).data.size ≤ (S.slots.slotPtr 1).toNat ∨
        (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ≤ ptr.toNat := by
      have hSz1 : (c.acctOrEmpty wm[1].key).data.size = PvRecOff.size.toNat := hSzR
      simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hSz1] using
        slot_disj_of_nonDup S (a := q) (b := 1) hqW (by omega) hq1 nd (hNd 1 (by omega))
    have hD2 : ptr.toNat + 88 + (c.acctOrEmpty key).data.size ≤ (S.slots.slotPtr 2).toNat ∨
        (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size ≤ ptr.toNat := by
      simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs] using
        slot_disj_of_nonDup S (a := q) (b := 2) hqW (by omega) hq2 nd (hNd 2 (by omega))
    refine readChainAcctFromSlot_eq_of_mem (by omega) fun x hxLo hxHi => ?_
    rw [hLenQ] at hxHi
    exact hOut x (by omega) (by omega) (by omega)
  by_cases hq1 : q = 1
  · subst hq1
    have hOwn40 : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hDL80 : (S.slots.slotPtr 1 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 1).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hPostOwn : readPubkey t (S.slots.slotPtr 1 + ABI.accOwnerOffset) = (midDb receipt).owner := by
      have h0 : readPubkey t (S.slots.slotPtr 1 + ABI.accOwnerOffset) =
          readPubkey mid (S.slots.slotPtr 1 + ABI.accOwnerOffset) := by
        refine readPubkey_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
        exact hOut z (by omega) (by omega) (by omega)
      exact h0.trans (congrArg ChainAcct.owner hEnc1)
    have hPostLam : t.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = 0 := by
      have h0 : t.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
          (SvmState.writeU64 mid (S.slots.slotPtr 1 + ABI.accLamportsOffset) 0).readU64
            (S.slots.slotPtr 1 + ABI.accLamportsOffset) := by
        refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
        rw [hInRL z ⟨hz1, hz2⟩, mem_writeU64_in (by omega) hz1 hz2]
        exact (u64Byte_zero _).symm
      exact h0.trans (SvmState.readU64_writeU64_same mid (S.slots.slotPtr 1 + ABI.accLamportsOffset) 0)
    have hPostDL : t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
        mid.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) := by
      refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
      exact hOut z (by omega) (by omega) (by omega)
    have hPostData : readByteArray t (S.slots.dataPtr 1) (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat =
        patch (midDb receipt).data 0 closedReceiptBytes := by
      have hSzMid : (midDb receipt).data.size = PvRecOff.size.toNat :=
        (loc.metadata c.acctOrEmpty receipt).2.2.2.trans hSzR
      have hDL : (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat = PvRecOff.size.toNat := by
        rw [hPostDL]
        exact hLenQ.trans hSzR
      have hSz1 : (readByteArray t (S.slots.dataPtr 1)
          (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat).size =
          PvRecOff.size.toNat := (readByteArray_size ..).trans hDL
      have hSz2 : (patch (midDb receipt).data 0 closedReceiptBytes).size = PvRecOff.size.toNat :=
        (patch_size ..).trans hSzMid
      apply ByteArray.ext
      apply Array.ext
      · exact hSz1.trans hSz2.symm
      · intro i hi1 hi2
        have hi : i < PvRecOff.size.toNat := hSz1 ▸ hi1
        have hLHS := byteArrayRead_readByteArray t (S.slots.dataPtr 1)
          (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat i (hDL.symm ▸ hi)
        have hRHS := patch_byte (a := (midDb receipt).data) (i := 0) (j := i) (v := closedReceiptBytes)
          (hSzMid.symm ▸ hi)
        have hEqL : (readByteArray t (S.slots.dataPtr 1)
            (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat).data[i]'hi1 =
            t.mem (S.slots.dataPtr 1 + UInt64.ofNat i) := by
          have h1 : byteArrayRead (readByteArray t (S.slots.dataPtr 1)
              (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat) i =
              (readByteArray t (S.slots.dataPtr 1)
                (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat).data[i]'hi1 := by
            simp only [byteArrayRead, ByteArray.size, hi1, ↓reduceDIte]
            rfl
          exact h1.symm.trans hLHS
        have hEqR : (patch (midDb receipt).data 0 closedReceiptBytes).data[i]'hi2 =
            closedReceiptBytes[i]?.getD ((midDb receipt).data[i]'(hSzMid.symm ▸ hi)) := by
          have h1 : byteArrayRead (patch (midDb receipt).data 0 closedReceiptBytes) i =
              (patch (midDb receipt).data 0 closedReceiptBytes).data[i]'hi2 := by
            simp only [byteArrayRead, ByteArray.size, hi2, ↓reduceDIte]
            rfl
          rw [← h1, hRHS, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
        rw [hEqL, hEqR]
        have hAddr : (AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat i).toNat =
            (AccountView.dataPtr (S.slots.slotPtr 1)).toNat + i :=
          u64_add_ofNat_toNat_noWrap (by omega)
        change t.mem (AccountView.dataPtr (S.slots.slotPtr 1) + UInt64.ofNat i) = _
        rw [hInR _ ⟨by omega, by omega⟩, hAddr, Nat.add_sub_cancel_left]
        have hSome : closedReceiptBytes[i]? = some (closedReceiptBytes[i]'(closedReceiptBytes_length.symm ▸ hi)) :=
          List.getElem?_eq_getElem (closedReceiptBytes_length.symm ▸ hi)
        rw [hSome]
        rfl
    change readChainAcctFromSlot t receipt (S.slots.slotPtr 1) (c.acctOrEmpty receipt).executable =
      ((pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports).apply midDb) receipt
    dsimp only [pvCloseReceiptContract, Contract.apply]
    rw [ite_eq_left rfl, ite_eq_left rfl, hLocLam, UInt64.sub_self]
    unfold readChainAcctFromSlot AccountView.ownerPtr
    rw [hPostOwn, hPostLam]
    change ChainAcct.mk receipt (midDb receipt).owner 0
      (readByteArray t (S.slots.dataPtr 1) (t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat)
      (c.acctOrEmpty receipt).executable = _
    rw [hPostData]
    congr 1
    · exact congrArg ChainAcct.key hEnc1
    · exact (loc.metadata c.acctOrEmpty receipt).2.2.1.symm
  · by_cases hq2 : q = 2
    · subst hq2
      have hOwn40 : (S.slots.slotPtr 2 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 2).toNat + 40 :=
        u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
      have hDL80 : (S.slots.slotPtr 2 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 2).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hPostOwn : readPubkey t (S.slots.slotPtr 2 + ABI.accOwnerOffset) = (midDb owner).owner := by
        have h0 : readPubkey t (S.slots.slotPtr 2 + ABI.accOwnerOffset) =
            readPubkey mid (S.slots.slotPtr 2 + ABI.accOwnerOffset) := by
          refine readPubkey_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
          exact hOut z (by omega) (by omega) (by omega)
        exact h0.trans (congrArg ChainAcct.owner hEnc2)
      have hPostLam : t.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
          (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
        have h0 : t.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
            (SvmState.writeU64 mid (S.slots.slotPtr 2 + ABI.accLamportsOffset)
              ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports)).readU64
              (S.slots.slotPtr 2 + ABI.accLamportsOffset) := by
          refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
          rw [hInOL z ⟨hz1, hz2⟩, hMidOLam, hMidRLam, mem_writeU64_in (by omega) hz1 hz2]
        exact h0.trans (SvmState.readU64_writeU64_same mid (S.slots.slotPtr 2 + ABI.accLamportsOffset) _)
      have hPostDL : t.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) =
          mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) := by
        refine readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_
        exact hOut z (by omega) (by omega) (by omega)
      have hPostData : readByteArray t (S.slots.dataPtr 2)
          (t.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat =
          (midDb owner).data := by
        have h0 : readByteArray t (S.slots.dataPtr 2) (t.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat =
            readByteArray mid (S.slots.dataPtr 2) (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat := by
          rw [hPostDL]
          apply ByteArray.ext
          apply Array.ext
          · exact (readByteArray_size ..).trans (readByteArray_size ..).symm
          · intro i hi1 hi2
            have hi : i < (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat := by
              have hSzA := readByteArray_size t (S.slots.dataPtr 2)
                (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat
              exact hSzA ▸ hi1
            have hL := byteArrayRead_readByteArray t (S.slots.dataPtr 2) _ i hi
            have hR := byteArrayRead_readByteArray mid (S.slots.dataPtr 2) _ i hi
            have hEqL : (readByteArray t (S.slots.dataPtr 2)
                (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat).data[i]'hi1 =
                t.mem (S.slots.dataPtr 2 + UInt64.ofNat i) := by
              have h1 : byteArrayRead (readByteArray t (S.slots.dataPtr 2)
                  (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat) i =
                  (readByteArray t (S.slots.dataPtr 2)
                    (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat).data[i]'hi1 := by
                simp only [byteArrayRead, ByteArray.size, hi1, ↓reduceDIte]
                rfl
              exact h1.symm.trans hL
            have hEqR : (readByteArray mid (S.slots.dataPtr 2)
                (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat).data[i]'hi2 =
                mid.mem (S.slots.dataPtr 2 + UInt64.ofNat i) := by
              have h1 : byteArrayRead (readByteArray mid (S.slots.dataPtr 2)
                  (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat) i =
                  (readByteArray mid (S.slots.dataPtr 2)
                    (mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat).data[i]'hi2 := by
                simp only [byteArrayRead, ByteArray.size, hi2, ↓reduceDIte]
                rfl
              exact h1.symm.trans hR
            rw [hEqL, hEqR]
            have hLi : i < (c.acctOrEmpty owner).data.size := by
              change i < (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat at hi
              rwa [hLenQ] at hi
            have hB2Full : (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size < 2 ^ 64 := hQBound
            have hD2 : (S.slots.dataPtr 2).toNat = (S.slots.slotPtr 2).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            have hAddr : (S.slots.dataPtr 2 + UInt64.ofNat i).toNat = (S.slots.slotPtr 2).toNat + 88 + i := by
              rw [u64_add_ofNat_toNat_noWrap (by omega), hD2]
            exact hOut _ (by omega) (by omega) (by omega)
        exact h0.trans (congrArg ChainAcct.data hEnc2)
      change readChainAcctFromSlot t owner (S.slots.slotPtr 2) (c.acctOrEmpty owner).executable =
        ((pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports).apply midDb) owner
      dsimp only [pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right hNeRO.symm, ite_eq_left rfl, ite_eq_right hNeRO.symm, hLocLam]
      unfold readChainAcctFromSlot AccountView.ownerPtr
      rw [hPostOwn, hPostLam]
      change ChainAcct.mk owner (midDb owner).owner _
        (readByteArray t (S.slots.dataPtr 2) (t.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat)
        (c.acctOrEmpty owner).executable = _
      rw [hPostData]
      congr 1
      · exact congrArg ChainAcct.key hEnc2
      · exact (loc.metadata c.acctOrEmpty owner).2.2.1.symm
    · have hNe1 : key ≠ receipt := canonical_key_ne_of_prefix S hLen hqW nd (by omega) hq1
      have hNe2 : key ≠ owner := canonical_key_ne_of_prefix S hLen hqW nd (by omega) hq2
      rw [hQMemOut hq1 hq2, hEncQ]
      change midDb key = ((pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports).apply midDb) key
      dsimp only [pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right hNe1, ite_eq_right hNe2, ite_eq_right hNe1]

private theorem pvCloseReceipt_enabled_iff {hLen : 11 ≤ wm.length}
    (S : Prefix 11 c wm sg ix pid)
    (en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    (pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) ↔
      (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 := by
  let loc := vaultWithdrawLocal c wm sg ix pid hLen
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hSafe := withdrawVault_safe _ _ _ _ _ _ _ hEv
  have hWrR : metaIsWritable wm receipt = true := hSafe.2.2.2.2.1
  have hOwnR : (c.acctOrEmpty receipt).owner = pid := hSafe.2.2.2.2.2.1
  have hWrO : metaIsWritable wm owner = true := by
    obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    exact hRead.2.2.2.1
  have hSzR : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat := by
    obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, szR, _⟩ := hRead
    dsimp only [Query.inputs, withdrawVaultIndex] at szR
    exact u64_ofNat_size_eq szR (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (S.bounds.2.1 wm[1] (List.getElem_mem (by omega))))
  have hNeRO : receipt ≠ owner := prefix_key_ne S hLen (by omega) (by omega) (by decide)
  have hLocLam := local_lamports_eq en
  constructor
  · intro hEn
    have hFit := hEn.2.2.2.2.2.2
    dsimp only [Contract.apply] at hFit
    rw [ite_eq_right hNeRO.symm, hLocLam] at hFit
    exact hFit
  · intro hFit
    refine ⟨⟨hWrR, (loc.metadata c.acctOrEmpty receipt).2.1.trans hOwnR, ?_⟩,
      hNeRO, hWrR, hWrO, ?_, ?_, ?_⟩
    · rw [Nat.zero_add, closedReceiptBytes_length, (loc.metadata c.acctOrEmpty receipt).2.2.2, hSzR]
      exact Nat.le_refl _
    · dsimp only [Contract.apply]
      rw [ite_eq_left rfl]
      exact (loc.metadata c.acctOrEmpty receipt).2.1.trans hOwnR
    · dsimp only [Contract.apply]
      rw [ite_eq_left rfl, hLocLam]
      exact UInt64.le_refl _
    · dsimp only [Contract.apply]
      rw [ite_eq_right hNeRO.symm, hLocLam]
      exact hFit

theorem pvRequireExitGate_zero {pflData freeCap lockedMm : UInt64} {post : SvmState}
    (hCap : post.readU64 (pflData + PflOff.capital) = freeCap)
    (hLk : post.readU64 (pflData + PflOff.totalLockedMm) = lockedMm)
    (hFit : freeCap.toNat + lockedMm.toNat < 2 ^ 64) :
    pvRequireExitGate pflData 0 post = .ok () post := by
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  change (checkedAdd64 (post.readU64 (pflData + PflOff.capital))
      (post.readU64 (pflData + PflOff.totalLockedMm)) >>= _) post = .ok () post
  rw [hCap, hLk]
  exact (bind_ok (fwd_checkedAdd64 _ _ _ hFit).run).trans (require_succeeds _ _ _ rfl)

private theorem pvCloseReceipt_overflow_err {rSlot oSlot : Ptr} {s : SvmState} {rLam oLam : UInt64}
    (hB1 : rSlot.toNat + 88 + PvRecOff.size.toNat < 2 ^ 64)
    (hB2 : oSlot.toNat + 80 < 2 ^ 64)
    (hDisj : rSlot.toNat + 88 + PvRecOff.size.toNat ≤ oSlot.toNat ∨ oSlot.toNat + 80 ≤ rSlot.toNat)
    (hRLam : s.readU64 (rSlot + ABI.accLamportsOffset) = rLam)
    (hOLam : s.readU64 (oSlot + ABI.accLamportsOffset) = oLam)
    (hOv : ¬ (oLam.toNat + rLam.toNat < 2 ^ 64)) :
    ∃ t2, pvCloseReceipt rSlot oSlot s = .err Err.arithmeticOverflow t2 := by
  have hSz152 : PvRecOff.size.toNat = 152 := rfl
  have hD1 : (AccountView.dataPtr rSlot).toNat = rSlot.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hRL1 : (rSlot + ABI.accLamportsOffset).toNat = rSlot.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hOL2 : (oSlot + ABI.accLamportsOffset).toNat = oSlot.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hNW : (AccountView.dataPtr rSlot).toNat + (0 : UInt64).toNat + (PvRecOff.size >>> 3).toNat * 8 < 2 ^ 64 := by
    change (AccountView.dataPtr rSlot).toNat + 0 + 19 * 8 < 2 ^ 64
    omega
  obtain ⟨t1, hZ, _, hZOut, _, _, _, _⟩ := zeroWords_fwd (AccountView.dataPtr rSlot) 0 (PvRecOff.size >>> 3) s hNW
  have hMag0 : AccountView.dataPtr rSlot + PvRecOff.magic = AccountView.dataPtr rSlot := u64_add_0 _
  let t2 := t1.writeU32 (AccountView.dataPtr rSlot) MAGIC_CLOSED
  have hR2 : t2.readU64 (rSlot + ABI.accLamportsOffset) = rLam := by
    refine (readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_).trans hRLam
    rw [mem_writeU32_eq (by omega), ite_eq_right (by omega)]
    exact hZOut z (by
      change ¬ ((AccountView.dataPtr rSlot).toNat + 0 ≤ z.toNat ∧
        z.toNat < (AccountView.dataPtr rSlot).toNat + 0 + 19 * 8)
      omega)
  have hO2 : t2.readU64 (oSlot + ABI.accLamportsOffset) = oLam := by
    refine (readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ => ?_).trans hOLam
    rw [mem_writeU32_eq (by omega), ite_eq_right (by omega)]
    exact hZOut z (by
      change ¬ ((AccountView.dataPtr rSlot).toNat + 0 ≤ z.toNat ∧
        z.toNat < (AccountView.dataPtr rSlot).toNat + 0 + 19 * 8)
      omega)
  have hChkOv : checkedAdd64 oLam rLam t2 = .err Err.arithmeticOverflow t2 := by
    unfold checkedAdd64
    have hLt : (oLam + rLam).toNat < oLam.toNat := by
      rw [UInt64.toNat_add]
      have h1 := oLam.toNat_lt
      have h2 := rLam.toNat_lt
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hNotGe : ¬ (oLam + rLam ≥ oLam) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      omega
    simp only [SolanaM.require, decide_eq_false hNotGe, Bool.false_eq_true, ↓reduceIte,
      SolanaM.fail, Bind.bind, SolanaM.bind]
  refine ⟨t2, ?_⟩
  unfold pvCloseReceipt
  refine (bind_ok hZ).trans ?_
  refine (bind_ok (show storeU32 (AccountView.dataPtr rSlot) PvRecOff.magic MAGIC_CLOSED t1 = .ok () t2 from by
    show SvmStep.ok () (t1.writeU32 (AccountView.dataPtr rSlot + PvRecOff.magic) MAGIC_CLOSED) = SvmStep.ok () t2
    rw [hMag0])).trans ?_
  refine (bind_ok (show AccountView.lamports rSlot t2 = .ok _ t2 from rfl)).trans ?_
  refine (bind_ok (show AccountView.lamports oSlot t2 = .ok _ t2 from rfl)).trans ?_
  rw [hR2, hO2]
  simp only [Bind.bind, SolanaM.bind, hChkOv]

private theorem pvCloseReceipt_exitGate_zero {p0 p1 p2 p5 : Ptr} {sz0 sz2 : Nat} {d5 : ByteArray}
    {sPre w w1 mid tClose : SvmState} {freeCap lockedMm : UInt64}
    (hLo5 : ACC_MEM_LO.toNat ≤ p5.toNat)
    (hB0 : p0.toNat + 88 + sz0 < 2 ^ 64)
    (hB1 : p1.toNat + 88 + PvRecOff.size.toNat < 2 ^ 64)
    (hB2 : p2.toNat + 88 + sz2 < 2 ^ 64)
    (hB5 : p5.toNat + 88 + PflOff.size.toNat < 2 ^ 64)
    (hDisj05 : p0.toNat + 88 + sz0 ≤ p5.toNat ∨ p5.toNat + 88 + PflOff.size.toNat ≤ p0.toNat)
    (hDisj15 : p1.toNat + 88 + PvRecOff.size.toNat ≤ p5.toNat ∨ p5.toNat + 88 + PflOff.size.toNat ≤ p1.toNat)
    (hDisj25 : p2.toNat + 88 + sz2 ≤ p5.toNat ∨ p5.toNat + 88 + PflOff.size.toNat ≤ p2.toNat)
    (hOut : ∀ x : Ptr,
      ¬ ((AccountView.dataPtr p1).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr p1).toNat + PvRecOff.size.toNat) →
      ¬ ((p2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧ x.toNat < (p2 + ABI.accLamportsOffset).toNat + 8) →
      ¬ ((p1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧ x.toNat < (p1 + ABI.accLamportsOffset).toNat + 8) →
      tClose.mem x = mid.mem x)
    (hTime : MemStackOr sPre w (fun _ => False))
    (fr1 : MemStackOr w w1
      (fun x => (AccountView.dataPtr p0).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr p0).toNat + sz0))
    (fr2 : MemStackOr w1 mid
      (fun x => (AccountView.dataPtr p1).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr p1).toNat + PvRecOff.size.toNat))
    (hRd5 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      sPre.readU64 (AccountView.dataPtr p5 + off) = byteArrayReadU64 d5 off.toNat)
    (hFreeCap : byteArrayReadU64 d5 PflOff.capital.toNat = freeCap)
    (hLockedMm : byteArrayReadU64 d5 PflOff.totalLockedMm.toNat = lockedMm)
    (hCapFit : freeCap.toNat + lockedMm.toNat < 2 ^ 64) :
    pvRequireExitGate (AccountView.dataPtr p5) 0 tClose = .ok () tClose := by
  have hD0 : (AccountView.dataPtr p0).toNat = p0.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (AccountView.dataPtr p1).toNat = p1.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (AccountView.dataPtr p5).toNat = p5.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hRL1 : (p1 + ABI.accLamportsOffset).toNat = p1.toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hOL2 : (p2 + ABI.accLamportsOffset).toNat = p2.toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hPflMem (z : Ptr) (hz1 : (AccountView.dataPtr p5).toNat ≤ z.toNat)
      (hz2 : z.toNat < (AccountView.dataPtr p5).toNat + PflOff.size.toNat) :
      tClose.mem z = sPre.mem z := by
    have hLoZ : ACC_MEM_LO.toNat ≤ z.toNat := by omega
    have hOutZ : tClose.mem z = mid.mem z := hOut z (by omega) (by omega) (by omega)
    have hMidZ : mid.mem z = sPre.mem z :=
      (memStackOr_eq fr2 hLoZ (by omega)).trans
        ((memStackOr_eq fr1 hLoZ (by omega)).trans (memStackOr_eq hTime hLoZ id))
    exact hOutZ.trans hMidZ
  have hWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      tClose.readU64 (AccountView.dataPtr p5 + off) = byteArrayReadU64 d5 off.toNat := by
    have ha : (AccountView.dataPtr p5 + off).toNat = (AccountView.dataPtr p5).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_mem_agree (by omega) fun z ⟨hz1, hz2⟩ =>
      hPflMem z (by omega) (by omega)).trans (hRd5 off ho)
  exact pvRequireExitGate_zero ((hWord PflOff.capital (by decide)).trans hFreeCap)
    ((hWord PflOff.totalLockedMm (by decide)).trans hLockedMm) hCapFit

/-- Validated partial zero-payout `WithdrawVault` (`CpiUpdate2.verify_local`, `#242`, `#246`):
    covers any partial burn (`newRecSh ≠ 0`) whose capped payout is zero (`payout = 0`), discharging
    `withdrawClock` strictly from pre-state `VaultClockReady` with zero execution witnesses. -/
theorem withdrawVault_zero_verified
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (clkReady : VaultClockReady c wm m hLenM)
    {sp : UInt64} (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
      c.slot).Validates (fun _ _ => False) ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  by_cases en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · obtain ⟨_, hTime⟩ := withdrawClock_of_ready_plain S hLenM en clkReady room align
    exact withdrawVault_zero_verified_of_time (prefix11 S) hLen tag hTime partialZero
  · have hSelf : swapCpi (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs (vEntry S sp) = vEntry S sp :=
      swapCpi_self (vEntry S sp)
    exact hSelf ▸ withdrawVault_disabled_validates S hLenM tag sp
      (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs en en

/-- Chain-level refinement for partial zero-payout `WithdrawVault` (`burn < receipt.shares`,
    `payout = 0`), discharging `withdrawClock` strictly from pre-state `VaultClockReady`. -/
theorem withdrawVault_zero_refines
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (clkReady : VaultClockReady c wm m hLenM)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
      c.slot).Outcome (fun _ _ => False) ⟨pid, wm, sg⟩ c
      (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid PercolatorVault.dispatch wm sg ix).accts :=
  Contract.refines (prog := PercolatorVault.dispatch) (ix := ix)
    (withdrawVault_zero_verified S hLenM tag clkReady (sp := STACK_MEM_HI) (by decide) (by decide) partialZero)

/-- Certified-ELF lift for partial zero-payout `WithdrawVault` (`burn < receipt.shares`,
    `payout = 0`), discharging `withdrawClock` strictly from pre-state `VaultClockReady`. -/
theorem withdrawVault_zero_checked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (clkReady : VaultClockReady c wm m hLenM)
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (serializeTxSp c wm sg ix pid sp)) :
    Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot)
      (fun _ _ => False) ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid PercolatorVault.dispatch wm sg ix).accts := by
  have checked : Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot)
      (fun _ _ => False) ⟨pid, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact withdrawVault_zero_verified S hLenM tag clkReady room align partialZero
  exact ⟨checked, fun _ halt => checked.agrees (withdrawVault_zero_refines S hLenM tag clkReady partialZero) halt⟩

private theorem withdrawVault_full_zero_validates_of_time
    (S : Prefix 11 c wm sg ix pid) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    {sp : UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (fullZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh = 0 ∧ res.payout = 0) :
    (vaultWithdrawFullZero c wm sg ix pid hLen).Validates (fun _ _ => False)
      ⟨pid, wm, sg⟩ c (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let act := withdrawAction (UInt64.ofNat wm.length)
  let args := Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  rw [withdrawVault_route S hLen tag sp]
  cases eq : act.eval args c.slot with
  | error e =>
    have hDis : ¬ (vaultWithdrawFullZero c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty :=
      fun hEn => by
        obtain ⟨r, hr⟩ := (Query.CpiUpdate2.localModel_enabled act (withdrawVault_safe _)
          (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp hEn.1
        rw [eq] at hr
        cases hr
    obtain ⟨t, hErr⟩ := act.run_error (withdrawVault_bounded _) (x := args)
      (p := Query.slotCursor S.slots (withdrawVaultIndex hLen)) S.slots.ixSlice_len_toNat
      (Query.decodeSlots (t := vEntry S sp) S.slots (withdrawVaultIndex hLen)
        (withdrawVault_required S (Nat.le_refl 11) hLen) (fun _ _ => rfl)) time.run eq
    rw [hErr]
    exact .err hDis
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hFull0, hPay0⟩ := fullZero v res fs₁ fs₂ eq
    obtain ⟨hRunMid, hMidEnc⟩ := act.run_to_mid (withdrawVault_safe _) (withdrawVault_bounded _)
      S.slots (withdrawVaultIndex hLen) (withdrawVault_required S (Nat.le_refl 11) hLen) sp c.slot time eq
    have hEnLoc : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty :=
      (Query.CpiUpdate2.localModel_enabled act (withdrawVault_safe _)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr ⟨_, eq⟩
    obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp eq
    have hCapFit : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64 := by
      dsimp only [act, withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
      simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
      obtain ⟨_, _, _, _, _, _, _, _, hAdd, _⟩ := hComp
      by_cases hLt : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64
      · exact hLt
      · dsimp only [Query.Scalar.add] at hAdd
        rw [ite_eq_right hLt] at hAdd
        cases hAdd
    have hNd (j : Nat) (hj : j < 11) : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸
        Nat.lt_of_lt_of_le hj hLen)).isDup = false :=
      of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ hj)
    have hWrR : metaIsWritable wm receipt = true := (withdrawVault_safe _ _ _ _ _ _ _ eq).2.2.2.2.1
    dsimp only [act] at hRead
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    obtain ⟨_, _, _, hWrO, _, _, _, _, _, _, _, szR, _, _, _, _, _, szF, _, hReadEq⟩ := hRead
    dsimp only [args, Query.inputs, withdrawVaultIndex] at szR szF
    have hSzR : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat :=
      u64_ofNat_size_eq szR (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (S.bounds.2.1 wm[1] (List.getElem_mem (by omega))))
    have hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat :=
      u64_ofNat_size_eq szF (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (S.bounds.2.1 wm[5] (List.getElem_mem (by omega))))
    have hFreeCap : byteArrayReadU64 (c.acctOrEmpty (wm[5]'(by omega)).key).data PflOff.capital.toNat = v.freeCap :=
      congrArg WithdrawRead.freeCap hReadEq
    have hLockedMm :
        byteArrayReadU64 (c.acctOrEmpty (wm[5]'(by omega)).key).data PflOff.totalLockedMm.toNat = v.lockedMm :=
      congrArg WithdrawRead.lockedMm hReadEq
    have hLocLam := local_lamports_eq hEnLoc
    let mid := act.midState S.slots (withdrawVaultIndex hLen) w fs₁ fs₂
    obtain ⟨hMidRLam, hMidOLam, hB1, hB2, hDisj12⟩ :=
      mid_close_geom S (Nat.le_refl 11) hLen hMidEnc hLocLam hWrR hWrO hSzR
    have hInfo0 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 0) (by omega) (hNd 0 (by omega))
    have hInfo5 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 5) (by omega) (hNd 5 (by omega))
    have hSz152 : PvRecOff.size.toNat = 152 := rfl
    have hB0 : (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty (wm[0]'(by omega)).key).data.size < 2 ^ 64 := by
      have := hInfo0.2.1
      change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty wm[0].key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at this
      omega
    have hB5 : (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat < 2 ^ 64 := by
      have := hInfo5.2.1
      change (S.slots.slotPtr 5).toNat + 88 + (c.acctOrEmpty wm[5].key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at this
      rw [hSzP] at this
      omega
    have hDisj15 : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ≤ (S.slots.slotPtr 5).toNat ∨
        (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat ≤ (S.slots.slotPtr 1).toNat := by
      have hSz1 : (c.acctOrEmpty wm[1].key).data.size = PvRecOff.size.toNat := hSzR
      simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hSz1, hSzP] using
        slot_disj_of_nonDup S (a := 1) (b := 5) (by omega) (by omega) (by decide) (hNd 1 (by omega)) (hNd 5 (by omega))
    have hDisj25 : (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty owner).data.size ≤ (S.slots.slotPtr 5).toNat ∨
        (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat ≤ (S.slots.slotPtr 2).toNat := by
      simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hSzP] using
        slot_disj_of_nonDup S (a := 2) (b := 5) (by omega) (by omega) (by decide) (hNd 2 (by omega)) (hNd 5 (by omega))
    have hDisj05 : (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty (wm[0]'(by omega)).key).data.size ≤
          (S.slots.slotPtr 5).toNat ∨
        (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat ≤ (S.slots.slotPtr 0).toNat := by
      simpa only [TxSlotBundle.slotPtr, TxSlotBundle.specs, hSzP] using
        slot_disj_of_nonDup S (a := 0) (b := 5) (by omega) (by omega) (by decide) (hNd 0 (by omega)) (hNd 5 (by omega))
    have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD5 : (AccountView.dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hRL1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hOL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hAfterEq : act.after v c.slot res (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid =
        (pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) >>= fun _ =>
          pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) 0) mid := by
      dsimp only [act, withdrawAction, withdrawAfter, Query.slotCursor, withdrawVaultIndex]
      rw [hFull0, hPay0]
      simp only [beq_self_eq_true, show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte]
    rw [hRunMid, hAfterEq]
    by_cases hLamFit : (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64
    · obtain ⟨tClose, hClose, _, _, _, hOut, _, _, _, _⟩ :=
        pvCloseReceipt_fwd (rSlot := S.slots.slotPtr 1) (oSlot := S.slots.slotPtr 2) (s := mid)
          hB1 (by omega) (by
            rcases hDisj12 with h | h
            · exact .inl h
            · exact .inr (by omega))
          (by
            rw [hMidOLam, hMidRLam]
            exact hLamFit)
      have hCloseEnc := pvCloseReceipt_encodes S (Nat.le_refl 11) hLen hEnLoc hMidEnc hLamFit hClose
      obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := withdrawVault_safe (UInt64.ofNat wm.length) args c.slot v res fs₁ fs₂ eq
      have fr1 := (writeWords_frame (base := S.slots.dataPtr 0)
        (sz := (S.slots.acct ⟨0, by omega⟩).data.size) (t := w) (by
          change (AccountView.dataPtr (S.slots.slotPtr 0)).toNat + (c.acctOrEmpty wm[0].key).data.size < 2 ^ 64
          omega) hFit₁).2
      have fr2 := (writeWords_frame (base := S.slots.dataPtr 1)
        (sz := (S.slots.acct ⟨1, by omega⟩).data.size)
        (t := Contract.writeWords (S.slots.dataPtr 0) w fs₁) (by
          change (AccountView.dataPtr (S.slots.slotPtr 1)).toNat + (c.acctOrEmpty receipt).data.size < 2 ^ 64
          rw [hSzR]
          omega) hFit₂).2
      have hMidEqW : Contract.writeWords (S.slots.dataPtr 1)
          (Contract.writeWords (S.slots.dataPtr 0) w fs₁) fs₂ = mid := rfl
      have hFr2' : MemStackOr (Contract.writeWords (AccountView.dataPtr (S.slots.slotPtr 0)) w fs₁) mid
          (fun x => (AccountView.dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.dataPtr (S.slots.slotPtr 1)).toNat + PvRecOff.size.toNat) := by
        have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat := hSzR
        rw [← hMidEqW]
        simpa only [TxSlotBundle.dataPtr, hSz1] using fr2
      have hFacts5 := S.facts 5 (by omega) (by decide)
      have hGate : pvRequireExitGate (S.slots.dataPtr 5) 0 tClose = .ok () tClose :=
        pvCloseReceipt_exitGate_zero hInfo5.1 hB0 hB1 hB2 hB5 hDisj05 hDisj15 hDisj25
          hOut time.mem fr1 hFr2' (fun off ho => hFacts5.readU64 off (hSzP.symm ▸ ho))
          hFreeCap hLockedMm hCapFit
      have hRunOk : (pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) >>= fun _ =>
          pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) 0) mid = .ok () tClose :=
        (bind_ok hClose).trans hGate
      rw [hRunOk]
      exact .ok ⟨hEnLoc, (pvCloseReceipt_enabled_iff S hEnLoc).mpr hLamFit⟩ hCloseEnc
    · have hNotEn :
          ¬ (vaultWithdrawFullZero c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty :=
        fun hEn => hLamFit ((pvCloseReceipt_enabled_iff S hEn.1).mp hEn.2)
      obtain ⟨t2, hCloseErr⟩ := pvCloseReceipt_overflow_err hB1 (by omega)
        (by
          rcases hDisj12 with h | h
          · exact .inl h
          · exact .inr (by omega))
        hMidRLam hMidOLam hLamFit
      have hStepErr : (pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) >>= fun _ =>
          pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) 0) mid = .err Err.arithmeticOverflow t2 := by
        dsimp only [Bind.bind, SolanaM.bind, mid]
        rw [hCloseErr]
      rw [hStepErr]
      exact .err hNotEn

/-- Settlement conclusion for full-burn zero-payout `WithdrawVault` (`burn = receipt.shares`,
    `payout = 0`, Issue #242): vault debits, receipt closed & reaped (`c'.accts receipt = none`),
    full rent lamports refunded to `owner` (exact `Nat` & `UInt64`), `LedgerFunds`, and
    `Contract.Protects` for every foreign program. -/
def WithdrawFullZeroSettled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Prop :=
  let c' := executeChainTxn c pid PercolatorVault.dispatch wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wm sg ix pid)) = true ∧
  c'.accts = (vaultWithdrawFullZero c wm sg ix pid hLen).commit ⟨pid, wm, sg⟩ c ∧
  (vaultOf c' vault).totalShares = (vaultOf c vault).totalShares - ixReq ix ∧
  (vaultOf c' vault).totalPending = (vaultOf c vault).totalPending -
    (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
  c'.accts receipt = none ∧
  (c'.acctOrEmpty receipt).lamports = 0 ∧
  (c'.acctOrEmpty receipt).data = ByteArray.empty ∧
  (c'.acctOrEmpty owner).lamports = (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ∧
  (c'.acctOrEmpty owner).lamports.toNat =
    (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat ∧
  LedgerFunds c' ∧
  (∀ foreignOwner, pid ≠ foreignOwner → Contract.Protects foreignOwner c c'.accts)

/-- Validated full-burn zero-payout `WithdrawVault` (`burn = receipt.shares`, `payout = 0`,
    Issues #242, #246): closes `receipt` (`MAGIC_CLOSED` + zeroed data + full lamport refund to
    `owner`), passes `pvRequireExitGate`, and realizes `vaultWithdrawFullZero` strictly from
    pre-state `VaultClockReady` with zero execution witnesses. -/
theorem withdrawVault_full_zero_validates
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (clkReady : VaultClockReady c wm m hLenM)
    {sp : UInt64} (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (fullZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh = 0 ∧ res.payout = 0) :
    (vaultWithdrawFullZero c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Validates
      (fun _ _ => False) ⟨pid, wm, sg⟩ c (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  by_cases en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · obtain ⟨_, hTime⟩ := withdrawClock_of_ready_plain S hLenM en clkReady room align
    exact withdrawVault_full_zero_validates_of_time (prefix11 S) hLen tag hTime fullZero
  · have hSelf : swapCpi (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs (vEntry S sp) = vEntry S sp :=
      swapCpi_self (vEntry S sp)
    exact hSelf ▸ withdrawVault_disabled_validates
      (a := vaultWithdrawFullZero c wm sg ix pid hLen) (pda := fun _ _ => False) S hLenM tag sp
      (vEntry S sp).cpiHandler (vEntry S sp).linkedCalleeProgs en fun h => en h.1

/-- Full-burn zero-payout settlement theorem (`burn = receipt.shares`, `payout = 0`, Issues #242,
    #246): strictly from pre-state `VaultClockReady` (zero execution witnesses),
    `PercolatorVault.dispatch` succeeds, debits vault `totalShares`/`totalPending`, closes and reaps
    `receipt`, refunds all `receipt` lamports to `owner` without overflow, preserves `LedgerFunds`,
    and protects every third-party program. -/
theorem withdrawVault_full_zero_settled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hPay0 : vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix = 0)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (funded : LedgerFunds c)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawFullZeroSettled c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let c' := executeChainTxn c pid PercolatorVault.dispatch wm sg ix
  have hFullZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh = 0 ∧ res.payout = 0 := by
    intro v res fs₁ fs₂ hEv
    have hQ := eval_query_facts S hLenM hEv
    exact ⟨by rw [hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFull, UInt64.sub_self],
      hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPay0⟩
  have hVal := withdrawVault_full_zero_validates S hLenM tag clkReady (sp := STACK_MEM_HI) (by decide) (by decide)
    hFullZero
  have hRef := Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) hVal
  have hEnFull : (vaultWithdrawFullZero c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    ⟨en, (pvCloseReceipt_enabled_iff (prefix11 S) en).mpr hLamFit⟩
  have hSucc : Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wm sg ix pid)) = true :=
    hRef.1.mpr hEnFull
  have hAccts : c'.accts = (vaultWithdrawFullZero c wm sg ix pid hLen).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  obtain ⟨hLocLam, hWrV, hWrR, hSzV, _, _, _, hVSh, hVPend, _, _, _, _⟩ := local_burns_apply S hLenM en
  have hWrO : metaIsWritable wm owner = true := hEnFull.2.2.2.2.1
  have hNeVR : vault ≠ receipt := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hNeVO : vault ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hNeRO : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hApplyV : (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty vault =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault := by
    dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
    rw [ite_eq_right hNeVR, ite_eq_right hNeVO, ite_eq_right hNeVR]
  have hApplyR : ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty receipt).lamports = 0 := by
    dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
    rw [ite_eq_left rfl, ite_eq_left rfl, hLocLam, UInt64.sub_self]
  have hApplyO : ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
    dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
    rw [ite_eq_right hNeRO.symm, ite_eq_left rfl, ite_eq_right hNeRO.symm, hLocLam]
  have hVLive : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzV]
    decide)
  have hVaultPost : c'.acctOrEmpty vault = (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault := by
    have hCommitV : c'.accts vault =
        some ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault) := by
      rw [hAccts]
      dsimp only [Contract.commit]
      rw [hWrV, ite_eq_left rfl, hApplyV, hLocLam, beq_false_of_ne hVLive]
      rfl
    unfold Chain.acctOrEmpty
    rw [hCommitV]
    rfl
  have hRecNone : c'.accts receipt = none := by
    rw [hAccts]
    dsimp only [Contract.commit]
    rw [hWrR, ite_eq_left rfl, hApplyR, beq_self_eq_true]
    rfl
  have hOwnPost : (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
    have hCommitO : c'.accts owner =
        if ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty owner).lamports == 0 then none
        else some ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty owner) := by
      rw [hAccts]
      dsimp only [Contract.commit]
      rw [hWrO, ite_eq_left rfl]
    unfold Chain.acctOrEmpty
    rw [hCommitO, hApplyO]
    by_cases h0 : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports = 0
    · rw [h0, beq_self_eq_true, ite_eq_left rfl]
      exact h0.symm
    · rw [beq_false_of_ne h0, ite_eq_right (by decide)]
      exact hApplyO
  have hForeign (f : Pubkey) (hf : pid ≠ f) : (vaultWithdrawFullZero c wm sg ix pid hLen).Foreign f pid :=
    ⟨Query.CpiUpdate2.localModel_foreign _ _ _ hf, ⟨hf, hf⟩⟩
  refine ⟨hSucc, hAccts,
    by
      change byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalShares.toNat = _
      rw [hVaultPost]
      exact hVSh,
    by
      change byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalPendingShares.toNat = _
      rw [hVaultPost]
      exact hVPend,
    hRecNone,
    by
      unfold Chain.acctOrEmpty
      rw [hRecNone],
    by
      unfold Chain.acctOrEmpty
      rw [hRecNone],
    hOwnPost,
    hOwnPost ▸ u64_add_toNat_noWrap hLamFit,
    Contract.Outcome.ledger_of_splSafe hRef (.foreign (hForeign splTokenProgId hPidTok)) funded,
    fun f hf => Contract.Outcome.protects_tree hRef (hForeign f hf) funded⟩

/-- Certified-ELF lift for full-burn zero-payout `WithdrawVault` (`burn = receipt.shares`,
    `payout = 0`, Issues #242, #246), discharging `withdrawClock` strictly from pre-state
    `VaultClockReady` with zero execution witnesses. -/
theorem withdrawVault_full_zero_checked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (clkReady : VaultClockReady c wm m hLenM)
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (fullZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
        c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh = 0 ∧ res.payout = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (serializeTxSp c wm sg ix pid sp)) :
    Contract.CheckedResult art inp
      (vaultWithdrawFullZero c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
      (fun _ _ => False) ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid PercolatorVault.dispatch wm sg ix).accts := by
  have checked : Contract.CheckedResult art inp
      (vaultWithdrawFullZero c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
      (fun _ _ => False) ⟨pid, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact withdrawVault_full_zero_validates S hLenM tag clkReady room align fullZero
  exact ⟨checked, fun _ halt => checked.agrees
    (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix)
      (withdrawVault_full_zero_validates S hLenM tag clkReady (sp := STACK_MEM_HI) (by decide) (by decide)
        fullZero)) halt⟩

/-! #### Full-Burn Positive-Payout (`burn = receipt.shares`, `0 < payout`, Issue #242) -/

def closeChain (c : Chain) (receipt owner : Pubkey) : Chain :=
  { c with
    accts := fun k =>
      if k = receipt then some { c.acctOrEmpty receipt with lamports := 0 }
      else if k = owner then
        some { c.acctOrEmpty owner with lamports := (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports }
      else c.accts k
    keysConsistent := fun k a ha => by
      have hKey (x : Pubkey) : (c.acctOrEmpty x).key = x := by
        unfold Chain.acctOrEmpty
        cases h : c.accts x with
        | none => rfl
        | some acc => exact c.keysConsistent x acc h
      by_cases h1 : k = receipt
      · subst h1
        rw [ite_eq_left rfl] at ha
        cases ha
        exact hKey k
      · rw [ite_eq_right h1] at ha
        by_cases h2 : k = owner
        · subst h2
          rw [ite_eq_left rfl] at ha
          cases ha
          exact hKey k
        · rw [ite_eq_right h2] at ha
          exact c.keysConsistent k a ha }

theorem closeChain_acctOrEmpty {c : Chain} {receipt owner : Pubkey} (_hNe : receipt ≠ owner) (k : Pubkey) :
    (closeChain c receipt owner).acctOrEmpty k =
      if k = receipt then { c.acctOrEmpty receipt with lamports := 0 }
      else if k = owner then
        { c.acctOrEmpty owner with lamports := (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports }
      else c.acctOrEmpty k := by
  by_cases h1 : k = receipt
  · rw [ite_eq_left h1]
    change (match (closeChain c receipt owner).accts k with | some a => a | none => _) = _
    dsimp only [closeChain]
    rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : k = owner
    · rw [ite_eq_left h2]
      change (match (closeChain c receipt owner).accts k with | some a => a | none => _) = _
      dsimp only [closeChain]
      rw [ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h2]
      change (match (closeChain c receipt owner).accts k with | some a => a | none => _) = _
      dsimp only [closeChain]
      rw [ite_eq_right h1, ite_eq_right h2]
      rfl

theorem closeChain_meta {c : Chain} {receipt owner : Pubkey} (hNe : receipt ≠ owner) (k : Pubkey) :
    ((closeChain c receipt owner).acctOrEmpty k).key = (c.acctOrEmpty k).key ∧
    ((closeChain c receipt owner).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((closeChain c receipt owner).acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
    ((closeChain c receipt owner).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  rw [closeChain_acctOrEmpty hNe k]
  by_cases h1 : k = receipt
  · subst h1
    rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : k = owner
    · subst h2
      rw [ite_eq_left rfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h2]
      exact ⟨rfl, rfl, rfl, rfl⟩

def SameSpecLayout (a b : SerializedAccSpec) : Prop :=
  a.isDup = b.isDup ∧ a.dupIdx = b.dupIdx ∧ a.isSigner = b.isSigner ∧ a.isWritable = b.isWritable ∧
  a.isExecutable = b.isExecutable ∧ a.key = b.key ∧ a.owner = b.owner ∧ a.dataLen = b.dataLen

inductive SameSpecList : List SerializedAccSpec → List SerializedAccSpec → Prop
  | nil : SameSpecList [] []
  | cons : ∀ {a b : SerializedAccSpec} {xs ys : List SerializedAccSpec},
      SameSpecLayout a b → SameSpecList xs ys → SameSpecList (a :: xs) (b :: ys)

theorem SameSpecList.length_eq {xs ys : List SerializedAccSpec} (h : SameSpecList xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem SameSpecList.getElem {xs ys : List SerializedAccSpec} (h : SameSpecList xs ys)
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    SameSpecLayout (xs[i]'hx) (ys[i]'hy) := by
  induction h generalizing i with
  | nil => exact absurd hx (Nat.not_lt_zero i)
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem sameSpecLayout_stride {a b : SerializedAccSpec} (h : SameSpecLayout a b) :
    a.stride = b.stride := by
  unfold SerializedAccSpec.stride
  rw [h.1, h.2.2.2.2.2.2.2]

private theorem closeChain_specs_aux_rel {c : Chain} {receipt owner : Pubkey} (hNe : receipt ≠ owner)
    (allMetas : List TxAccMeta) (sg : List Pubkey) (seenRev : List Pubkey) (ms : List TxAccMeta) :
    SameSpecList
      (txAccSpecsAux (closeChain c receipt owner) allMetas sg seenRev ms)
      (txAccSpecsAux c allMetas sg seenRev ms) := by
  induction ms generalizing seenRev with
  | nil => exact .nil
  | cons m rest ih =>
    refine .cons ?_ (ih (m.key :: seenRev))
    dsimp only [txAccSpecsAux]
    cases findKeyIdx m.key seenRev.reverse with
    | some j => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      have hm := closeChain_meta (c := c) hNe m.key
      exact ⟨rfl, rfl, rfl, rfl, congrArg (fun b => if b then (1 : UInt8) else 0) hm.2.2.2,
        rfl, hm.2.1, congrArg (fun d : ByteArray => UInt64.ofNat d.size) hm.2.2.1⟩

theorem closeChain_specs_rel {c : Chain} {receipt owner : Pubkey} (hNe : receipt ≠ owner)
    (wm : List TxAccMeta) (sg : List Pubkey) :
    SameSpecList (txAccSpecs (closeChain c receipt owner) wm sg) (txAccSpecs c wm sg) :=
  closeChain_specs_aux_rel hNe wm sg [] wm

private theorem accOffsetNat_eq_of_rel {xs ys : List SerializedAccSpec}
    (h : SameSpecList xs ys) (k : Nat) :
    accOffsetNat xs k = accOffsetNat ys k := by
  induction h generalizing k with
  | nil => rfl
  | cons hab _ ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [accOffsetNat, sameSpecLayout_stride hab, ih k']

private theorem totalAccsBytes_eq_of_rel {xs ys : List SerializedAccSpec}
    (h : SameSpecList xs ys) :
    totalAccsBytes xs = totalAccsBytes ys := by
  unfold totalAccsBytes
  rw [h.length_eq, accOffsetNat_eq_of_rel h]

theorem accPtr_eq_of_rel {xs ys : List SerializedAccSpec}
    (h : SameSpecList xs ys) (base : Ptr) (k : Nat) :
    accPtr base xs k = accPtr base ys k := by
  unfold accPtr
  rw [accOffsetNat_eq_of_rel h k]

private theorem origDataLens_eq_of_rel {xs ys : List SerializedAccSpec}
    (h : SameSpecList xs ys) (base : Ptr) :
    origDataLensOfSpecs base xs = origDataLensOfSpecs base ys := by
  funext p
  unfold origDataLensOfSpecs
  have hLen : xs.length = ys.length := h.length_eq
  rw [hLen]
  have hFind : (List.range ys.length).find? (fun i => p == accPtr base xs i) =
      (List.range ys.length).find? (fun i => p == accPtr base ys i) := by
    congr 1
    funext i
    rw [accPtr_eq_of_rel h base i]
  rw [hFind]
  cases hIdx : (List.range ys.length).find? (fun i => p == accPtr base ys i) with
  | none => rfl
  | some i =>
    dsimp only [Option.bind]
    by_cases hi : i < ys.length
    · have hiX : i < xs.length := hLen.symm ▸ hi
      rw [List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hi]
      dsimp only
      have hRel := h.getElem i hiX hi
      rw [hRel.1, hRel.2.2.2.2.2.2.2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem closePrefix (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) :
    Prefix (11 + m) (closeChain c (wm[1]'(by omega)).key (wm[2]'(by omega)).key) wm sg ix pid := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hRel := closeChain_specs_rel (c := c) hNe wm sg
  refine ⟨⟨S.bounds.1, fun m' hm' => ?_, ?_⟩, S.unique⟩
  · have hm := closeChain_meta (c := c) hNe m'.key
    rw [hm.2.2.1]
    exact S.bounds.2.1 m' hm'
  · rw [totalAccsBytes_eq_of_rel hRel]
    exact S.bounds.2.2

theorem closeChain_cfgEq (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) (sp : UInt64) :
    CfgEq (swapCpi runtime linked (vEntry (closePrefix S hLenM) sp))
      (swapCpi runtime linked (vEntry S sp)) := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hRel := closeChain_specs_rel (c := c) hNe wm sg
  dsimp only [CfgEq, swapCpi, vEntry, TxSlotBundle.sPre, serializeTx]
  refine ⟨rfl, ?_, rfl, (origDataLens_eq_of_rel hRel ACC_MEM_LO).symm, rfl, rfl⟩
  congr 1
  funext p
  have hLen := hRel.length_eq
  rw [hLen]
  have hFind : (List.range (txAccSpecs c wm sg).length).find?
        (fun i => p == accPtr ACC_MEM_LO (txAccSpecs (closeChain c receipt owner) wm sg) i + ABI.accLamportsOffset) =
      (List.range (txAccSpecs c wm sg).length).find?
        (fun i => p == accPtr ACC_MEM_LO (txAccSpecs c wm sg) i + ABI.accLamportsOffset) := by
    congr 1
    funext i
    rw [accPtr_eq_of_rel hRel ACC_MEM_LO i]
  rw [hFind]
  cases (List.range (txAccSpecs c wm sg).length).find?
      (fun i => p == accPtr ACC_MEM_LO (txAccSpecs c wm sg) i + ABI.accLamportsOffset) with
  | none => rfl
  | some i =>
    dsimp only [Option.bind]
    by_cases hi : i < (txAccSpecs c wm sg).length
    · have hiX : i < (txAccSpecs (closeChain c receipt owner) wm sg).length := hLen.symm ▸ hi
      rw [List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hi]
      dsimp only
      have hEq := hRel.getElem i hiX hi
      rw [hEq.1, hEq.2.2.1, hEq.2.2.2.1]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
        rw [hLen]
        omega)]

theorem readU64_eq_bytes {s : SvmState} {p : Ptr} {v : UInt64}
    (_hFit : p.toNat + 8 < 2 ^ 64) (hEq : s.readU64 p = v) (k : Nat) (hk : k < 8) :
    s.mem (p + UInt64.ofNat k) = u64Byte v k := by
  subst hEq
  unfold SvmState.readU64 SvmState.readU32 u64Byte
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => by
      have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
          UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
          UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
        simp [u64_add_assoc])

private theorem slotByte_eq_of_sameSpecLayout {a b : SerializedAccSpec} {d : ByteArray} {r : Nat}
    (h : SameSpecLayout a b) (hLam : b.isDup = false → 72 ≤ r → r < 80 → a.lamports = b.lamports) :
    slotByte a d r = slotByte b d r := by
  unfold slotByte
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  cases hd : b.isDup with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iterate 7 refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun h80 => ?_) (fun _ => rfl)
    rw [hLam hd (by omega) h80]

private theorem coreCollatContract_enabled_of_eq {dex pfl mint dexVault dest : Pubkey}
    {db₁ db₂ : HandlerContract.AccountDb} {amt : UInt64} {pda : Pubkey → Pubkey → Prop} {sc : Scope}
    (hD : db₂ dex = db₁ dex) (hP : db₂ pfl = db₁ pfl)
    (hV : db₂ dexVault = db₁ dexVault) (hDst : db₂ dest = db₁ dest)
    (h : (coreCollatContract dex pfl mint dexVault dest db₁ amt).Enabled pda sc db₁) :
    (coreCollatContract dex pfl mint dexVault dest db₂ amt).Enabled pda sc db₂ := by
  have hOwn (a : Contract) (db : HandlerContract.AccountDb) (k : Pubkey) :
      (a.apply db k).owner = (db k).owner := (Contract.metadata a db k).2.1
  have hSz (a : Contract) (db : HandlerContract.AccountDb) (k : Pubkey) :
      (a.apply db k).data.size = (db k).data.size := (Contract.metadata a db k).2.2.2
  dsimp only [coreCollatContract, Contract.words, Contract.Enabled, Contract.splTransfer] at h ⊢
  simp only [hOwn, hSz, hD, hP, hV, hDst] at h ⊢
  exact h

private theorem apply_store_lamports (k : Pubkey) (i : Nat) (bs : List UInt8)
    (db : HandlerContract.AccountDb) (x : Pubkey) :
    ((Contract.store k i bs).apply db x).lamports = (db x).lamports := by
  dsimp only [Contract.apply]
  by_cases h : x = k
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

private theorem coreCollatContract_apply_lamports (dex pfl mint dexVault dest : Pubkey)
    (db pre : HandlerContract.AccountDb) (amt : UInt64) (x : Pubkey) :
    ((coreCollatContract dex pfl mint dexVault dest db amt).apply pre x).lamports = (pre x).lamports := by
  have hReq (b : Bool) (d : HandlerContract.AccountDb) : (Contract.require b).apply d = d := rfl
  dsimp only [coreCollatContract, Contract.words, Contract.splTransfer]
  change ((Contract.store dest _ _).apply
    ((Contract.store dexVault _ _).apply
      ((Contract.require _).apply
        ((Contract.store pfl _ _).apply
          ((Contract.store dex _ _).apply
            ((Contract.store dex _ _).apply pre))))) x).lamports = (pre x).lamports
  rw [apply_store_lamports, apply_store_lamports, hReq,
    apply_store_lamports, apply_store_lamports, apply_store_lamports]

private theorem readAccsMem_eq_of_rel {c c' : Chain}
    (hData : ∀ k : Pubkey, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    {ms : List TxAccMeta} {xs ys : List SerializedAccSpec}
    (hRel : SameSpecList xs ys) (hLen : ms.length = ys.length) (rel : Nat)
    (hLam : ∀ i (hx : i < xs.length) (hy : i < ys.length),
      (ys[i]'hy).isDup = false →
      accOffsetNat ys i + 72 ≤ rel → rel < accOffsetNat ys i + 80 →
      (xs[i]'hx).lamports = (ys[i]'hy).lamports) :
    readAccsMem c' rel (ms.zip xs) = readAccsMem c rel (ms.zip ys) := by
  induction hRel generalizing ms rel with
  | nil =>
    cases ms with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons hHead hTail ih =>
    cases ms with
    | nil => simp at hLen
    | cons m rest =>
      rename_i a b xs' ys'
      dsimp only [List.zip_cons_cons, readAccsMem]
      rw [sameSpecLayout_stride hHead]
      by_cases hLt : rel < b.stride.toNat
      · rw [ite_eq_left hLt, ite_eq_left hLt, hData m.key]
        exact slotByte_eq_of_sameSpecLayout hHead fun hDup h72 h80 =>
          hLam 0 (by simp) (by simp) hDup h72 h80
      · rw [ite_eq_right hLt, ite_eq_right hLt]
        exact ih (Nat.succ.inj hLen) (rel - b.stride.toNat) fun i hx hy hDup h72 h80 =>
          hLam (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy) hDup
            (by
              simp only [accOffsetNat]
              omega)
            (by
              simp only [accOffsetNat]
              omega)

private theorem readAccsMem_closeChain_eq {c : Chain} {receipt owner : Pubkey} (hNe : receipt ≠ owner)
    (wm : List TxAccMeta) (sg : List Pubkey) (hLen : 3 ≤ wm.length)
    (hR : (wm[1]'(by omega)).key = receipt) (hO : (wm[2]'(by omega)).key = owner)
    (hNd1 : ((txAccSpecs c wm sg)[1]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hNd2 : ((txAccSpecs c wm sg)[2]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (rel : Nat)
    (hOut1 : ¬ (accOffsetNat (txAccSpecs c wm sg) 1 + 72 ≤ rel ∧ rel < accOffsetNat (txAccSpecs c wm sg) 1 + 80))
    (hOut2 : ¬ (accOffsetNat (txAccSpecs c wm sg) 2 + 72 ≤ rel ∧ rel < accOffsetNat (txAccSpecs c wm sg) 2 + 80)) :
    readAccsMem (closeChain c receipt owner) rel (wm.zip (txAccSpecs (closeChain c receipt owner) wm sg)) =
      readAccsMem c rel (wm.zip (txAccSpecs c wm sg)) := by
  have hRel := closeChain_specs_rel (c := c) hNe wm sg
  refine readAccsMem_eq_of_rel (fun k => (closeChain_meta (c := c) hNe k).2.2.1) hRel
    (txAccSpecs_length c wm sg).symm rel fun i hx hy hDup h72 h80 => ?_
  have hi : i < wm.length := (txAccSpecs_length c wm sg) ▸ hy
  have hi1 : i ≠ 1 := fun h => hOut1 (h ▸ ⟨h72, h80⟩)
  have hi2 : i ≠ 2 := fun h => hOut2 (h ▸ ⟨h72, h80⟩)
  have hNeR : (wm[i]'hi).key ≠ receipt := hR ▸ txAccSpecs_nonDup_key_ne c wm sg hi (by omega) hi1 hDup hNd1
  have hNeO : (wm[i]'hi).key ≠ owner := hO ▸ txAccSpecs_nonDup_key_ne c wm sg hi (by omega) hi2 hDup hNd2
  have hDup' : ((txAccSpecs (closeChain c receipt owner) wm sg)[i]'hx).isDup = false :=
    (hRel.getElem i hx hy).1.trans hDup
  have hF' := (txAccSpecs_nonDup_fields (closeChain c receipt owner) wm sg hi hDup').2.2.1
  have hF := (txAccSpecs_nonDup_fields c wm sg hi hDup).2.2.1
  rw [hF', hF, closeChain_acctOrEmpty hNe, ite_eq_right hNeR, ite_eq_right hNeO]

theorem closeChain_mem_eq (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (sp : UInt64) (x : Ptr)
    (hOut1 : ¬ ((S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8))
    (hOut2 : ¬ ((S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8)) :
    (vEntry (closePrefix S hLenM) sp).mem x = (vEntry S sp).mem x := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hRel := closeChain_specs_rel (c := c) hNe wm sg
  have hLenEq : (txAccSpecs (closeChain c receipt owner) wm sg).length = (txAccSpecs c wm sg).length := hRel.length_eq
  have hTotEq : totalAccsBytes (txAccSpecs (closeChain c receipt owner) wm sg) = totalAccsBytes (txAccSpecs c wm sg) :=
    totalAccsBytes_eq_of_rel hRel
  dsimp only [vEntry, TxSlotBundle.sPre, serializeTx, serializeMem]
  rw [hLenEq, hTotEq]
  by_cases hLo : x.toNat < ACC_MEM_LO.toNat
  · rw [ite_eq_left hLo, ite_eq_left hLo]
  · rw [ite_eq_right hLo, ite_eq_right hLo]
    by_cases h8 : x.toNat - ACC_MEM_LO.toNat < 8
    · rw [ite_eq_left h8, ite_eq_left h8]
    · rw [ite_eq_right h8, ite_eq_right h8]
      by_cases hAccs : x.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes (txAccSpecs c wm sg)
      · rw [ite_eq_left hAccs, ite_eq_left hAccs]
        have hNd1 : ((txAccSpecs c wm sg)[1]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false :=
          of_decide_eq_true (S.full ⟨1, by omega⟩ (show (1 : Nat) < 11 + m by omega))
        have hNd2 : ((txAccSpecs c wm sg)[2]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false :=
          of_decide_eq_true (S.full ⟨2, by omega⟩ (show (2 : Nat) < 11 + m by omega))
        have hP1 : (S.slots.slotPtr 1).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c wm sg) 1 :=
          S.slots.validInput.accPtr_toNat (k := 1) (by
            rw [TxSlotBundle.specs, txAccSpecs_length]
            omega)
        have hP2 : (S.slots.slotPtr 2).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c wm sg) 2 :=
          S.slots.validInput.accPtr_toNat (k := 2) (by
            rw [TxSlotBundle.specs, txAccSpecs_length]
            omega)
        have hI1 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 1) (by omega) hNd1
        have hI2 := serializeTx_slot_info c wm sg ix pid S.bounds (j := 2) (by omega) hNd2
        have hRL1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by
            have := hI1.2.1
            simp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
            omega)
        have hOL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by
            have := hI2.2.1
            simp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
            omega)
        exact readAccsMem_closeChain_eq hNe wm sg (by omega) rfl rfl hNd1 hNd2
          (x.toNat - ACC_MEM_LO.toNat - 8) (by omega) (by omega)
      · rw [ite_eq_right hAccs, ite_eq_right hAccs]

theorem closeLedger (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {pay : UInt64} (ledger : VaultCoreLedger S hLenM stack linked pay) :
    VaultCoreLedger (closePrefix S hLenM) hLenM stack linked pay := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hM (k : Pubkey) := closeChain_meta (c := c) hNe k
  have hOther (j : Nat) (hj : j < 11 + m) (h1 : j ≠ 1) (h2 : j ≠ 2) :
      (closeChain c receipt owner).acctOrEmpty (wm[j]'(by omega)).key = c.acctOrEmpty (wm[j]'(by omega)).key := by
    rw [closeChain_acctOrEmpty hNe,
      ite_eq_right (prefix_key_ne S hLenM hj (by omega) h1),
      ite_eq_right (prefix_key_ne S hLenM hj (by omega) h2)]
  exact
    { noReentry := ledger.noReentry
      directToken := ledger.directToken
      tokenProg := ledger.tokenProg
      wrDest := ledger.wrDest
      wrDex := ledger.wrDex
      wrPfl := ledger.wrPfl
      wrDexVault := ledger.wrDexVault
      authMax := (hM _).2.2.1.symm ▸ ledger.authMax
      tokenMax := (hM _).2.2.1.symm ▸ ledger.tokenMax
      trailMax := fun k => (hM _).2.2.1.symm ▸ ledger.trailMax k
      authPda := (hM _).2.2.1.symm ▸ ledger.authPda
      authCurve := ledger.authCurve
      dexOwner := (hM _).2.1.symm ▸ ledger.dexOwner
      dexNonExec := (hM _).2.2.2.symm ▸ ledger.dexNonExec
      dexSize := (hM _).2.2.1.symm ▸ ledger.dexSize
      dexMagic := (hM _).2.2.1.symm ▸ ledger.dexMagic
      dexMint := (hM _).2.2.1.symm ▸ ledger.dexMint
      dexVault := (hM _).2.2.1.symm ▸ ledger.dexVault
      dexTotalCap := (hM _).2.2.1.symm ▸ ledger.dexTotalCap
      dexBalance := (hM _).2.2.1.symm ▸ ledger.dexBalance
      pflNonExec := (hM _).2.2.2.symm ▸ ledger.pflNonExec
      pflDex := (hM _).2.2.1.symm ▸ ledger.pflDex
      pflOwner := (hM _).2.2.1.symm ▸ ledger.pflOwner
      pflCapital := (hM _).2.2.1.symm ▸ ledger.pflCapital
      pflExitGate := (hM _).2.2.1.symm ▸ ledger.pflExitGate
      destOwner := by
        rw [hOther 3 (by omega) (by decide) (by decide)]
        exact ledger.destOwner
      transfer := by
        rw [hOther 8 (by omega) (by decide) (by decide),
          hOther 7 (by omega) (by decide) (by decide),
          hOther 3 (by omega) (by decide) (by decide),
          (hM _).2.2.1]
        exact ledger.transfer
      vaultPda := (hM _).2.2.1.symm ▸ ledger.vaultPda
      vaultCurve := ledger.vaultCurve
      mktCountEq := (hM _).2.2.1.symm ▸ ledger.mktCountEq
      mktLimit := ledger.mktLimit
      collatFresh := fun cs vs hSlot hLenVs hV hP hT hPfl hTrail => by
        rw [hOther 5 (by omega) (by decide) (by decide)] at hPfl
        have hT' : ∀ k : Fin m, accKey cs (accPtr ACC_MEM_LO vs (7 + k.val)) = (wm[11 + k.val]'(by omega)).key ∧
            AccountImage cs (accPtr ACC_MEM_LO vs (7 + k.val))
              (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key) := fun k => by
          have hk := hTrail k
          rw [hOther (11 + k.val) (by omega) (by omega) (by omega)] at hk
          exact hk
        exact ledger.collatFresh cs vs hSlot hLenVs hV hP hT hPfl hT' }

private theorem withdrawAction_eval_closeChain_ok (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {r : WithdrawRead × WithdrawPlan × List (UInt64 × UInt64) × List (UInt64 × UInt64)}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM))) c.slot = .ok r) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let c' := closeChain c (wm[1]'(by omega)).key (wm[2]'(by omega)).key
    (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c' wm sg ix pid (withdrawVaultIndex hLen)) c'.slot = .ok r := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hOwn (k : Pubkey) :
      ((closeChain c (wm[1]'(by omega)).key (wm[2]'(by omega)).key).acctOrEmpty k).owner = (c.acctOrEmpty k).owner :=
    (closeChain_meta (c := c) hNe k).2.1
  have hDat (k : Pubkey) :
      ((closeChain c (wm[1]'(by omega)).key (wm[2]'(by omega)).key).acctOrEmpty k).data = (c.acctOrEmpty k).data :=
    (closeChain_meta (c := c) hNe k).2.2.1
  obtain ⟨hLenOk, hRead, hComp, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  refine (Query.CpiUpdate2.eval_ok ..).mpr ⟨hLenOk, ?_, hComp, hFs1, hFs2⟩
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead ⊢
  dsimp only [Query.inputs, withdrawVaultIndex] at hRead ⊢
  rcases hRead with
    ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8, h9⟩, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  refine ⟨h1, h2, h3, h4, h5, h6,
    ⟨decide_eq_true ((hOwn _).trans (of_decide_eq_true h7)),
     (congrArg (fun d => UInt64.ofNat d.size) (hDat _)).trans h8,
     (congrArg (fun d => byteArrayReadU32 d PvOff.magic.toNat) (hDat _)).trans h9⟩,
    decide_eq_true ((of_decide_eq_true h10).trans
      (congrArg (fun d => byteArrayReadPubkey d PvOff.percProg.toNat) (hDat _).symm)),
    decide_eq_true ((of_decide_eq_true h11).trans
      (congrArg (fun d => byteArrayReadPubkey d PvOff.dex.toNat) (hDat _).symm)),
    h12,
    decide_eq_true ((hOwn _).trans (of_decide_eq_true h13)),
    (congrArg (fun d => UInt64.ofNat d.size) (hDat _)).trans h14,
    (congrArg (fun d => byteArrayReadU32 d PvRecOff.magic.toNat) (hDat _)).trans h15,
    decide_eq_true ((congrArg (fun d => byteArrayReadPubkey d PvRecOff.vault.toNat) (hDat _)).trans
      (of_decide_eq_true h16)),
    decide_eq_true ((congrArg (fun d => byteArrayReadPubkey d PvRecOff.owner.toNat) (hDat _)).trans
      (of_decide_eq_true h17)),
    decide_eq_true ((of_decide_eq_true h18).trans
      (congrArg (fun d => byteArrayReadPubkey d PvOff.vaultPortfolio.toNat) (hDat _).symm)),
    decide_eq_true ((hOwn _).trans (of_decide_eq_true h19)),
    (congrArg (fun d => UInt64.ofNat d.size) (hDat _)).trans h20,
    (congrArg (fun d => byteArrayReadU32 d PflOff.magic.toNat) (hDat _)).trans h21,
    ?_⟩
  simp only [hDat]
  exact h22

theorem closeChain_entry_lamports (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (sp : UInt64) :
    (vEntry (closePrefix S hLenM) sp).readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = 0 ∧
    (vEntry (closePrefix S hLenM) sp).readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
      (c.acctOrEmpty (wm[2]'(by omega)).key).lamports + (c.acctOrEmpty (wm[1]'(by omega)).key).lamports := by
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  have hNe : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hRel := closeChain_specs_rel (c := c) hNe wm sg
  have hB' : AgaveTxBounds (closeChain c receipt owner) wm sg ix := (closePrefix S hLenM).bounds
  have hNd1 : ((txAccSpecs (closeChain c receipt owner) wm sg)[1]'(by
    rw [txAccSpecs_length]
    omega)).isDup = false :=
    of_decide_eq_true ((closePrefix S hLenM).full ⟨1, by omega⟩ (show (1 : Nat) < 11 + m by omega))
  have hNd2 : ((txAccSpecs (closeChain c receipt owner) wm sg)[2]'(by
    rw [txAccSpecs_length]
    omega)).isDup = false :=
    of_decide_eq_true ((closePrefix S hLenM).full ⟨2, by omega⟩ (show (2 : Nat) < 11 + m by omega))
  have h1 := (serializeTx_slot_info (closeChain c receipt owner) wm sg ix pid hB' (j := 1) (by omega) hNd1).2.2.2.2.2.1
  have h2 := (serializeTx_slot_info (closeChain c receipt owner) wm sg ix pid hB' (j := 2) (by omega) hNd2).2.2.2.2.2.1
  rw [accPtr_eq_of_rel hRel ACC_MEM_LO 1] at h1
  rw [accPtr_eq_of_rel hRel ACC_MEM_LO 2] at h2
  have hL1 : ((closeChain c receipt owner).acctOrEmpty receipt).lamports = 0 := by
    rw [closeChain_acctOrEmpty hNe, ite_eq_left rfl]
  have hL2 : ((closeChain c receipt owner).acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
    rw [closeChain_acctOrEmpty hNe, ite_eq_right hNe.symm, ite_eq_left rfl]
  have hRd (p : Ptr) : (vEntry (closePrefix S hLenM) sp).readU64 p =
      (serializeTx (closeChain c receipt owner) wm sg ix pid).readU64 p := rfl
  have hP1 : S.slots.slotPtr 1 = accPtr ACC_MEM_LO (txAccSpecs c wm sg) 1 := rfl
  have hP2 : S.slots.slotPtr 2 = accPtr ACC_MEM_LO (txAccSpecs c wm sg) 2 := rfl
  rw [hRd, hRd, hP1, hP2]
  exact ⟨h1.trans hL1, h2.trans hL2⟩

private theorem vault_full_after_run
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {wClk : SvmState}
    (hClkRoom : StackRoom wClk 1273)
    (hClkMem : MemStackOr (vEntry S sp) wClk (fun _ => False))
    (hClkCfg : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) wClk)
    (hClkAlloc : wClk.txDataAllocated = 0)
    (hClkSlot : wClk.slot = c.slot)
    {rd : WithdrawRead} {plan : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM))) c.slot =
      .ok (rd, plan, fs₁, fs₂))
    (hPayEq : plan.payout = pay) (hFull : plan.newRecSh = 0)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty)
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots
        (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)) wClk fs₁ fs₂)) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂
    ∃ post,
      (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () post ∧
      Contract.Encodes c ⟨pid, wm, sg⟩
        ((vaultWithdrawFullBurn c wm sg ix pid hLenM pay).apply c.acctOrEmpty) post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let c' := closeChain c receipt owner
  let S' := closePrefix S hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  let st' := swapCpi runtime linked (vEntry S' sp)
  let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂
  have hNeRO : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hRel := closeChain_specs_rel (c := c) hNeRO wm sg
  have hQ := eval_query_facts S hLenM hEv
  have hSzR : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat := hQ.2.2.2.1
  have hNd (j : Nat) (hj : j < 11 + m) : ((txAccSpecs c wm sg)[j]'(txAccSpecs_length c wm sg ▸
      Nat.lt_of_lt_of_le hj hLenM)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  have hWrR : metaIsWritable wm receipt = true := (withdrawVault_safe _ _ _ _ _ _ _ hEv).2.2.2.2.1
  have hWrO : metaIsWritable wm owner = true := by
    obtain ⟨_, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
    exact hRead.2.2.2.1
  have hLocLam := local_lamports_eq en
  obtain ⟨hMidRLam, hMidOLam, hB1, hB2Full, hDisj12⟩ :=
    mid_close_geom S (Nat.le_add_right 11 m) hLenM hMidEnc hLocLam hWrR hWrO hSzR
  have hB2 : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := by omega
  obtain ⟨midClose, hClose, _, hInOL, hInRL, hCloseOut, hClSp, hClAlloc, hClSlot, hClCfg⟩ :=
    pvCloseReceipt_fwd (rSlot := S.slots.slotPtr 1) (oSlot := S.slots.slotPtr 2) (s := mid)
      hB1 hB2 (by
        rcases hDisj12 with h | h
        · exact .inl h
        · exact .inr (by omega))
      (by
        rw [hMidOLam, hMidRLam]
        exact hLamFit)
  have hCloseEnc := pvCloseReceipt_encodes S (by omega) hLenM en hMidEnc hLamFit hClose
  have hEv' : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c' wm sg ix pid (withdrawVaultIndex hLen)) c'.slot = .ok (rd, plan, fs₁, fs₂) :=
    withdrawAction_eval_closeChain_ok S hLenM hEv
  have hEn' : (vaultWithdrawLocal c' wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c'.acctOrEmpty :=
    (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
      (c := c') (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c'.slot).mpr ⟨_, hEv'⟩
  let aClose : Contract := .seq (vaultWithdrawLocal c' wm sg ix pid hLen) (.store receipt 0 closedReceiptBytes)
  have hDbEq (k : Pubkey) :
      aClose.apply c'.acctOrEmpty k = (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty k := by
    have hWordsEq (k1 : Pubkey) (fs : Contract.Words) (db1 db2 : AccountDb) (x : Pubkey)
        (hMeta : (db1 x).key = (db2 x).key ∧ (db1 x).owner = (db2 x).owner ∧
          (db1 x).data = (db2 x).data ∧ (db1 x).executable = (db2 x).executable) :
        ((Contract.words k1 fs).apply db1 x).key = ((Contract.words k1 fs).apply db2 x).key ∧
        ((Contract.words k1 fs).apply db1 x).owner = ((Contract.words k1 fs).apply db2 x).owner ∧
        ((Contract.words k1 fs).apply db1 x).data = ((Contract.words k1 fs).apply db2 x).data ∧
        ((Contract.words k1 fs).apply db1 x).executable = ((Contract.words k1 fs).apply db2 x).executable := by
      induction fs generalizing db1 db2 with
      | nil => exact hMeta
      | cons w rest ih =>
        refine ih _ _ ?_
        simp only [Contract.apply]
        by_cases hx : x = k1
        · rw [ite_eq_left hx, ite_eq_left hx]
          exact ⟨hMeta.1, hMeta.2.1, congrArg (fun d => patch d w.1.toNat (u64ToLeBytes w.2)) hMeta.2.2.1, hMeta.2.2.2⟩
        · rw [ite_eq_right hx, ite_eq_right hx]
          exact hMeta
    have hLocMeta : ((vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty k).key =
          ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).key ∧
        ((vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty k).owner =
          ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).owner ∧
        ((vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty k).data =
          ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).data ∧
        ((vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty k).executable =
          ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).executable := by
      dsimp only [vaultWithdrawLocal, Query.CpiUpdate2.localModel]
      rw [hEv', hEv]
      exact hWordsEq _ fs₂ _ _ k (hWordsEq _ fs₁ _ _ k (closeChain_meta hNeRO k))
    have hLocLam' := local_lamports_eq hEn' k
    dsimp only [aClose, vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
    by_cases hk1 : k = receipt
    · subst hk1
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hLocLam, UInt64.sub_self]
      have hL0 : (c'.acctOrEmpty receipt).lamports = 0 := by
        rw [closeChain_acctOrEmpty hNeRO, ite_eq_left rfl]
      cases hA : (vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty receipt
      cases hB : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt
      rw [hA, hB] at hLocMeta
      rw [hA] at hLocLam'
      exact congr (congr (congr (congr (congrArg ChainAcct.mk hLocMeta.1) hLocMeta.2.1)
        (hLocLam'.trans hL0)) (congrArg (fun d => patch d 0 closedReceiptBytes) hLocMeta.2.2.1)) hLocMeta.2.2.2
    · rw [ite_eq_right hk1, ite_eq_right hk1]
      by_cases hk2 : k = owner
      · subst hk2
        rw [ite_eq_left rfl, ite_eq_right hk1, hLocLam]
        have hLO : (c'.acctOrEmpty owner).lamports =
            (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
          rw [closeChain_acctOrEmpty hNeRO, ite_eq_right hNeRO.symm, ite_eq_left rfl]
        cases hA : (vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty owner
        cases hB : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty owner
        rw [hA, hB] at hLocMeta
        rw [hA] at hLocLam'
        exact congr (congr (congr (congr (congrArg ChainAcct.mk hLocMeta.1) hLocMeta.2.1)
          (hLocLam'.trans hLO)) hLocMeta.2.2.1) hLocMeta.2.2.2
      · rw [ite_eq_right hk2, ite_eq_right hk1]
        have hLamEq : ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k).lamports =
            (c.acctOrEmpty k).lamports := hLocLam k
        have hLk : (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
          rw [closeChain_acctOrEmpty hNeRO, ite_eq_right hk1, ite_eq_right hk2]
        cases hA : (vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty k
        cases hB : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k
        rw [hA, hB] at hLocMeta
        rw [hA] at hLocLam'
        rw [hB] at hLamEq
        exact congr (congr (congr (congr (congrArg ChainAcct.mk hLocMeta.1) hLocMeta.2.1)
          ((hLocLam'.trans hLk).trans hLamEq.symm)) hLocMeta.2.2.1) hLocMeta.2.2.2
  have hCloseEnc' : Contract.Encodes c' ⟨pid, wm, sg⟩ (aClose.apply c'.acctOrEmpty) midClose := by
    intro q hq
    dsimp only
    intro wr nd'
    have hEqQ := hRel.getElem q (txAccSpecs_length c' wm sg ▸ hq) (txAccSpecs_length c wm sg ▸ hq)
    have nd : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false := hEqQ.1.symm.trans nd'
    have hE := hCloseEnc q hq wr nd
    rw [accPtr_eq_of_rel hRel ACC_MEM_LO q, (closeChain_meta hNeRO _).2.2.2, hDbEq]
    exact hE
  obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hW1Cfg := writeWords_cfg (base := S.slots.dataPtr 0) (t := wClk) (fs := fs₁)
  have hW2Cfg := writeWords_cfg (base := S.slots.dataPtr 1) (t := Contract.writeWords (S.slots.dataPtr 0) wClk fs₁)
    (fs := fs₂)
  have hMidRoom : StackRoom midClose 1273 :=
    ⟨hClSp.symm ▸ hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.1,
     hClSp.symm ▸ hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.2⟩
  have hMidFrame0 : MemStackOr st mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    have hm := mid_mem_frame (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack)
      S hLenM en hClkMem rd plan
    dsimp only [withdrawAction] at hFs1 hFs2
    dsimp only at hm
    rw [hFs1, hFs2] at hm
    exact hm
  have hPtrEq (j : Nat) : S'.slots.slotPtr j = S.slots.slotPtr j := accPtr_eq_of_rel hRel ACC_MEM_LO j
  have hMidFrame' : MemStackOr st' midClose (vaultLocalWrites (S'.slots.slotPtr 0) (S'.slots.slotPtr 1)) := by
    rw [hPtrEq 0, hPtrEq 1]
    intro x hNot
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hNot (.inl h)
    have hNotW : ¬ vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1) x := fun h => hNot (.inr h)
    have hNotRData : ¬ ((AccountView.dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (S.slots.slotPtr 1)).toNat + PvRecOff.size.toNat) :=
      fun h => hNotW (.inr h)
    have hEntryLam := closeChain_entry_lamports S hLenM sp
    by_cases hIn1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat + 8
    · have hRL1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hK : x.toNat - (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat < 8 := by omega
      have hxEq : x = (S.slots.slotPtr 1 + ABI.accLamportsOffset) +
          UInt64.ofNat (x.toNat - (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat) :=
        UInt64.toNat_inj.mp (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega)
      have hSt' : st'.mem x = 0 := by
        change (vEntry S' sp).mem x = 0
        rw [hxEq, readU64_eq_bytes (by omega) hEntryLam.1 _ hK, u64Byte_zero]
      exact (hInRL x hIn1).trans hSt'.symm
    · by_cases hIn2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8
      · have hOL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have hK : x.toNat - (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat < 8 := by omega
        have hxEq : x = (S.slots.slotPtr 2 + ABI.accLamportsOffset) +
            UInt64.ofNat (x.toNat - (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat) :=
          UInt64.toNat_inj.mp (by
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega)
        have hSt' : st'.mem x = u64Byte ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports)
            (x.toNat - (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat) :=
          (congrArg (vEntry S' sp).mem hxEq).trans (readU64_eq_bytes (by omega) hEntryLam.2 _ hK)
        rw [hInOL x hIn2, hMidOLam, hMidRLam, hSt']
      · exact (hCloseOut x hNotRData hIn2 hIn1).trans
          ((hMidFrame0 x hNot).trans (closeChain_mem_eq S hLenM sp x hIn1 hIn2).symm)
  have hMidCore' :
      aClose.apply c'.acctOrEmpty (wm[4]'(by omega)).key = c'.acctOrEmpty (wm[4]'(by omega)).key ∧
      aClose.apply c'.acctOrEmpty (wm[5]'(by omega)).key = c'.acctOrEmpty (wm[5]'(by omega)).key ∧
      aClose.apply c'.acctOrEmpty (wm[8]'(by omega)).key = c'.acctOrEmpty (wm[8]'(by omega)).key ∧
      aClose.apply c'.acctOrEmpty (wm[3]'(by omega)).key = c'.acctOrEmpty (wm[3]'(by omega)).key := by
    have hCore0 := midCore_eqs S' hLenM hEn'
    have hNeC (j : Nat) (hj : j < 11 + m) (hne : j ≠ 1) : (wm[j]'(by omega)).key ≠ receipt :=
      prefix_key_ne S hLenM hj (by omega) hne
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [aClose, Contract.apply]
      rw [ite_eq_right (hNeC _ (by omega) (by decide))]
    · exact hCore0.1
    · exact hCore0.2.1
    · exact hCore0.2.2.1
    · exact hCore0.2.2.2
  obtain ⟨post, hTailRun, hWb'⟩ := vault_cpi_tail_run S' hLenM hEn' posPay (closeLedger S hLenM ledger)
    cfg member hMidRoom (hClAlloc.trans (hW2Cfg.2.1.trans (hW1Cfg.2.1.trans hClkAlloc)))
    (hClSlot.trans (hW2Cfg.2.2.1.trans (hW1Cfg.2.2.1.trans hClkSlot)))
    (((closeChain_cfgEq S hLenM runtime linked sp).trans
      ((hClkCfg.trans hW1Cfg.2.2.2).trans hW2Cfg.2.2.2)).trans hClCfg)
    hMidFrame' hEv' hPayEq hMidCore' hCloseEnc'
  have hCurEq : Query.slotCursor S'.slots (withdrawVaultIndex hLen) =
      Query.slotCursor S.slots (withdrawVaultIndex hLen) := by
    have hAfterEq : afterAccsPtr ACC_MEM_LO S'.slots.specs = afterAccsPtr ACC_MEM_LO S.slots.specs := by
      unfold afterAccsPtr
      change accPtr ACC_MEM_LO (txAccSpecs c' wm sg) (txAccSpecs c' wm sg).length =
        accPtr ACC_MEM_LO (txAccSpecs c wm sg) (txAccSpecs c wm sg).length
      rw [hRel.length_eq, accPtr_eq_of_rel hRel]
    unfold Query.slotCursor
    congr 1
    · funext pos
      exact accPtr_eq_of_rel hRel ACC_MEM_LO _
    · unfold TxBuilderAuto.ixSlice
      rw [hAfterEq]
    · unfold TxSlotBundle.progIdPtr
      rw [hAfterEq]
  have hRunAfter : (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
      (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () post := by
    dsimp only [withdrawAction, withdrawAfter]
    rw [hFull, beq_self_eq_true, ite_eq_left rfl]
    refine (bind_ok hClose).trans ?_
    rw [hCurEq] at hTailRun
    dsimp only [withdrawAfter] at hTailRun
    simpa only [show ((1 : UInt64) == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte] using hTailRun
  have hGrantsBody' := grants_and_body_enabled S' hLenM hEn' (closeLedger S hLenM ledger)
  have hBodyEn' : (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key (aClose.apply c'.acctOrEmpty) pay).Enabled
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
        (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) (aClose.apply c'.acctOrEmpty) := by
    have hCoreEq (j : Nat) (hj : j < 11 + m) (hne : j ≠ 1) :
        aClose.apply c'.acctOrEmpty (wm[j]'(by omega)).key =
        (vaultWithdrawLocal c' wm sg ix pid hLen).apply c'.acctOrEmpty (wm[j]'(by omega)).key := by
      dsimp only [aClose, Contract.apply]
      rw [ite_eq_right (prefix_key_ne S hLenM hj (by omega) hne)]
    exact coreCollatContract_enabled_of_eq
      (hCoreEq 4 (by omega) (by decide)) (hCoreEq 5 (by omega) (by decide))
      (hCoreEq 8 (by omega) (by decide)) (hCoreEq 3 (by omega) (by decide)) hGrantsBody'.2
  have hPostEnc' := Contract.Encodes.of_cpi_writeback hCloseEnc' hBodyEn' hWb'
  refine ⟨post, hRunAfter, ?_⟩
  intro q hq
  dsimp only
  intro wr nd
  have hEqQ := hRel.getElem q (txAccSpecs_length c' wm sg ▸ hq) (txAccSpecs_length c wm sg ▸ hq)
  have nd' : ((txAccSpecs c' wm sg)[q]'(txAccSpecs_length c' wm sg ▸ hq)).isDup = false := hEqQ.1.trans nd
  have hE := hPostEnc' q hq wr nd'
  rw [accPtr_eq_of_rel hRel ACC_MEM_LO q, (closeChain_meta hNeRO _).2.2.2] at hE
  have hFunEq : aClose.apply c'.acctOrEmpty = (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty :=
    funext hDbEq
  simpa only [vaultWithdrawFullBurn, Contract.apply, hFunEq] using hE

/-- Full `Validates` theorem for positive-payout full-burn `WithdrawVault` (`burn = receipt.shares`,
    `0 < payout`, Issues #242, #246), discharging receipt closure + full rent refund to `owner` AND
    Core Op 7 -> SPL Token payout strictly from pre-state `VaultCoreLedger` + `VaultClockReady`
    (covering both flat `totalIm = 0` and open `totalIm ≠ 0`, `1 ≤ m ≤ 8` portfolios with live Pyth
    V2 `expo ≤ 6` / `expo = -8` pinned or unpinned feeds) + `CollatFreshFor` with zero `Admitted`,
    `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises. -/
theorem withdrawVault_full_cpi_validates
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (clkReady : VaultClockReady c wm m hLenM)
    {sp : UInt64} (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).Validates
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp))) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  let hFullReq := withdrawVault_required S (by omega) hLen
  by_cases en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · obtain ⟨wClk, hClkExec, hClkRoom, hClkCfg, hClkAlloc, hClkSlot⟩ :=
      withdrawClock_of_ready S hLenM en clkReady runtime linked room align
    obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
      (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
      (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
    have hQ := eval_query_facts S hLenM hEv
    have hPayPlan : plan.payout = pay := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPayEq.symm
    have hFullPlan : plan.newRecSh = 0 := by
      rw [hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFull, UInt64.sub_self]
    have hRoute := withdrawVault_route_linked (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM tag sp en
    obtain ⟨hRunMid, hMidEnc⟩ := (withdrawAction (UInt64.ofNat wm.length)).run_to_mid (withdrawVault_safe _)
      (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen) hFullReq sp c.slot hClkExec hEv
    obtain ⟨post, hAfter, hPostEnc⟩ := vault_full_after_run S hLenM en posPay hLamFit ledger cfg member
      hClkRoom hClkExec.mem hClkCfg hClkAlloc hClkSlot hEv hPayPlan hFullPlan hMidEnc
    have hEnLoc : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled
        (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
        ⟨pid, wm, sg⟩ c.acctOrEmpty :=
      (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr ⟨_, hEv⟩
    have hS11 : Prefix 11 c wm sg ix pid := prefix11 S
    have hEnClose0 := (pvCloseReceipt_enabled_iff hS11 en).mpr hLamFit
    have hEnClose : (pvCloseReceiptContract (wm[1]'(by omega)).key (wm[2]'(by omega)).key
        (c.acctOrEmpty (wm[1]'(by omega)).key).lamports).Enabled
        (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
        ⟨pid, wm, sg⟩ ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) := hEnClose0
    have hGB := grants_and_body_enabled S hLenM en ledger
    have hPreEqCore (j : Nat) (hj : j < 11 + m) (h1 : j ≠ 1) (h2 : j ≠ 2) :
        (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(by omega)).key =
        (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(by omega)).key := by
      dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right (prefix_key_ne S hLenM hj (by omega) h1),
        ite_eq_right (prefix_key_ne S hLenM hj (by omega) h2),
        ite_eq_right (prefix_key_ne S hLenM hj (by omega) h1)]
    have hBodyEn : (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key
        ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty) pay).Enabled
        (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
        (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
          (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
          (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
        ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty) :=
      coreCollatContract_enabled_of_eq
        (hPreEqCore 4 (by omega) (by decide) (by decide)) (hPreEqCore 5 (by omega) (by decide) (by decide))
        (hPreEqCore 8 (by omega) (by decide) (by decide)) (hPreEqCore 3 (by omega) (by decide) (by decide)) hGB.2
    dsimp only
    change (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).Validates _ _ _ (PercolatorVault.dispatch ACC_MEM_LO st)
    rw [hRoute, hRunMid, hAfter]
    exact .ok ⟨⟨hEnLoc, hEnClose⟩, hGB.1, hBodyEn⟩ hPostEnc
  · exact withdrawVault_disabled_validates S hLenM tag sp runtime linked en fun hEn =>
      en ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
        (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
        (withdrawVaultIndex hLen) c.slot).mpr
        ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
          (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
          (withdrawVaultIndex hLen) c.slot).mp hEn.1.1))

/-- Settlement conclusion for positive-payout full-burn `WithdrawVault` (`burn = receipt.shares`,
    `0 < payout`, Issue #242): receipt closed & reaped (`c'.accts receipt = none`) with full rent
    refunded to `owner` (exact `Nat` & `UInt64`), PLUS all 7 `#200` settlement effects. -/
def WithdrawFullSettled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) {m : Nat} (hLenM : 11 + m ≤ wm.length)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) (pay : UInt64) : Prop :=
  let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  Contract.succeeded
    (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
  c'.accts = (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c ∧
  (vaultOf c' vault).totalShares = (vaultOf c vault).totalShares - ixReq ix ∧
  (vaultOf c' vault).totalPending = (vaultOf c vault).totalPending -
    (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
  c'.accts receipt = none ∧
  (c'.acctOrEmpty receipt).lamports = 0 ∧
  (c'.acctOrEmpty receipt).data = ByteArray.empty ∧
  (c'.acctOrEmpty owner).lamports = (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ∧
  (c'.acctOrEmpty owner).lamports.toNat =
    (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat ∧
  byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat).toNat - pay.toNat ∧
  byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat).toNat - pay.toNat ∧
  byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat =
    byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat - pay ∧
  (byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat =
    (byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat).toNat - pay.toNat ∧
  (c'.acctOrEmpty dexVault).splAmount = (c.acctOrEmpty dexVault).splAmount - pay ∧
  (c'.acctOrEmpty dexVault).splAmount.toNat = (c.acctOrEmpty dexVault).splAmount.toNat - pay.toNat ∧
  (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
  (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
  (c'.acctOrEmpty dest).splOwner = owner ∧ (recOf c receipt).owner = owner ∧
  LedgerFunds c' ∧
  (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
    Contract.Protects foreignOwner c c'.accts)

/-- Full 7-effect + receipt-closure settlement theorem for positive-payout full-burn `WithdrawVault`
    (`burn = receipt.shares`, `0 < payout`, Issues #242, #246), strictly from pre-state
    `VaultCoreLedger` + `VaultClockReady` (covering both flat `totalIm = 0` portfolios with
    active-flat legs/`posPnl ≥ 0` and open `totalIm ≠ 0`, `1 ≤ m ≤ 8` portfolios with live Pyth V2
    `expo ≤ 6` / `expo = -8` pinned or unpinned feeds) + `CollatFreshFor` with zero `Admitted`,
    `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises. -/
theorem withdrawVault_full_cpi_settled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (clkReady : VaultClockReady c wm m hLenM)
    (hPidTok : pid ≠ splTokenProgId) :
    WithdrawFullSettled c wm sg ix pid hLenM (linkedCore reg (d + 1) fb (caller :: stack) linked) linked pay := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let auth := (wm[6]'(by omega)).key
  let mint := (wm[7]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  have hCoreTok : core ≠ splTokenProgId := fun h => cfg.token (List.mem_cons.mpr (Or.inl h.symm))
  have hVal := withdrawVault_full_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hFull hLamFit ledger cfg member clkReady
    (sp := STACK_MEM_HI) (by decide) (by decide)
  have hRef := Contract.refines (prog := prog) (ix := ix) hVal
  have hEnLoc : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
      (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en)
  have hS11 : Prefix 11 c wm sg ix pid := prefix11 S
  have hEnClose : (pvCloseReceiptContract receipt owner (c.acctOrEmpty receipt).lamports).Enabled
      (vaultWithdrawPda pid core auth dexVault) ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) :=
    (pvCloseReceipt_enabled_iff hS11 en).mpr hLamFit
  have hGB := grants_and_body_enabled S hLenM en ledger
  have hPreEqCore (j : Nat) (hj : j < 11 + m) (h1 : j ≠ 1) (h2 : j ≠ 2) :
      (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(by omega)).key =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(by omega)).key := by
    dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
    rw [ite_eq_right (prefix_key_ne S hLenM hj (by omega) h1),
      ite_eq_right (prefix_key_ne S hLenM hj (by omega) h2),
      ite_eq_right (prefix_key_ne S hLenM hj (by omega) h1)]
  have hBodyEn : (coreCollatContract dex pfl mint dexVault dest
      ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty) pay).Enabled
      (vaultWithdrawPda pid core auth dexVault)
      (coreCollatScope core dex pfl auth dest mint dexVault (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
      ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty) :=
    coreCollatContract_enabled_of_eq
      (hPreEqCore 4 (by omega) (by decide) (by decide)) (hPreEqCore 5 (by omega) (by decide) (by decide))
      (hPreEqCore 8 (by omega) (by decide) (by decide)) (hPreEqCore 3 (by omega) (by decide) (by decide)) hGB.2
  have hEnFull : (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty := ⟨⟨hEnLoc, hEnClose⟩, hGB.1, hBodyEn⟩
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx c wm sg ix pid)) = true := hRef.1.mpr hEnFull
  have hAccts : c'.accts = (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  obtain ⟨hLocLam, hWrV, hWrR, hSzV, _, hSzP, hOwnR, hVSh, hVPend, _, _, _, _⟩ := local_burns_apply S hLenM en
  have hWrO : metaIsWritable wm owner = true := hEnClose.2.2.2.1
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) := prefix_key_ne S hLenM hi hj hne
  let preDb := (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty
  let body := coreCollatContract dex pfl mint dexVault dest preDb pay
  have hMidEqs := midCore_eqs S hLenM en
  have hPreDex : preDb dex = c.acctOrEmpty dex := (hPreEqCore 4 (by omega) (by decide) (by decide)).trans hMidEqs.1
  have hPrePfl : preDb pfl = c.acctOrEmpty pfl := (hPreEqCore 5 (by omega) (by decide) (by decide)).trans hMidEqs.2.1
  have hPreV : preDb dexVault = c.acctOrEmpty dexVault :=
    (hPreEqCore 8 (by omega) (by decide) (by decide)).trans hMidEqs.2.2.1
  have hPreDst : preDb dest = c.acctOrEmpty dest :=
    (hPreEqCore 3 (by omega) (by decide) (by decide)).trans hMidEqs.2.2.2
  have hBodyLam (k : Pubkey) : (body.apply preDb k).lamports = (preDb k).lamports :=
    coreCollatContract_apply_lamports dex pfl mint dexVault dest preDb preDb pay k
  have hCommitLive (k : Pubkey) (wr : metaIsWritable wm k = true)
      (hPos : (c.acctOrEmpty k).lamports ≠ 0) (hLamK : (body.apply preDb k).lamports = (c.acctOrEmpty k).lamports) :
      c'.acctOrEmpty k = body.apply preDb k := by
    have hNe0 : ((body.apply preDb k).lamports == 0) = false := hLamK ▸ beq_false_of_ne hPos
    have hC : c'.accts k = some (body.apply preDb k) := by
      rw [hAccts]
      dsimp only [Contract.commit, vaultWithdrawFullBurn, Contract.apply]
      rw [wr, ite_eq_left rfl]
      change (if ((body.apply preDb k).lamports == 0) = true then none else some (body.apply preDb k)) = _
      rw [hNe0, ite_eq_right (by decide)]
    unfold Chain.acctOrEmpty
    rw [hC]
  have hDexPost : c'.acctOrEmpty dex = body.apply preDb dex :=
    hCommitLive dex ledger.wrDex (live_of_data_pos funded (by
      rw [ledger.dexSize]
      decide))
      ((hBodyLam dex).trans (by rw [hPreDex]))
  have hPflPost : c'.acctOrEmpty pfl = body.apply preDb pfl :=
    hCommitLive pfl ledger.wrPfl (live_of_data_pos funded (by
      rw [hSzP]
      decide))
      ((hBodyLam pfl).trans (by rw [hPrePfl]))
  have hVPost : c'.acctOrEmpty dexVault = body.apply preDb dexVault :=
    hCommitLive dexVault ledger.wrDexVault (live_of_data_pos funded (by
      rw [ledger.transfer.srcSize]
      decide))
      ((hBodyLam dexVault).trans (by rw [hPreV]))
  have hDstPost : c'.acctOrEmpty dest = body.apply preDb dest :=
    hCommitLive dest ledger.wrDest (live_of_data_pos funded (by
      rw [ledger.transfer.dstSize]
      decide))
      ((hBodyLam dest).trans (by rw [hPreDst]))
  obtain ⟨hDexCap, hDexCapN, hDexBal, hDexBalN, hPflCap, hPflCapN, hVBal, hVBalN, hDstBal, hDstBalN,
      hDestOwn, hSafeBody, hBodyOther⟩ :=
    withdrawVault_core_effects S hLenM ledger hSzP hCoreTok hPreDex hPrePfl hPreV hPreDst
      hDexPost hPflPost hVPost hDstPost
  have hVaultPost : c'.acctOrEmpty vault = (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault := by
    have hVPre : preDb vault = (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault :=
      hPreEqCore 0 (by omega) (by decide) (by decide)
    have hBV : body.apply preDb vault = preDb vault :=
      hBodyOther vault (hKn 0 4 (by omega) (by omega) (by decide)) (hKn 0 5 (by omega) (by omega) (by decide))
        (hKn 0 8 (by omega) (by omega) (by decide)) (hKn 0 3 (by omega) (by omega) (by decide))
    exact (hCommitLive vault hWrV (live_of_data_pos funded (by
      rw [hSzV]
      decide))
      (by rw [hBV, hVPre, hLocLam])).trans (hBV.trans hVPre)
  have hRecNone : c'.accts receipt = none := by
    have hBR : body.apply preDb receipt = preDb receipt :=
      hBodyOther receipt (hKn 1 4 (by omega) (by omega) (by decide)) (hKn 1 5 (by omega) (by omega) (by decide))
        (hKn 1 8 (by omega) (by omega) (by decide)) (hKn 1 3 (by omega) (by omega) (by decide))
    have hLam0 : (preDb receipt).lamports = 0 := by
      dsimp only [preDb, vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_left rfl, ite_eq_left rfl, hLocLam, UInt64.sub_self]
    have hEq0 : ((body.apply preDb receipt).lamports == 0) = true := by
      rw [hBR, hLam0]
      exact beq_self_eq_true _
    rw [hAccts]
    dsimp only [Contract.commit, vaultWithdrawFullBurn, Contract.apply]
    rw [hWrR, ite_eq_left rfl]
    change (if ((body.apply preDb receipt).lamports == 0) = true then none else some _) = none
    rw [hEq0, ite_eq_left rfl]
  have hOwnPost : (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
    have hBO : body.apply preDb owner = preDb owner :=
      hBodyOther owner (hKn 2 4 (by omega) (by omega) (by decide)) (hKn 2 5 (by omega) (by omega) (by decide))
        (hKn 2 8 (by omega) (by omega) (by decide)) (hKn 2 3 (by omega) (by omega) (by decide))
    have hLamO : (preDb owner).lamports = (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
      dsimp only [preDb, vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right (hKn 2 1 (by omega) (by omega) (by decide)), ite_eq_left rfl,
        ite_eq_right (hKn 2 1 (by omega) (by omega) (by decide)), hLocLam]
    have hCommitO : c'.accts owner =
        if (body.apply preDb owner).lamports == 0 then none else some (body.apply preDb owner) := by
      rw [hAccts]
      dsimp only [Contract.commit, vaultWithdrawFullBurn, Contract.apply]
      rw [hWrO, ite_eq_left rfl]
      rfl
    unfold Chain.acctOrEmpty
    rw [hCommitO, hBO]
    by_cases h0 : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports = 0
    · have hEq0 : ((preDb owner).lamports == 0) = true := by
        rw [hLamO, h0]
        exact beq_self_eq_true _
      rw [hEq0, ite_eq_left rfl]
      exact h0.symm
    · have hNe0 : ((preDb owner).lamports == 0) = false := by
        rw [hLamO]
        exact beq_false_of_ne h0
      rw [hNe0, ite_eq_right (by decide)]
      exact hLamO
  have hSplSafe : (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).SplNativeSafe ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    .seq (.foreign ⟨Query.CpiUpdate2.localModel_foreign _ _ _ hPidTok, ⟨hPidTok, hPidTok⟩⟩)
      (.invoke hSafeBody)
  have hLedger' : LedgerFunds c' := Contract.Outcome.ledger_of_splSafe hRef hSplSafe funded
  have hProt (foreignOwner : Pubkey) (hp : pid ≠ foreignOwner) (hc : core ≠ foreignOwner)
      (ht : splTokenProgId ≠ foreignOwner) : Contract.Protects foreignOwner c c'.accts :=
    Contract.Outcome.protects_tree hRef
      ⟨⟨Query.CpiUpdate2.localModel_foreign _ _ _ hp, ⟨hp, hp⟩⟩,
        PromiseCoreDebitFwd.coreCollatContract_foreign hc ht⟩ funded
  refine ⟨hSucc, hAccts,
    by
      change byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalShares.toNat = _
      rw [hVaultPost]
      exact hVSh,
    by
      change byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalPendingShares.toNat = _
      rw [hVaultPost]
      exact hVPend,
    hRecNone,
    by
      unfold Chain.acctOrEmpty
      rw [hRecNone],
    by
      unfold Chain.acctOrEmpty
      rw [hRecNone],
    hOwnPost,
    hOwnPost ▸ u64_add_toNat_noWrap hLamFit,
    hDexCap, hDexCapN, hDexBal, hDexBalN, hPflCap, hPflCapN, hVBal, hVBalN, hDstBal, hDstBalN,
    hDestOwn, hOwnR, hLedger', hProt⟩

/-- Certified-ELF lift for positive-payout full-burn `WithdrawVault` (`burn = receipt.shares`,
    `0 < payout`, Issue #242). -/
theorem withdrawVault_full_cpi_checked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hFull : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares)
    (hLamFit : (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (clkReady : VaultClockReady c wm m hLenM)
    (room : 1377 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat) (align : sp.toNat % 8 = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    Contract.CheckedResult art inp (vaultWithdrawFullBurn c wm sg ix pid hLenM pay)
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded
        (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid (fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s)) wm sg ix).accts := by
  exact withdrawVault_checked_of_validates S _ linked art ptr obs
    (withdrawVault_full_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hFull hLamFit ledger cfg member clkReady
      room align)
    (withdrawVault_full_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hFull hLamFit ledger cfg member clkReady
      (sp := STACK_MEM_HI) (by decide) (by decide))

/-- End-to-end delayed full-burn vault settlement (`burn = receipt.shares`, Issues `#242`, `#253`):
    composes Op 5 (`RequestWithdrawVault`, via `vault_request_matures_after_delay`), monotonic
    cooldown wait (`advanceSlot`), an explicit `CoreRefreshTrace` of zero (flat) or more
    (open-leg) real `Percolator.Core.dispatch` Op 10 (`RefreshLeg`) transactions (`next → cRef`),
    and matured full-burn positive-payout Op 3 (`WithdrawVault`, via
    `withdrawVault_full_cpi_settled`), closing & reaping `receipt` and refunding all rent lamports
    to `owner` alongside all 7 `#200` settlement effects. -/
theorem delayed_full_settlement_of_ledger
    {P : AgavePolicy} {c : Chain} {vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
    {ixReq0 : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) [owner] ixReq0 pid)
    (signed : P.Signed [owner])
    (fundedReq : Funded c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)))
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tagReq : byteArrayRead ixReq0 0 = 5) (lenReq : 9 ≤ ixReq0.size)
    (posReq : 0 < ixReq ixReq0) (leReq : ixReq ixReq0 ≤ (recOf c receipt).shares)
    (totReq : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (deadReq : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ixReq0)
    (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ixReq0).toNat < 2 ^ 64) :
    let RM := exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
    let ticket := requested c vault pfl ixReq0 (recOf c receipt)
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    ∃ t next, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      next = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      0 < (recOf next receipt).pending ∧
      (recOf next receipt).unlock ≤ next.slot ∧
      ∀ {cRef : Chain} {m : Nat} {wm : List TxAccMeta} {sg : List Pubkey} {ixW : ByteArray}
        (S2 : Prefix (11 + m) cRef wm sg ixW pid) (hLenM : 11 + m ≤ wm.length),
        let core := (wm[10]'(by omega)).key
        let pay := vaultWithdrawPayout cRef vault receipt pfl ixW
        CoreRefreshTrace P receipt next cRef →
        (wm[0]'(by omega)).key = vault →
        (wm[1]'(by omega)).key = receipt →
        (wm[2]'(by omega)).key = owner →
        (wm[5]'(by omega)).key = pfl →
        byteArrayRead ixW 0 = 3 →
        VaultWithdrawBase cRef wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) →
        ixReq ixW ≤ ixReq ixReq0 →
        ixReq ixW = (recOf cRef receipt).shares →
        (cRef.acctOrEmpty owner).lamports.toNat + (cRef.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 →
        0 < pay →
        LedgerFunds cRef →
        VaultCoreLedger S2 hLenM stack linked pay →
        Registered core reg fb caller stack →
        pubkeyToBytes core ∈ linked →
        VaultClockReady cRef wm m hLenM →
        pid ≠ splTokenProgId →
        WithdrawFullSettled cRef wm sg ixW pid hLenM runtime linked pay := by
  intro RM ticket runtime
  obtain ⟨t, next, step, wait, later, stored, hPendPos, hMature⟩ :=
    vault_request_matures_after_delay S signed fundedReq R N F navFit tagReq lenReq posReq leReq totReq
      deadReq idle due fitPend
  refine ⟨t, next, step, wait, later, stored, hPendPos, hMature, ?_⟩
  intro cRef m wm sg ixW S2 hLenM core pay hRef hV hR hO hP tagW base hBurnLeReq
    hFull hLamFit hPayPos funded ledger cfg member clkReady hPidTok
  have hRecEq : recOf cRef receipt = recOf next receipt := hRef.recOf_eq
  have hRecRef : recOf cRef receipt = ticket := hRecEq.trans stored
  have hPendEq : (recOf cRef receipt).pending = ixReq ixReq0 := by
    rw [hRecRef]
    rfl
  have hPendPosRef : 0 < (recOf cRef receipt).pending := hRecEq ▸ hPendPos
  have hMatureRef : (recOf cRef receipt).unlock ≤ cRef.slot := by
    rw [hRecEq, hRef.slot_eq]
    exact hMature
  have hBurnLePend : ixReq ixW ≤ (recOf cRef (wm[1]'(by omega)).key).pending := by
    rw [hR, hPendEq]
    exact hBurnLeReq
  have hEn : (vaultWithdrawLocal cRef wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ cRef.acctOrEmpty :=
    vaultWithdrawLocal_enabled_of_base S2 hLenM base (UInt64.le_of_eq (hR.symm ▸ hFull))
      (Or.inr ⟨hR.symm ▸ hPendPosRef, hBurnLePend, hR.symm ▸ hMatureRef⟩)
  have hPayEq : pay = vaultWithdrawPayout cRef (wm[0]'(by omega)).key (wm[1]'(by omega)).key
      (wm[5]'(by omega)).key ixW := by
    rw [hV, hR, hP]
  have hLamFit' : (cRef.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (cRef.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64 := by
    rw [hO, hR]
    exact hLamFit
  exact withdrawVault_full_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S2 hLenM tagW hEn hPayPos hPayEq (hR.symm ▸ hFull) hLamFit'
    funded ledger cfg member clkReady hPidTok

end VerifyCpiCore

section OpenWitness

private def openAuthPk : Pubkey :=
  ⟨15530436944578430407, 13213077761322454134, 16862809459527612190, 1103073942868958046⟩

private def openVaultPk : Pubkey :=
  ⟨12177950655056350502, 11715915066336320568, 364354367678362883, 4905295036266836184⟩

private theorem openAuthPk_valid :
    pdaDerive (pda3SeedsBytes TAG_PV_AUTH (witnessPk 30) 255) (pubkeyToBytes (witnessPk 100)) =
      pubkeyToBytes openAuthPk ∧ ConcreteIsOffCurvePda openAuthPk :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private theorem openVaultPk_valid :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (witnessPk 4) 254) (pubkeyToBytes (witnessPk 10)) =
      pubkeyToBytes openVaultPk ∧ ConcreteIsOffCurvePda openVaultPk :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def openVaultFields : List (Nat × List UInt8) :=
  [(PvOff.magic.toNat, u32ToLeBytes MAGIC_PVAULT), (PvOff.percProg.toNat, pkToLeBytes (witnessPk 10)),
   (PvOff.dex.toNat, pkToLeBytes (witnessPk 4)), (PvOff.vaultPortfolio.toNat, pkToLeBytes (witnessPk 5)),
   (PvOff.totalShares.toNat, u64ToLeBytes 1000000), (PvOff.allowedMatcherProg.toNat, pkToLeBytes (witnessPk 20)),
   (PvOff.pdaBump.toNat, [255])]

private def openRecFields : List (Nat × List UInt8) :=
  [(PvRecOff.magic.toNat, u32ToLeBytes MAGIC_PVREC), (PvRecOff.vault.toNat, pkToLeBytes (witnessPk 30)),
   (PvRecOff.owner.toNat, pkToLeBytes (witnessPk 2)), (PvRecOff.shares.toNat, u64ToLeBytes 500000)]

private def openDexFields : List (Nat × List UInt8) :=
  [(Dex.magicOff.toNat, u32ToLeBytes MAGIC_DEX), (Dex.vaultBumpOff.toNat, [254]), (Dex.decimalsOff.toNat, [6]),
   (Dex.quoteMintOff.toNat, pkToLeBytes (witnessPk 7)), (Dex.vaultPdaOff.toNat, pkToLeBytes openVaultPk),
   (Dex.vaultBalanceOff.toNat, u64ToLeBytes 1000000), (Dex.totalCapitalOff.toNat, u64ToLeBytes 1000000)]

private def openPflFields : List (Nat × List UInt8) :=
  [(PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO),
   (PortfolioHeader.totalLockedMmOff.toNat, u64ToLeBytes 50000),
   (PortfolioHeader.dexOff.toNat, pkToLeBytes (witnessPk 4)),
   (PortfolioHeader.ownerOff.toNat, pkToLeBytes openAuthPk),
   (PortfolioHeader.capitalOff.toNat, u64ToLeBytes 1000000),
   (PortfolioHeader.totalImOff.toNat, u64ToLeBytes 100000),
   (PortfolioHeader.matcherCtxOff.toNat, pkToLeBytes (witnessPk 12))] ++ witnessPflFields

private def openAmmFields : List (Nat × List UInt8) :=
  let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat
  [(0, u32ToLeBytes MAGIC_MRET), (OracleAmmMatcher.AmmOff.allowedCount.toNat, [1]),
   (OracleAmmMatcher.AmmOff.allowedMarkets.toNat, u64ToLeBytes 1),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat, [OracleAdapter.FEED_PYTH_V2]),
   (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat, [1]),
   (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat, u64ToLeBytes 100),
   (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat, u64ToLeBytes 500),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat, pkToLeBytes (witnessPk 13)),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat, pkToLeBytes (witnessPk 21)),
   (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat, pkToLeBytes (witnessPk 22))]

private def openFeedFields : List (Nat × List UInt8) :=
  [(0, u64ToLeBytes OracleAdapter.DISC_PYTH_V2), (OracleAdapter.PythOff.verLevel.toNat, [1]),
   (OracleAdapter.PythOff.feedId.toNat, pkToLeBytes (witnessPk 22)),
   (OracleAdapter.PythOff.price.toNat, u64ToLeBytes 100000000),
   (OracleAdapter.PythOff.conf.toNat, u64ToLeBytes 501),
   (OracleAdapter.PythOff.expo.toNat, u32ToLeBytes ((0 : UInt32) - 8)),
   (OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes 1000),
   (OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes 42)]

private def openMintFields : List (Nat × List UInt8) := [(44, [6]), (45, [1])]

private def openDexVaultFields : List (Nat × List UInt8) :=
  [(0, pkToLeBytes (witnessPk 7)), (32, pkToLeBytes openVaultPk), (64, u64ToLeBytes 1000000), (108, [1])]

private def openDestFields : List (Nat × List UInt8) :=
  [(0, pkToLeBytes (witnessPk 7)), (32, pkToLeBytes (witnessPk 2)), (108, [1])]

private abbrev openVaultAcct : ChainAcct :=
  { key := witnessPk 30, owner := witnessPk 100, lamports := 1,
    data := mkBytes PvOff.size.toNat openVaultFields, executable := false }

private abbrev openRecAcct : ChainAcct :=
  { key := witnessPk 1, owner := witnessPk 100, lamports := 1,
    data := mkBytes PvRecOff.size.toNat openRecFields, executable := false }

private abbrev openDestAcct : ChainAcct :=
  { key := witnessPk 3, owner := splTokenProgId, lamports := 1,
    data := mkBytes 165 openDestFields, executable := false }

private abbrev openDexAcct : ChainAcct :=
  { key := witnessPk 4, owner := witnessPk 10, lamports := 1,
    data := mkBytes Dex.size.toNat openDexFields, executable := false }

private abbrev openPflAcct : ChainAcct :=
  { key := witnessPk 5, owner := witnessPk 10, lamports := 1,
    data := mkBytes PflOff.size.toNat openPflFields, executable := false }

private abbrev openMintAcct : ChainAcct :=
  { key := witnessPk 7, owner := splTokenProgId, lamports := 1,
    data := mkBytes 82 openMintFields, executable := false }

private abbrev openDexVaultAcct : ChainAcct :=
  { key := openVaultPk, owner := splTokenProgId, lamports := 1,
    data := mkBytes 165 openDexVaultFields, executable := false }

private abbrev openMktAcct : ChainAcct :=
  { key := witnessPk 11, owner := witnessPk 10, lamports := 1,
    data := witnessMktData, executable := false }

private abbrev openAmmAcct : ChainAcct :=
  { key := witnessPk 12, owner := witnessPk 20, lamports := 1,
    data := mkBytes OracleAmmMatcher.AmmOff.size.toNat openAmmFields, executable := false }

private abbrev openFeedAcct : ChainAcct :=
  { key := witnessPk 13, owner := witnessPk 21, lamports := 1,
    data := mkBytes OracleAdapter.PythOff.minSize.toNat openFeedFields, executable := false }

private def openAcctsList : List ChainAcct :=
  [openVaultAcct, openRecAcct, openDestAcct, openDexAcct, openPflAcct,
   openMintAcct, openDexVaultAcct, openMktAcct, openAmmAcct, openFeedAcct]

private def openLookup : List ChainAcct → Pubkey → Option ChainAcct
  | [], _ => none
  | a :: rest, k => if k == a.key then some a else openLookup rest k

private theorem openLookup_key (l : List ChainAcct) (k : Pubkey) (a : ChainAcct)
    (h : openLookup l k = some a) : a.key = k := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    unfold openLookup at h
    by_cases hEq : (k == hd.key) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact (beq_iff_eq.mp hEq).symm
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

private theorem openLookup_mem (l : List ChainAcct) (k : Pubkey) (a : ChainAcct)
    (h : openLookup l k = some a) : a ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    unfold openLookup at h
    by_cases hEq : (k == hd.key) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact List.mem_cons_self
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private def openChain : Chain :=
  { accts := openLookup openAcctsList
    slot := 42
    unixTimestamp := 1000
    keysConsistent := fun k a ha => openLookup_key openAcctsList k a ha }

private def openMetas : List TxAccMeta :=
  [⟨witnessPk 30, true⟩, ⟨witnessPk 1, true⟩, ⟨witnessPk 2, true⟩, ⟨witnessPk 3, true⟩,
   ⟨witnessPk 4, true⟩, ⟨witnessPk 5, true⟩, ⟨openAuthPk, false⟩, ⟨witnessPk 7, false⟩,
   ⟨openVaultPk, true⟩, ⟨splTokenProgId, false⟩, ⟨witnessPk 10, false⟩, ⟨witnessPk 11, false⟩,
   ⟨witnessPk 12, false⟩, ⟨witnessPk 13, false⟩]

private def openIx : ByteArray := mkBytes 9 [(0, [3]), (1, u64ToLeBytes 100000)]

private theorem totalAccsBytes_le_of_bound (specs : List SerializedAccSpec) (B : Nat)
    (hB : ∀ sp ∈ specs, sp.dataLen.toNat ≤ B) (hBLt : B + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    totalAccsBytes specs ≤ specs.length * (B + ABI.accStrideRoundAdd.toNat) := by
  unfold totalAccsBytes
  induction specs with
  | nil => simp [accOffsetNat]
  | cons hd tl ih =>
    have hHd := hB hd List.mem_cons_self
    have hTl := ih fun s hs => hB s (List.mem_cons_of_mem _ hs)
    have hStep : hd.stride.toNat ≤ B + ABI.accStrideRoundAdd.toNat := by
      unfold SerializedAccSpec.stride
      split
      · have h8 : (8 : UInt64).toNat = 8 := rfl
        have hR : 8 ≤ ABI.accStrideRoundAdd.toNat := by decide
        omega
      · have hSum : (hd.dataLen + ABI.accStrideRoundAdd).toNat = hd.dataLen.toNat + ABI.accStrideRoundAdd.toNat :=
          u64_add_toNat_noWrap (by omega)
        have hAnd : ((hd.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
            (hd.dataLen + ABI.accStrideRoundAdd).toNat := by
          have := UInt64.toNat_and (hd.dataLen + ABI.accStrideRoundAdd) ABI.align8Mask
          rw [this]
          exact Nat.and_le_left
        omega
    simp only [accOffsetNat, List.length_cons, Nat.succ_mul]
    omega

private theorem txAccSpecs_dup_dataLen (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    {j : Nat} (hj : j < (txAccSpecs c wm sg).length)
    (hDup : ((txAccSpecs c wm sg)[j]'hj).isDup = true) :
    ((txAccSpecs c wm sg)[j]'hj).dataLen = 0 := by
  have hjW : j < wm.length := by rwa [txAccSpecs_length] at hj
  suffices ∀ (ms : List TxAccMeta) (seen : List Pubkey) (k : Nat) (hk : k < ms.length),
      ((txAccSpecsAux c wm sg seen ms)[k]'(txAccSpecsAux_length .. ▸ hk)).isDup = true →
      ((txAccSpecsAux c wm sg seen ms)[k]'(txAccSpecsAux_length .. ▸ hk)).dataLen = 0 from
    this wm [] j hjW hDup
  intro ms
  induction ms with
  | nil =>
    intro _ _ hk
    cases hk
  | cons hd tl ih =>
    intro seen k hk hD
    cases k with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero] at hD ⊢
      cases hF : findKeyIdx hd.key seen.reverse with
      | none =>
        simp only [hF] at hD
        cases hD
      | some _ => rfl
    | succ k' => exact ih (hd.key :: seen) k' (Nat.lt_of_succ_lt_succ hk) hD

private theorem witness_agaveTxBounds (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey)
    (hLen : wm.length ≤ 14)
    (hSzLe : ∀ m0 ∈ wm, (c.acctOrEmpty m0.key).data.size ≤ 1856) :
    AgaveTxBounds c wm sg openIx := by
  have hSpecLen (sp : SerializedAccSpec) (hsp : sp ∈ txAccSpecs c wm sg) : sp.dataLen.toNat ≤ 1856 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsp
    have hjW : j < wm.length := by rwa [txAccSpecs_length] at hj
    by_cases hDup : ((txAccSpecs c wm sg)[j]'hj).isDup = true
    · rw [txAccSpecs_dup_dataLen c wm sg hj hDup]
      decide
    · have hNd : ((txAccSpecs c wm sg)[j]'hj).isDup = false := Bool.eq_false_iff.mpr hDup
      have hDl := (txAccSpecs_nonDup_fields c wm sg hjW hNd).2.2.2.2.2.2
      have hSz := hSzLe (wm[j]'hjW) (List.getElem_mem hjW)
      rw [hDl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hSz
  refine ⟨by
      have hIxSz : openIx.size = 9 := mkBytes_size ..
      omega, fun m0 hm => ?_, ?_⟩
  · have h1 := hSzLe m0 hm
    have h2 : ABI.accStrideRoundAdd.toNat < 11000 := by decide
    omega
  · have hTot := totalAccsBytes_le_of_bound (txAccSpecs c wm sg) 1856 hSpecLen (by decide)
    have hSpL : (txAccSpecs c wm sg).length = wm.length := txAccSpecs_length c wm sg
    have hIxSz : openIx.size = 9 := mkBytes_size ..
    rw [hSpL] at hTot
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hAdd : ABI.accStrideRoundAdd.toNat < 11000 := by decide
    have hMul : wm.length * (1856 + ABI.accStrideRoundAdd.toNat) ≤ 14 * (1856 + 11000) :=
      Nat.mul_le_mul hLen (by omega)
    omega

private abbrev openSg : List Pubkey := [witnessPk 2]
private abbrev openPid : Pubkey := witnessPk 100
private abbrev openPay : UInt64 := 105000
private abbrev openReg : ProgramRegistry := fun k => if k == witnessPk 10 then some Core.dispatch else none
private abbrev openFb : VerifyCpiFullHandler := fun mem inv => (token2022CpiHandler mem inv, none)
private abbrev openCaller : Pubkey := witnessPk 101
private abbrev openStack : List Pubkey := []
private abbrev openLinked : List (List UInt8) := [pubkeyToBytes (witnessPk 10)]

private theorem open_lenM : 11 + 1 ≤ openMetas.length := by decide
private theorem open_lenEq : openMetas.length = 12 + 2 * 1 := by decide
private theorem open_slot : openChain.slot = 42 := rfl
private theorem open_ts : openChain.unixTimestamp = 1000 := rfl

private theorem open_acc (k : Pubkey) (a : ChainAcct) (h : openLookup openAcctsList k = some a) :
    openChain.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, openChain, h]

private theorem open_acc_none (k : Pubkey) (h : openLookup openAcctsList k = none) :
    openChain.acctOrEmpty k = emptyChainAcct k := by
  simp only [Chain.acctOrEmpty, openChain, h]
  rfl

private theorem open_A0 : openChain.acctOrEmpty (witnessPk 30) = openVaultAcct := open_acc _ _ rfl
private theorem open_A1 : openChain.acctOrEmpty (witnessPk 1) = openRecAcct := open_acc _ _ rfl
private theorem open_A2 : openChain.acctOrEmpty (witnessPk 2) = emptyChainAcct (witnessPk 2) := open_acc_none _ rfl
private theorem open_A3 : openChain.acctOrEmpty (witnessPk 3) = openDestAcct := open_acc _ _ rfl
private theorem open_A4 : openChain.acctOrEmpty (witnessPk 4) = openDexAcct := open_acc _ _ rfl
private theorem open_A5 : openChain.acctOrEmpty (witnessPk 5) = openPflAcct := open_acc _ _ rfl
private theorem open_A6 : openChain.acctOrEmpty openAuthPk = emptyChainAcct openAuthPk := open_acc_none _ rfl
private theorem open_A7 : openChain.acctOrEmpty (witnessPk 7) = openMintAcct := open_acc _ _ rfl
private theorem open_A8 : openChain.acctOrEmpty openVaultPk = openDexVaultAcct := open_acc _ _ rfl
private theorem open_A9 : openChain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId := open_acc_none _ rfl
private theorem open_A10 : openChain.acctOrEmpty (witnessPk 10) = emptyChainAcct (witnessPk 10) := open_acc_none _ rfl
private theorem open_A11 : openChain.acctOrEmpty (witnessPk 11) = openMktAcct := open_acc _ _ rfl
private theorem open_A12 : openChain.acctOrEmpty (witnessPk 12) = openAmmAcct := open_acc _ _ rfl
private theorem open_A13 : openChain.acctOrEmpty (witnessPk 13) = openFeedAcct := open_acc _ _ rfl

private theorem open_K0 (h : 0 < openMetas.length) : (openMetas[0]'h).key = witnessPk 30 := rfl
private theorem open_K1 (h : 1 < openMetas.length) : (openMetas[1]'h).key = witnessPk 1 := rfl
private theorem open_K5 (h : 5 < openMetas.length) : (openMetas[5]'h).key = witnessPk 5 := rfl
private theorem open_K10 (h : 10 < openMetas.length) : (openMetas[10]'h).key = witnessPk 10 := rfl
private theorem open_K11 (h : 11 < openMetas.length) : (openMetas[11]'h).key = witnessPk 11 := rfl
private theorem open_K12 (h : 12 < openMetas.length) : (openMetas[12]'h).key = witnessPk 12 := rfl
private theorem open_K13 (h : 13 < openMetas.length) : (openMetas[13]'h).key = witnessPk 13 := rfl

private theorem open_pref : Prefix (11 + 1) openChain openMetas openSg openIx openPid := by
  refine ⟨witness_agaveTxBounds openChain openMetas openSg (by decide) fun m0 hm => ?_, by decide⟩
  simp only [openMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [open_A0, mkBytes_size]
    decide
  · rw [open_A1, mkBytes_size]
    decide
  · rw [open_A2]
    decide
  · rw [open_A3, mkBytes_size]
    decide
  · rw [open_A4, mkBytes_size]
    decide
  · rw [open_A5, mkBytes_size]
    decide
  · rw [open_A6]
    decide
  · rw [open_A7, mkBytes_size]
    decide
  · rw [open_A8, mkBytes_size]
    decide
  · rw [open_A9]
    decide
  · rw [open_A10]
    decide
  · rw [open_A11, witnessMktData_size]
    decide
  · rw [open_A12, mkBytes_size]
    decide
  · rw [open_A13, mkBytes_size]
    decide

private theorem open_tag : byteArrayRead openIx 0 = 3 := by
  dsimp only [openIx]
  rw [mkBytes_read 9 _ 0 (by decide)]
  decide

private theorem open_ixReq : ixReq openIx = 100000 :=
  mkBytes_readU64 1 (by decide) 100000 (by decide)

private theorem open_ixSz : openIx.size = 9 := mkBytes_size ..

private theorem open_vaultRead :
    let V := PvVault.readBytes openVaultAcct.data
    V.magic = MAGIC_PVAULT ∧ V.percProg = witnessPk 10 ∧ V.portfolio = witnessPk 5 ∧
    V.totalShares = 1000000 ∧ V.delay = 0 ∧ V.totalPending = 0 ∧
    byteArrayReadPubkey openVaultAcct.data PvOff.dex.toNat = witnessPk 4 ∧
    byteArrayReadPubkey openVaultAcct.data PvOff.allowedMatcherProg.toNat = witnessPk 20 ∧
    byteArrayRead openVaultAcct.data PvOff.pdaBump.toNat = 255 ∧
    byteArrayReadU64 openVaultAcct.data PvOff.lockupSlots.toNat = 0 := by
  dsimp only [PvVault.readBytes]
  refine ⟨mkBytes_readU32 0 (by decide) MAGIC_PVAULT (by decide),
    mkBytes_readPubkey 8 (by decide) _ (by decide),
    mkBytes_readPubkey 72 (by decide) _ (by decide),
    mkBytes_readU64 152 (by decide) 1000000 (by decide),
    mkBytes_readU64 264 (by decide) 0 (by decide),
    mkBytes_readU64 296 (by decide) 0 (by decide),
    mkBytes_readPubkey PvOff.dex.toNat (by decide) _ (by decide),
    mkBytes_readPubkey PvOff.allowedMatcherProg.toNat (by decide) _ (by decide), ?_,
    mkBytes_readU64 PvOff.lockupSlots.toNat (by decide) 0 (by decide)⟩
  rw [mkBytes_read _ _ _ (by decide)]
  decide

private theorem open_recRead :
    let R := PvRec.readBytes openRecAcct.data
    R.magic = MAGIC_PVREC ∧ R.vault = witnessPk 30 ∧ R.owner = witnessPk 2 ∧
    R.shares = 500000 ∧ R.lastDeposit = 0 ∧ R.pending = 0 ∧ R.unlock = 0 ∧ R.exitCap = 0 := by
  dsimp only [PvRec.readBytes]
  exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PVREC (by decide),
    mkBytes_readPubkey 8 (by decide) _ (by decide),
    mkBytes_readPubkey 40 (by decide) _ (by decide),
    mkBytes_readU64 72 (by decide) 500000 (by decide),
    mkBytes_readU64 80 (by decide) 0 (by decide),
    mkBytes_readU64 88 (by decide) 0 (by decide),
    mkBytes_readU64 96 (by decide) 0 (by decide),
    mkBytes_readU64 120 (by decide) 0 (by decide)⟩

private theorem open_dexRead :
    let D := Dex.readBytes openDexAcct.data
    D.magic = MAGIC_DEX ∧ D.vaultBump = 254 ∧ D.decimals = 6 ∧ D.quoteMint = witnessPk 7 ∧
    D.vaultPda = openVaultPk ∧ D.vaultBalance = 1000000 ∧ D.totalCapital = 1000000 := by
  dsimp only [Dex.readBytes]
  refine ⟨mkBytes_readU32 0 (by decide) MAGIC_DEX (by decide), ?_, ?_,
    mkBytes_readPubkey 8 (by decide) _ (by decide),
    mkBytes_readPubkey 40 (by decide) _ (by decide),
    mkBytes_readU64 88 (by decide) 1000000 (by decide),
    mkBytes_readU64 96 (by decide) 1000000 (by decide)⟩
  · rw [mkBytes_read _ _ _ (by decide)]
    decide
  · rw [mkBytes_read _ _ _ (by decide)]
    decide

private theorem open_pflRead :
    let P := pflOf openChain (witnessPk 5)
    P.magic = MAGIC_PORTFOLIO ∧ P.totalLockedMm = 50000 ∧ P.dex = witnessPk 4 ∧
    P.owner = openAuthPk ∧ P.capital = 1000000 ∧ P.totalIm = 100000 ∧ P.matcherCtx = witnessPk 12 := by
  dsimp only [pflOf, PortfolioHeader.readBytes]
  rw [open_A5]
  exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PORTFOLIO (by decide),
    mkBytes_readU64 16 (by decide) 50000 (by decide),
    mkBytes_readPubkey 24 (by decide) _ (by decide),
    mkBytes_readPubkey 56 (by decide) _ (by decide),
    mkBytes_readU64 88 (by decide) 1000000 (by decide),
    mkBytes_readU64 104 (by decide) 100000 (by decide),
    mkBytes_readPubkey 112 (by decide) _ (by decide)⟩

private theorem open_L0 :
    let L := legOf (openChain.acctOrEmpty (witnessPk 5)) 0
    L.active = 1 ∧ L.side = SIDE_LONG ∧ L.postOracle = 1 ∧ L.bankruptMark = 0 ∧
    L.market = witnessPk 11 ∧ L.rawBasis = 1000000 ∧ L.entryK = K_ZERO ∧
    L.lastRefreshSlot = 42 ∧ L.cachedMm = 50000 ∧ L.cachedIm = 100000 ∧
    L.lockedMm = 50000 ∧ L.posPnl = 0 := by
  have hFit0 : portfolioLayout.slotOffNat 0 + Leg.size.toNat ≤ PflOff.size.toNat := by decide
  dsimp only
  rw [open_A5, legOf_eq]
  dsimp only [Leg.readBytes]
  refine ⟨?_, ?_, ?_, ?_,
    mkBytes_slice_readPubkey hFit0 Leg.marketOff.toNat (by decide) _ (by decide),
    mkBytes_slice_readU64 hFit0 Leg.rawBasisOff.toNat (by decide) 1000000 (by decide),
    mkBytes_slice_readU64 hFit0 Leg.entryKOff.toNat (by decide) K_ZERO (by decide),
    mkBytes_slice_readU64 hFit0 Leg.lastRefreshSlotOff.toNat (by decide) 42 (by decide),
    mkBytes_slice_readU64 hFit0 Leg.cachedMmOff.toNat (by decide) 50000 (by decide),
    mkBytes_slice_readU64 hFit0 Leg.cachedImOff.toNat (by decide) 100000 (by decide),
    mkBytes_slice_readU64 hFit0 Leg.lockedMmOff.toNat (by decide) 50000 (by decide),
    mkBytes_slice_readU64 hFit0 Leg.posPnlOff.toNat (by decide) 0 (by decide)⟩
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide

private theorem open_restLegs (i : Nat) (hi : i < 8) (hNz : i ≠ 0) :
    (legOf (openChain.acctOrEmpty (witnessPk 5)) i).active = 0 := by
  rw [open_A5, legOf_eq]
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by
    change 144 + i * 104 + 0 < 976
    omega)]
  have hZ : ∀ x : Fin 7, putFieldList openPflFields (144 + (x.val + 1) * 104 + 0) = 0 := by decide
  change putFieldList openPflFields (144 + i * 104 + 0) = 0
  simpa only [show i - 1 + 1 = i by omega] using hZ ⟨i - 1, by omega⟩

private theorem open_mktRead :
    let M := Market.readBytes (openChain.acctOrEmpty (witnessPk 11)).data
    M.magic = MAGIC_MARKET ∧ M.status = STATUS_ACTIVE ∧ M.dex = witnessPk 4 ∧ M.marketId = 1 ∧
    M.lastOracleSlot = 42 ∧ M.markPrice = 1000000 ∧ M.kLong = K_ZERO ∧ M.oiLong = 1000000 ∧
    M.rawBasisLong = 1000000 ∧ M.mmBps = 500 ∧ M.imBps = 1000 ∧ M.minMm = 1000 := by
  dsimp only [Market.readBytes]
  rw [open_A11]
  dsimp only [witnessMktData]
  refine ⟨mkBytes_readU32 Market.magicOff.toNat (by decide) MAGIC_MARKET (by decide), ?_,
    mkBytes_readPubkey Market.dexOff.toNat (by decide) _ (by decide),
    mkBytes_readU64 Market.marketIdOff.toNat (by decide) 1 (by decide),
    mkBytes_readU64 Market.lastOracleSlotOff.toNat (by decide) 42 (by decide),
    mkBytes_readU64 Market.markPriceOff.toNat (by decide) 1000000 (by decide),
    mkBytes_readU64 Market.kLongOff.toNat (by decide) K_ZERO (by decide),
    mkBytes_readU64 Market.oiLongOff.toNat (by decide) 1000000 (by decide),
    mkBytes_readU64 Market.rawBasisLongOff.toNat (by decide) 1000000 (by decide),
    mkBytes_readU64 Market.mmBpsOff.toNat (by decide) 500 (by decide),
    mkBytes_readU64 Market.imBpsOff.toNat (by decide) 1000 (by decide),
    mkBytes_readU64 Market.minMmOff.toNat (by decide) 1000 (by decide)⟩
  rw [mkBytes_read _ _ _ (by decide)]
  decide

private theorem open_openLegs : ∀ i < 8, let L := legOf (openChain.acctOrEmpty (openMetas[5]'(by decide)).key) i
    L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenCoreLegFresh openChain openMetas 1 open_lenM L := by
  intro i hi L hAct hSide
  by_cases hi0 : i = 0
  · subst hi0
    have hL0 := open_L0
    have hMkt := open_mktRead
    unfold OpenCoreLegFresh
    dsimp only [L]
    rw [open_K5, open_K10]
    generalize hLDef : legOf (openChain.acctOrEmpty (witnessPk 5)) 0 = L0 at hL0 ⊢
    rw [hL0.2.2.2.2.1]
    generalize hMDef : Market.readBytes (openChain.acctOrEmpty (witnessPk 11)).data = M at hMkt ⊢
    refine ⟨hL0.2.2.2.2.2.2.2.1, hL0.2.2.2.1, by
      rw [hL0.2.2.2.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.2.1]
      decide, ⟨⟨0, by decide⟩, rfl⟩, by
        rw [open_A11], by
        rw [open_A11]
        exact witnessMktData_size,
      hMkt.1, ?_, fun _ => hL0.2.2.1, ?_, ?_⟩
    · simp only [Percolator.Core.Kernels.Specs.kSideOf, hL0.2.1, hL0.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.1,
        beq_self_eq_true, ↓reduceIte]
    · simp only [MarginReady, effNat, oiOf, rawOf, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
        hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.1,
        hMkt.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      decide
    · simp only [effNat, oiOf, rawOf, marginReqNat, adlDustNat, newMarginNat, marginAdlFloorNat,
        hL0.2.1, hL0.2.2.2.2.2.1, hL0.2.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.1,
        hMkt.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.2.2.2.1, hMkt.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
      decide
  · dsimp only [L] at hAct
    rw [open_K5] at hAct
    exact absurd (open_restLegs i hi hi0) hAct

private theorem open_splTransfer {pay : UInt64} (hLe : pay.toNat ≤ 1000000) :
    SplTransferFacts openDexVaultAcct openMintAcct openDestAcct (witnessPk 7) openVaultPk pay
      (Dex.readBytes openDexAcct.data).decimals := by
  rw [open_dexRead.2.2.1]
  refine ⟨rfl, rfl, rfl, mkBytes_size .., mkBytes_size .., mkBytes_size ..,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      unfold ChainAcct.splState
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      unfold ChainAcct.splState
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey 0 (by decide) _ (by decide),
    mkBytes_readPubkey 0 (by decide) _ (by decide),
    mkBytes_readU32 109 (by decide) 0 (by decide),
    mkBytes_readU32 109 (by decide) 0 (by decide),
    mkBytes_readPubkey 32 (by decide) _ (by decide),
    Or.inl (by
      unfold ChainAcct.splDelegateOpt
      rw [mkBytes_readU32 72 (by decide) 0 (by decide)]
      decide),
    by
      unfold ChainAcct.splAmount
      rw [mkBytes_readU64 64 (by decide) 1000000 (by decide)]
      exact hLe,
    by
      unfold ChainAcct.splAmount
      rw [mkBytes_readU64 64 (by decide) 0 (by decide)]
      change 0 + pay.toNat < 2 ^ 64
      omega,
    rfl, rfl⟩

private theorem open_pnlSum0 : TypedChainComposition.legSum Leg.posPnl (openChain.acctOrEmpty (witnessPk 5)) = 0 := by
  unfold TypedChainComposition.legSum
  have hZ (i : Nat) (hi : i < 8) :
      (if (legOf (openChain.acctOrEmpty (witnessPk 5)) i).active = 0 then 0
        else (legOf (openChain.acctOrEmpty (witnessPk 5)) i).posPnl.toNat) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      rw [open_L0.2.2.2.2.2.2.2.2.2.2.2]
      split
      · rfl
      · rfl
    · rw [ite_eq_left (open_restLegs i hi hi0)]
  rw [show List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hZ 0 (by decide), hZ 1 (by decide), hZ 2 (by decide), hZ 3 (by decide),
    hZ 4 (by decide), hZ 5 (by decide), hZ 6 (by decide), hZ 7 (by decide)]
  rfl

private theorem witness_take11_get {wm : List TxAccMeta} (hLen : 11 ≤ wm.length)
    (hTake : wm.take 11 = openMetas.take 11) (j : Nat) (hj : j < 11) :
    wm[j]'(by omega) = openMetas[j]'(by
      have hOL : openMetas.length = 14 := rfl
      omega) := by
  have hOL : openMetas.length = 14 := rfl
  have h1 : (wm.take 11)[j]'(by
      rw [List.length_take]
      omega) =
      (openMetas.take 11)[j]'(by
      rw [List.length_take]
      omega) := by simp only [hTake]
  simpa only [List.getElem_take] using h1

private theorem witness_take11_wr {wm : List TxAccMeta} (hLen : 11 ≤ wm.length)
    (hTake : wm.take 11 = openMetas.take 11) (j : Nat) (hj : j < 11)
    (hW : (openMetas[j]'(by
      have hOL : openMetas.length = 14 := rfl
      omega)).isWritable = true) :
    metaIsWritable wm (wm[j]'(by omega)).key = true := by
  unfold metaIsWritable
  exact List.any_eq_true.mpr ⟨wm[j]'(by omega), List.getElem_mem (by omega),
    (Bool.and_eq_true _ _).mpr ⟨beq_self_eq_true _,
      (congrArg TxAccMeta.isWritable (witness_take11_get hLen hTake j hj)).trans hW⟩⟩

private theorem witness_base (c : Chain) (wm : List TxAccMeta) (m : Nat) (hLenM : 11 + m ≤ wm.length)
    (hSlot : c.slot = 42) (hTake : wm.take 11 = openMetas.take 11)
    (hA0 : c.acctOrEmpty (witnessPk 30) = openVaultAcct)
    (hA1 : c.acctOrEmpty (witnessPk 1) = openRecAcct)
    (hPflOwn : (c.acctOrEmpty (witnessPk 5)).owner = witnessPk 10)
    (hPflSz : (c.acctOrEmpty (witnessPk 5)).data.size = PflOff.size.toNat)
    (hPflMag : (pflOf c (witnessPk 5)).magic = MAGIC_PORTFOLIO)
    (hPflCap : (pflOf c (witnessPk 5)).capital = 1000000)
    (hPflLk : (pflOf c (witnessPk 5)).totalLockedMm.toNat ≤ 50000) :
    VaultWithdrawBase c wm openSg openIx openPid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) := by
  have h11 : 11 ≤ wm.length := by omega
  have hK (j : Nat) (hj : j < 11) := congrArg TxAccMeta.key (witness_take11_get h11 hTake j hj)
  have hK0 : (wm[0]'(by omega)).key = witnessPk 30 := hK 0 (by decide)
  have hK1 : (wm[1]'(by omega)).key = witnessPk 1 := hK 1 (by decide)
  have hK2 : (wm[2]'(by omega)).key = witnessPk 2 := hK 2 (by decide)
  have hK4 : (wm[4]'(by omega)).key = witnessPk 4 := hK 4 (by decide)
  have hK5 : (wm[5]'(by omega)).key = witnessPk 5 := hK 5 (by decide)
  have hK9 : (wm[9]'(by omega)).key = splTokenProgId := hK 9 (by decide)
  have hK10 : (wm[10]'(by omega)).key = witnessPk 10 := hK 10 (by decide)
  have hWr := witness_take11_wr h11 hTake
  exact
    { ixLen := by
        rw [open_ixSz]
        decide
      signed := by
        rw [hK2]
        exact List.mem_cons_self
      wrVault := hWr 0 (by decide) rfl
      wrRec := hWr 1 (by decide) rfl
      wrOwner := hWr 2 (by decide) rfl
      vaultOwner := by rw [hK0, hA0]
      vaultSize := by
        rw [hK0, hA0]
        exact mkBytes_size ..
      vaultMagic := by
        rw [hK0, vaultOf, hA0]
        exact open_vaultRead.1
      vaultPerc := by
        rw [hK0, hK10, vaultOf, hA0]
        exact open_vaultRead.2.1
      vaultDex := by
        rw [hK0, hK4, hA0]
        exact open_vaultRead.2.2.2.2.2.2.1
      tokProg := Or.inl hK9
      recOwner := by rw [hK1, hA1]
      recSize := by
        rw [hK1, hA1]
        exact mkBytes_size ..
      recMagic := by
        rw [hK1, recOf, hA1]
        exact open_recRead.1
      recVault := by
        rw [hK1, hK0, recOf, hA1]
        exact open_recRead.2.1
      recHolder := by
        rw [hK1, hK2, recOf, hA1]
        exact open_recRead.2.2.1
      vaultPfl := by
        rw [hK0, hK5, vaultOf, hA0]
        exact open_vaultRead.2.2.1
      pflOwner := by rw [hK5, hK10, hPflOwn]
      pflSize := by rw [hK5, hPflSz]
      pflMagic := by rw [hK5, hPflMag]
      lockupFit := by
        rw [hK0, hK1, recOf, hA0, hA1, open_recRead.2.2.2.2.1, open_vaultRead.2.2.2.2.2.2.2.2.2]
        decide
      lockupDone := by
        rw [hK0, hK1, recOf, hA0, hA1, open_recRead.2.2.2.2.1, open_vaultRead.2.2.2.2.2.2.2.2.2, hSlot]
        decide
      sameSlotOk := Or.inr (by
        rw [hK1, recOf, hA1, open_recRead.2.2.2.2.1, hSlot]
        decide)
      pendCover := by
        rw [hK0, hK1, vaultOf, recOf, hA0, hA1, open_ixReq, open_recRead.2.2.2.2.2.1, open_vaultRead.2.2.2.2.2.1]
        decide
      burnPos := by
        rw [open_ixReq]
        decide
      totCover := by
        rw [hK0, hK1, vaultOf, recOf, hA0, hA1, open_recRead.2.2.2.1, open_vaultRead.2.2.2.1]
        decide
      deadKeep := by
        rw [hK0, vaultOf, hA0, open_vaultRead.2.2.2.1, open_ixReq]
        decide
      capFit := by
        rw [hK5, hPflCap]
        change 1000000 + _ < 2 ^ 64
        omega
      liveFit := by
        rw [hK0, hK5, vaultOf, hA0, open_ixReq, hPflCap, open_vaultRead.2.2.2.1]
        have hAdd : ((1000000 : UInt64) + (pflOf c (witnessPk 5)).totalLockedMm).toNat =
            1000000 + (pflOf c (witnessPk 5)).totalLockedMm.toNat := u64_add_toNat_noWrap (by
          change 1000000 + _ < 2 ^ 64
          omega)
        rw [hAdd]
        change 100000 * _ / 1000000 < 2 ^ 64
        omega
      capQuotFit := by
        dsimp only
        rw [hK0, hK1, vaultOf, recOf, hA0, hA1, open_vaultRead.2.2.2.2.1, open_recRead.2.2.2.1,
          open_ixReq, open_recRead.2.2.2.2.2.1, open_recRead.2.2.2.2.2.2.2]
        decide }

private theorem witness_ledger {c : Chain} {wm : List TxAccMeta} {m : Nat}
    (S : Prefix (11 + m) c wm openSg openIx openPid) (hLenM : 11 + m ≤ wm.length)
    (pay : UInt64) (hPayLe : pay.toNat ≤ 1000000)
    (hTake : wm.take 11 = openMetas.take 11)
    (hA0 : c.acctOrEmpty (witnessPk 30) = openVaultAcct)
    (hA3 : c.acctOrEmpty (witnessPk 3) = openDestAcct)
    (hA4 : c.acctOrEmpty (witnessPk 4) = openDexAcct)
    (hA6 : c.acctOrEmpty openAuthPk = emptyChainAcct openAuthPk)
    (hA7 : c.acctOrEmpty (witnessPk 7) = openMintAcct)
    (hA8 : c.acctOrEmpty openVaultPk = openDexVaultAcct)
    (hA9 : c.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId)
    (hTrailMax : ∀ k : Fin m, (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hPflNonExec : (c.acctOrEmpty (witnessPk 5)).executable = false)
    (hPflDex : (pflOf c (witnessPk 5)).dex = witnessPk 4)
    (hPflOwn : (pflOf c (witnessPk 5)).owner = openAuthPk)
    (hPflCap : (pflOf c (witnessPk 5)).capital = 1000000)
    (hExitGate : (pflOf c (witnessPk 5)).totalIm = 0 ∨
      (pflOf c (witnessPk 5)).totalIm ≤
        ((pflOf c (witnessPk 5)).capital - pay + (pflOf c (witnessPk 5)).totalLockedMm) / 5)
    (hMktCnt : m = (if ((pflOf c (witnessPk 5)).totalIm == 0) = true then UInt64.ofNat wm.length - 11
      else (UInt64.ofNat wm.length - 12) >>> 1).toNat)
    (hMktLim : m ≤ MAX_LEGS.toNat)
    (hFresh : CollatFreshFor c wm m hLenM) :
    VaultCoreLedger S hLenM openStack openLinked pay := by
  have h11 : 11 ≤ wm.length := by omega
  have hK (j : Nat) (hj : j < 11) := congrArg TxAccMeta.key (witness_take11_get h11 hTake j hj)
  have hK0 : (wm[0]'(by omega)).key = witnessPk 30 := hK 0 (by decide)
  have hK2 : (wm[2]'(by omega)).key = witnessPk 2 := hK 2 (by decide)
  have hK3 : (wm[3]'(by omega)).key = witnessPk 3 := hK 3 (by decide)
  have hK4 : (wm[4]'(by omega)).key = witnessPk 4 := hK 4 (by decide)
  have hK5 : (wm[5]'(by omega)).key = witnessPk 5 := hK 5 (by decide)
  have hK6 : (wm[6]'(by omega)).key = openAuthPk := hK 6 (by decide)
  have hK7 : (wm[7]'(by omega)).key = witnessPk 7 := hK 7 (by decide)
  have hK8 : (wm[8]'(by omega)).key = openVaultPk := hK 8 (by decide)
  have hK9 : (wm[9]'(by omega)).key = splTokenProgId := hK 9 (by decide)
  have hK10 : (wm[10]'(by omega)).key = witnessPk 10 := hK 10 (by decide)
  have hWr := witness_take11_wr h11 hTake
  exact
    { noReentry := List.not_mem_nil
      directToken := by decide
      tokenProg := hK9
      wrDest := hWr 3 (by decide) rfl
      wrDex := hWr 4 (by decide) rfl
      wrPfl := hWr 5 (by decide) rfl
      wrDexVault := hWr 8 (by decide) rfl
      authMax := by
        rw [hK6, hA6]
        decide
      tokenMax := by
        rw [hK9, hA9]
        decide
      trailMax := hTrailMax
      authPda := by
        rw [hK0, hK6, hA0, open_vaultRead.2.2.2.2.2.2.2.2.1]
        exact openAuthPk_valid.1
      authCurve := by
        rw [hK6]
        exact openAuthPk_valid.2
      dexOwner := by rw [hK4, hK10, hA4]
      dexNonExec := by rw [hK4, hA4]
      dexSize := by
        rw [hK4, hA4]
        exact mkBytes_size ..
      dexMagic := by
        rw [hK4, hA4]
        exact open_dexRead.1
      dexMint := by
        rw [hK4, hK7, hA4]
        exact open_dexRead.2.2.2.1
      dexVault := by
        rw [hK4, hK8, hA4]
        exact open_dexRead.2.2.2.2.1
      dexTotalCap := by
        rw [hK4, hA4, open_dexRead.2.2.2.2.2.2]
        exact UInt64.le_iff_toNat_le.mpr hPayLe
      dexBalance := by
        rw [hK4, hA4, open_dexRead.2.2.2.2.2.1]
        exact UInt64.le_iff_toNat_le.mpr hPayLe
      pflNonExec := by rw [hK5, hPflNonExec]
      pflDex := by rw [hK5, hK4, hPflDex]
      pflOwner := by rw [hK5, hK6, hPflOwn]
      pflCapital := by
        rw [hK5, hPflCap]
        exact UInt64.le_iff_toNat_le.mpr hPayLe
      pflExitGate := by
        rw [hK5]
        exact hExitGate
      destOwner := by
        rw [hK3, hK2, hA3]
        exact mkBytes_readPubkey 32 (by decide) _ (by decide)
      transfer := by
        rw [hK8, hK7, hK3, hK4, hA8, hA7, hA3, hA4]
        exact open_splTransfer hPayLe
      vaultPda := by
        rw [hK4, hK10, hK8, hA4, open_dexRead.2.1]
        exact openVaultPk_valid.1
      vaultCurve := by
        rw [hK8]
        exact openVaultPk_valid.2
      mktCountEq := by
        rw [hK5]
        exact hMktCnt
      mktLimit := hMktLim
      collatFresh := hFresh }

private theorem witness_settled_of_base
    (c : Chain) (wm : List TxAccMeta) (m : Nat) (hLenM : 11 + m ≤ wm.length) (pay : UInt64)
    (S : Prefix (11 + m) c wm openSg openIx openPid)
    (base : VaultWithdrawBase c wm openSg openIx openPid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLe : ixReq openIx ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelay0 : (vaultOf c (wm[0]'(by omega)).key).delay = 0)
    (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key openIx)
    (hPartial : ixReq openIx < (recOf c (wm[1]'(by omega)).key).shares)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM openStack openLinked pay)
    (cfg : Registered (wm[10]'(by omega)).key openReg openFb openCaller openStack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ openLinked)
    (clkReady : VaultClockReady c wm m hLenM) :
    WithdrawSettled c wm openSg openIx openPid hLenM (linkedCore openReg 1 openFb (openCaller :: openStack) openLinked)
      openLinked pay :=
  withdrawVault_cpi_settled (m := m) S hLenM open_tag
    (vaultWithdrawLocal_enabled_of_base (m := m) S hLenM base hBurnLe (Or.inl hDelay0))
    posPay hPayEq hPartial funded ledger cfg member clkReady (by decide)

private theorem open_base :
    VaultWithdrawBase openChain openMetas openSg openIx openPid
      (Nat.le_trans (Nat.le_add_right 11 1) open_lenM) :=
  witness_base openChain openMetas 1 open_lenM rfl rfl open_A0 open_A1
    (by rw [open_A5])
    (by
      rw [open_A5]
      exact mkBytes_size ..)
    open_pflRead.1 open_pflRead.2.2.2.2.1
    (by
      rw [open_pflRead.2.1]
      decide)

private theorem open_payEq :
    openPay = vaultWithdrawPayout openChain (openMetas[0]'(by decide)).key
      (openMetas[1]'(by decide)).key (openMetas[5]'(by decide)).key openIx := by
  unfold vaultWithdrawPayout
  rw [open_K0, open_K1, open_K5, vaultOf, recOf, open_A0, open_A1, open_ixReq, open_vaultRead.2.2.2.1,
    open_vaultRead.2.2.2.2.1, open_recRead.2.2.2.1, open_recRead.2.2.2.2.2.1, open_recRead.2.2.2.2.2.2.2,
    open_pflRead.2.2.2.2.1, open_pflRead.2.1]
  decide

private theorem open_funded : LedgerFunds openChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := openLookup_mem openAcctsList k a ha
    simp only [openAcctsList, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · exfalso
    have hm := openLookup_mem openAcctsList k a ha
    simp only [openAcctsList, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hSz165 := hNat.2.1
    have hNatNz := hNat.2.2
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (witnessMktData_size ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)

private theorem open_ledger : VaultCoreLedger open_pref open_lenM openStack openLinked openPay :=
  witness_ledger open_pref open_lenM openPay (by decide) rfl open_A0 open_A3 open_A4 open_A6 open_A7 open_A8 open_A9
    (fun k => by
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hk0
      dsimp only
      rw [open_K11, open_A11, witnessMktData_size]
      decide)
    (by rw [open_A5]) open_pflRead.2.2.1 open_pflRead.2.2.2.1 open_pflRead.2.2.2.2.1
    (Or.inr (by
      rw [open_pflRead.2.2.2.2.2.1, open_pflRead.2.2.2.2.1, open_pflRead.2.1]
      decide))
    (by
      rw [open_pflRead.2.2.2.2.2.1]
      decide)
    (by decide)
    (collatFresh_of_open open_lenM (by
      rw [open_K5, open_A5]
      exact mkBytes_size ..) open_openLegs)

/-- Explicit non-vacuity witness (`#243`): concrete open portfolio (`m = 1`, active nonflat long
    leg 0 with `rawBasis = 1_000_000`, `lastRefreshSlot = c.slot = 42`, fresh trailing Core market
    at slot 11) satisfying `CollatFreshFor c wm 1 hLenM`, derived directly from `open_ledger`. -/
theorem collatFresh_open_witness :
    ∃ (c : Chain) (wm : List TxAccMeta) (hLenM : 11 + 1 ≤ wm.length),
      let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) 0
      L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.lastRefreshSlot = c.slot ∧
      CollatFreshFor c wm 1 hLenM :=
  ⟨openChain, openMetas, open_lenM,
    by
      rw [open_K5, open_L0.1]
      decide,
    by
      rw [open_K5, open_L0.2.1]
      decide,
    by
      rw [open_K5]
      exact open_L0.2.2.2.2.2.2.2.1,
    open_ledger.collatFresh⟩

private theorem open_cfg : Registered (openMetas[10]'(by decide)).key openReg openFb openCaller openStack :=
  { dispatch := by
      rw [open_K10]
      simp [openReg]
    not22 := by
      rw [open_K10]
      decide
    covered := fun k hk => by
      rw [open_K10] at hk
      have hNe : (k == witnessPk 10) = false := beq_false_of_ne fun he => hk (he ▸ List.mem_cons_self)
      simp only [openReg, hNe, Bool.false_eq_true, ↓reduceIte]
    token := by
      rw [open_K10]
      decide
    system := by
      rw [open_K10]
      decide
    policy := token2022CpiHandler_satisfies_cpiPolicyAgave _ }

private theorem open_ammRead :
    let d := (openChain.acctOrEmpty (witnessPk 12)).data
    let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat
    byteArrayRead d OracleAmmMatcher.AmmOff.allowedCount.toNat = 1 ∧
    byteArrayReadU64 d OracleAmmMatcher.AmmOff.allowedMarkets.toNat = 1 ∧
    byteArrayRead d (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat) = OracleAdapter.FEED_PYTH_V2 ∧
    byteArrayRead d (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat) = 1 ∧
    byteArrayReadU64 d (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat) = 100 ∧
    byteArrayReadU64 d (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat) = 500 ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat) = witnessPk 13 ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat) = witnessPk 21 ∧
    byteArrayReadPubkey d (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat) = witnessPk 22 := by
  dsimp only
  rw [open_A12]
  refine ⟨by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readU64 _ (by decide) 1 (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readU64 _ (by decide) 100 (by decide),
    mkBytes_readU64 _ (by decide) 500 (by decide),
    mkBytes_readPubkey _ (by decide) (witnessPk 13) (by decide),
    mkBytes_readPubkey _ (by decide) (witnessPk 21) (by decide),
    mkBytes_readPubkey _ (by decide) (witnessPk 22) (by decide)⟩

private theorem open_feedRead :
    let d := (openChain.acctOrEmpty (witnessPk 13)).data
    byteArrayReadU64 d 0 = OracleAdapter.DISC_PYTH_V2 ∧
    byteArrayRead d OracleAdapter.PythOff.verLevel.toNat = 1 ∧
    byteArrayReadPubkey d OracleAdapter.PythOff.feedId.toNat = witnessPk 22 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.price.toNat = 100000000 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.conf.toNat = 501 ∧
    byteArrayReadU32 d OracleAdapter.PythOff.expo.toNat = (0 : UInt32) - 8 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.publishTime.toNat = 1000 ∧
    byteArrayReadU64 d OracleAdapter.PythOff.postedSlot.toNat = 42 := by
  dsimp only
  rw [open_A13]
  exact ⟨mkBytes_readU64 0 (by decide) OracleAdapter.DISC_PYTH_V2 (by decide),
    by
      rw [mkBytes_read _ _ _ (by decide)]
      decide,
    mkBytes_readPubkey OracleAdapter.PythOff.feedId.toNat (by decide) (witnessPk 22) (by decide),
    mkBytes_readU64 _ (by decide) 100000000 (by decide),
    mkBytes_readU64 _ (by decide) 501 (by decide),
    mkBytes_readU32 OracleAdapter.PythOff.expo.toNat (by decide) ((0 : UInt32) - 8) (by decide),
    mkBytes_readU64 _ (by decide) 1000 (by decide),
    mkBytes_readU64 _ (by decide) 42 (by decide)⟩

private theorem open_spot : ∀ k : Fin 1, MarketSpotReady openChain openMetas 1 open_lenM open_lenEq k := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hk0
  have hAmm := open_ammRead
  have hFd := open_feedRead
  refine ⟨?_, fun _ j hj => by
    have hFin : ∀ x : Fin 13,
        (openMetas[x.val]'(Nat.lt_trans x.isLt (by decide))).key ≠ witnessPk 13 := by decide
    exact hFin ⟨j, hj⟩⟩
  dsimp only [Percolator.Vault.CrossAudit.AuditMarketSpotReady]
  rw [open_K0, open_K10, open_K11, open_K12, open_K13]
  refine ⟨by rw [open_A11], by
      rw [open_A11]
      exact witnessMktData_size, open_mktRead.1, by
      rw [open_A0]
      exact open_mktRead.2.2.1.trans open_vaultRead.2.2.2.2.2.2.1.symm, Or.inr (Or.inr ?_)⟩
  refine ⟨open_mktRead.2.1, ?_, ?_, ⟨⟨0, ?_⟩, ?_, fun j hj => by
    change j < 0 at hj
    omega, ?_⟩⟩
  · rw [hAmm.1]
    decide
  · rw [hAmm.1]
    decide
  · rw [hAmm.1]
    decide
  · dsimp only
    rw [Nat.zero_mul, Nat.add_zero, hAmm.2.1, open_mktRead.2.2.2.1]
  · dsimp only
    rw [Nat.zero_mul, Nat.add_zero]
    refine ⟨hAmm.2.2.1, fun _ => hFd.2.2.1.trans hAmm.2.2.2.2.2.2.2.2.symm,
      hAmm.2.2.2.2.2.2.1.symm,
      by rw [open_A13, hAmm.2.2.2.2.2.2.2.1],
      by
        rw [open_A13, mkBytes_size]
        decide,
      hFd.1,
      by rw [hFd.2.1],
      by
        rw [hFd.2.2.2.1]
        decide,
      by
        rw [hFd.2.2.2.1]
        decide,
      by
        rw [hFd.2.2.2.2.2.2.1]
        decide,
      by
        rw [open_ts]
        decide,
      Or.inl ⟨by
          rw [hFd.2.2.2.2.2.2.1, open_ts]
          decide,
        by
          rw [hFd.2.2.2.2.2.2.1, hAmm.2.2.2.2.1, open_ts]
          decide⟩,
      by
        rw [hFd.2.2.2.2.2.2.2, open_slot]
        decide,
      1000000, 6, ?_, by
        rw [hAmm.2.2.2.2.2.1]
        decide,
      by
        rw [hAmm.2.2.2.2.2.1]
        decide,
      open_mktRead.2.2.2.2.2.1⟩
    rw [hFd.2.2.2.1, hFd.2.2.2.2.1, hFd.2.2.2.2.2.1]
    unfold pythScaleOk
    have hPow2 : OracleAdapter.pow10Loop 1 (((0 : UInt32) - ((0 : UInt32) - 8)).toUInt64 - 6) = 100 := by
      simp [OracleAdapter.pow10Loop]
    simp only [hPow2]
    decide

private theorem open_clkReady : VaultClockReady openChain openMetas 1 open_lenM :=
  VaultClockReady.of_open open_lenM
    (by
      rw [open_K5, open_pflRead.2.2.2.2.2.1]
      decide)
    (by decide) (by decide) open_lenEq open_openLegs
    (by
      rw [open_K5, open_pnlSum0]
      decide)
    (by
      rw [open_K5, open_pflRead.2.2.2.2.1, open_pflRead.2.1]
      decide)
    (by
      rw [open_K5, open_pflRead.2.2.2.2.1, open_pflRead.2.1, open_pnlSum0]
      decide)
    (fun j hj => by
      rw [open_K12]
      have hFin : ∀ x : Fin 12,
          (openMetas[x.val]'(Nat.lt_trans x.isLt (by decide))).key ≠ witnessPk 12 := by decide
      exact hFin ⟨j, hj⟩)
    (by
      rw [open_K5, open_K12]
      exact open_pflRead.2.2.2.2.2.2.symm)
    (by
      rw [open_K0, open_K12, open_A0, open_A12, open_vaultRead.2.2.2.2.2.2.2.1])
    (by
      rw [open_K12, open_A12]
      exact mkBytes_size ..)
    (by
      rw [open_K12, open_A12]
      exact mkBytes_readU32 0 (by decide) MAGIC_MRET (by decide))
    open_spot

/-- Concrete non-vacuity witness (`#244`, `#230`, `#246`): instantiates `withdrawVault_cpi_settled`
    directly on a concrete open-portfolio serialized state (`m = 1`, `wm.length = 14`, non-zero
    vault pubkey `witnessPk 30`, active non-flat fresh long leg 0 with `rawBasis = 1_000_000`,
    `lastRefreshSlot = c.slot = 42`, live `STATUS_ACTIVE` Core market + feed-id-pinned
    (`flags &&& 1 = 1`) live r16 `expo = -8` Pyth V2 aligned spot feed with non-zero confidence,
    real kernel-checked SHA-256 + Ed25519 off-curve PDAs, positive payout `pay = 105_000`). -/
theorem withdrawVault_cpi_settled_open_witness :
    ∃ (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
      (hLenM : 11 + 1 ≤ wm.length) (pay : UInt64)
      (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler)
      (caller : Pubkey) (stack : List Pubkey) (linked : List (List UInt8)),
      let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) 0
      (wm[0]'(by omega)).key ≠ ⟨0, 0, 0, 0⟩ ∧
      L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis ∧ L.lastRefreshSlot = c.slot ∧
      (∃ (h13 : 13 < wm.length),
        (byteArrayRead (c.acctOrEmpty (wm[12]'(by omega)).key).data
          (OracleAmmMatcher.AmmOff.slotsBase.toNat + OracleAmmMatcher.AmmSlotOff.flags.toNat) &&& 1) = 1 ∧
        byteArrayReadU32 (c.acctOrEmpty (wm[13]'h13).key).data OracleAdapter.PythOff.expo.toNat =
          (0 : UInt32) - 8) ∧
      0 < pay ∧
      WithdrawSettled c wm sg ix pid hLenM (linkedCore reg (d + 1) fb (caller :: stack) linked) linked pay := by
  refine ⟨openChain, openMetas, openSg, openIx, openPid, open_lenM, openPay, openReg, 0, openFb,
    openCaller, openStack, openLinked,
    by
      rw [open_K0]
      decide,
    by
      rw [open_K5, open_L0.1]
      decide,
    by
      rw [open_K5, open_L0.2.1]
      decide,
    by
      rw [open_K5, open_L0.2.2.2.2.2.1]
      decide,
    by
      rw [open_K5]
      exact open_L0.2.2.2.2.2.2.2.1,
    ⟨by decide,
      by
        rw [open_K12, open_ammRead.2.2.2.1]
        decide,
      by
        rw [open_K13]
        exact open_feedRead.2.2.2.2.2.1⟩,
    by decide, ?_⟩
  exact witness_settled_of_base openChain openMetas 1 open_lenM openPay open_pref open_base
    (by
      rw [open_K1, recOf, open_A1, open_ixReq, open_recRead.2.2.2.1]
      decide)
    (by
      rw [open_K0, vaultOf, open_A0]
      exact open_vaultRead.2.2.2.2.1)
    (by decide) open_payEq
    (by
      rw [open_K1, recOf, open_A1, open_ixReq, open_recRead.2.2.2.1]
      decide)
    open_funded open_ledger open_cfg
    (by
      rw [open_K10]
      exact List.mem_cons_self)
    open_clkReady

/-! ### Active-Flat Portfolio Witness (`totalIm = 0`, `active = 1`, `side = SIDE_FLAT`, `posPnl > 0`, `#246`) -/

private def flatPflFields : List (Nat × List UInt8) :=
  let b := PflOff.headerSize.toNat
  [(PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO),
   (PortfolioHeader.dexOff.toNat, pkToLeBytes (witnessPk 4)),
   (PortfolioHeader.ownerOff.toNat, pkToLeBytes openAuthPk),
   (PortfolioHeader.capitalOff.toNat, u64ToLeBytes 1000000),
   (b + Leg.activeOff.toNat, [1]), (b + Leg.sideOff.toNat, [SIDE_FLAT]),
   (b + Leg.posPnlOff.toNat, u64ToLeBytes 25000)]

private abbrev flatPflAcct : ChainAcct :=
  { key := witnessPk 5, owner := witnessPk 10, lamports := 1,
    data := mkBytes PflOff.size.toNat flatPflFields, executable := false }

private def flatAcctsList : List ChainAcct :=
  [openVaultAcct, openRecAcct, openDestAcct, openDexAcct, flatPflAcct, openMintAcct, openDexVaultAcct]

private def flatChain : Chain :=
  { accts := openLookup flatAcctsList
    slot := 42
    unixTimestamp := 1000
    keysConsistent := fun k a ha => openLookup_key flatAcctsList k a ha }

private def flatMetas : List TxAccMeta := openMetas.take 11
private abbrev flatPay : UInt64 := 100000
private theorem flat_lenM : 11 + 0 ≤ flatMetas.length := by decide

private theorem flat_acc (k : Pubkey) (a : ChainAcct) (h : openLookup flatAcctsList k = some a) :
    flatChain.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, flatChain, h]

private theorem flat_acc_none (k : Pubkey) (h : openLookup flatAcctsList k = none) :
    flatChain.acctOrEmpty k = emptyChainAcct k := by
  simp only [Chain.acctOrEmpty, flatChain, h]
  rfl

private theorem flat_A0 : flatChain.acctOrEmpty (witnessPk 30) = openVaultAcct := flat_acc _ _ rfl
private theorem flat_A1 : flatChain.acctOrEmpty (witnessPk 1) = openRecAcct := flat_acc _ _ rfl
private theorem flat_A2 : flatChain.acctOrEmpty (witnessPk 2) = emptyChainAcct (witnessPk 2) := flat_acc_none _ rfl
private theorem flat_A3 : flatChain.acctOrEmpty (witnessPk 3) = openDestAcct := flat_acc _ _ rfl
private theorem flat_A4 : flatChain.acctOrEmpty (witnessPk 4) = openDexAcct := flat_acc _ _ rfl
private theorem flat_A5 : flatChain.acctOrEmpty (witnessPk 5) = flatPflAcct := flat_acc _ _ rfl
private theorem flat_A6 : flatChain.acctOrEmpty openAuthPk = emptyChainAcct openAuthPk := flat_acc_none _ rfl
private theorem flat_A7 : flatChain.acctOrEmpty (witnessPk 7) = openMintAcct := flat_acc _ _ rfl
private theorem flat_A8 : flatChain.acctOrEmpty openVaultPk = openDexVaultAcct := flat_acc _ _ rfl
private theorem flat_A9 : flatChain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId := flat_acc_none _ rfl
private theorem flat_A10 : flatChain.acctOrEmpty (witnessPk 10) = emptyChainAcct (witnessPk 10) := flat_acc_none _ rfl

private theorem flat_K0 (h : 0 < flatMetas.length) : (flatMetas[0]'h).key = witnessPk 30 := rfl
private theorem flat_K1 (h : 1 < flatMetas.length) : (flatMetas[1]'h).key = witnessPk 1 := rfl
private theorem flat_K5 (h : 5 < flatMetas.length) : (flatMetas[5]'h).key = witnessPk 5 := rfl
private theorem flat_K10 (h : 10 < flatMetas.length) : (flatMetas[10]'h).key = witnessPk 10 := rfl

private theorem flat_pref : Prefix (11 + 0) flatChain flatMetas openSg openIx openPid := by
  refine ⟨witness_agaveTxBounds flatChain flatMetas openSg (by decide) fun m0 hm => ?_, by decide⟩
  simp only [flatMetas, openMetas, List.take, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [flat_A0, mkBytes_size]
    decide
  · rw [flat_A1, mkBytes_size]
    decide
  · rw [flat_A2]
    decide
  · rw [flat_A3, mkBytes_size]
    decide
  · rw [flat_A4, mkBytes_size]
    decide
  · rw [flat_A5, mkBytes_size]
    decide
  · rw [flat_A6]
    decide
  · rw [flat_A7, mkBytes_size]
    decide
  · rw [flat_A8, mkBytes_size]
    decide
  · rw [flat_A9]
    decide
  · rw [flat_A10]
    decide

private theorem flat_pflRead :
    let P := pflOf flatChain (witnessPk 5)
    P.magic = MAGIC_PORTFOLIO ∧ P.totalLockedMm = 0 ∧ P.dex = witnessPk 4 ∧
    P.owner = openAuthPk ∧ P.capital = 1000000 ∧ P.totalIm = 0 := by
  dsimp only [pflOf, PortfolioHeader.readBytes]
  rw [flat_A5]
  exact ⟨mkBytes_readU32 0 (by decide) MAGIC_PORTFOLIO (by decide),
    mkBytes_readU64 16 (by decide) 0 (by decide),
    mkBytes_readPubkey 24 (by decide) _ (by decide),
    mkBytes_readPubkey 56 (by decide) _ (by decide),
    mkBytes_readU64 88 (by decide) 1000000 (by decide),
    mkBytes_readU64 104 (by decide) 0 (by decide)⟩

private theorem flat_L0 :
    let L := legOf (flatChain.acctOrEmpty (witnessPk 5)) 0
    L.active = 1 ∧ L.side = SIDE_FLAT ∧ L.posPnl = 25000 := by
  have hFit0 : portfolioLayout.slotOffNat 0 + Leg.size.toNat ≤ PflOff.size.toNat := by decide
  dsimp only
  rw [flat_A5, legOf_eq]
  dsimp only [Leg.readBytes]
  refine ⟨?_, ?_, mkBytes_slice_readU64 hFit0 Leg.posPnlOff.toNat (by decide) 25000 (by decide)⟩
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide
  · rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by decide)]
    decide

private theorem flat_restLegs (i : Nat) (hi : i < 8) (hNz : i ≠ 0) :
    (legOf (flatChain.acctOrEmpty (witnessPk 5)) i).active = 0 := by
  rw [flat_A5, legOf_eq]
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), mkBytes_read _ _ _ (by
    change 144 + i * 104 + 0 < 976
    omega)]
  have hZ : ∀ x : Fin 7, putFieldList flatPflFields (144 + (x.val + 1) * 104 + 0) = 0 := by decide
  change putFieldList flatPflFields (144 + i * 104 + 0) = 0
  simpa only [show i - 1 + 1 = i by omega] using hZ ⟨i - 1, by omega⟩

private theorem flat_pnlSum :
    TypedChainComposition.legSum Leg.posPnl (flatChain.acctOrEmpty (witnessPk 5)) = 25000 := by
  unfold TypedChainComposition.legSum
  have h0 : (if (legOf (flatChain.acctOrEmpty (witnessPk 5)) 0).active = 0 then 0
      else (legOf (flatChain.acctOrEmpty (witnessPk 5)) 0).posPnl.toNat) = 25000 := by
    rw [flat_L0.1, flat_L0.2.2]
    decide
  have hR (i : Nat) (hi : i < 8) (hNz : i ≠ 0) :
      (if (legOf (flatChain.acctOrEmpty (witnessPk 5)) i).active = 0 then 0
        else (legOf (flatChain.acctOrEmpty (witnessPk 5)) i).posPnl.toNat) = 0 :=
    ite_eq_left (flat_restLegs i hi hNz)
  rw [show List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
    hR 1 (by decide) (by decide), hR 2 (by decide) (by decide), hR 3 (by decide) (by decide),
    hR 4 (by decide) (by decide), hR 5 (by decide) (by decide), hR 6 (by decide) (by decide),
    hR 7 (by decide) (by decide)]
  rfl

private theorem flat_base :
    VaultWithdrawBase flatChain flatMetas openSg openIx openPid flat_lenM :=
  witness_base flatChain flatMetas 0 flat_lenM rfl rfl flat_A0 flat_A1
    (by rw [flat_A5])
    (by
      rw [flat_A5]
      exact mkBytes_size ..)
    flat_pflRead.1 flat_pflRead.2.2.2.2.1
    (by
      rw [flat_pflRead.2.1]
      decide)

private theorem flat_funded : LedgerFunds flatChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := openLookup_mem flatAcctsList k a ha
    simp only [flatAcctsList, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · exfalso
    have hm := openLookup_mem flatAcctsList k a ha
    simp only [flatAcctsList, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hSz165 := hNat.2.1
    have hNatNz := hNat.2.2
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact absurd (mkBytes_size .. ▸ hSz165) (by decide)
    · exact hNatNz (mkBytes_readU32 109 (by decide) 0 (by decide))

private theorem flat_legsFlat : ∀ i < 8, let L := legOf (flatChain.acctOrEmpty (flatMetas[5]'(by decide)).key) i
    L.active ≠ 0 → L.side = SIDE_FLAT := by
  intro i hi L hAct
  by_cases hi0 : i = 0
  · subst hi0
    dsimp only [L]
    rw [flat_K5]
    exact flat_L0.2.1
  · dsimp only [L] at hAct
    rw [flat_K5] at hAct
    exact absurd (flat_restLegs i hi hi0) hAct

private theorem flat_ledger : VaultCoreLedger flat_pref flat_lenM openStack openLinked flatPay :=
  witness_ledger flat_pref flat_lenM flatPay (by decide) rfl flat_A0 flat_A3 flat_A4 flat_A6 flat_A7 flat_A8 flat_A9
    (fun k => Fin.elim0 k) (by rw [flat_A5]) flat_pflRead.2.2.1 flat_pflRead.2.2.2.1 flat_pflRead.2.2.2.2.1
    (Or.inl flat_pflRead.2.2.2.2.2)
    (by
      rw [flat_pflRead.2.2.2.2.2]
      decide)
    (by decide)
    (collatFresh_of_open flat_lenM (by
      rw [flat_K5, flat_A5]
      exact mkBytes_size ..)
      (fun i hi hAct hSide => absurd (flat_legsFlat i hi hAct) hSide))

/-- Concrete non-vacuity witness (`#246`): instantiates `withdrawVault_cpi_settled` (`m = 0`)
    directly on a flat portfolio (`totalIm = 0`) with an active-flat leg (`active = 1`,
    `side = SIDE_FLAT`, `posPnl = 25_000 > 0` pending from `realizeWinnerPnl`) and positive payout
    `pay = 100_000`, discharging `VaultClockReady` via `VaultClockReady.of_idle_flat`. -/
theorem withdrawVault_cpi_settled_flat_witness :
    ∃ (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
      (hLenM : 11 + 0 ≤ wm.length) (pay : UInt64)
      (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler)
      (caller : Pubkey) (stack : List Pubkey) (linked : List (List UInt8)),
      let P := pflOf c (wm[5]'(by omega)).key
      let L := legOf (c.acctOrEmpty (wm[5]'(by omega)).key) 0
      P.totalIm = 0 ∧ L.active = 1 ∧ L.side = SIDE_FLAT ∧ 0 < L.posPnl ∧ 0 < pay ∧
      WithdrawSettled c wm sg ix pid hLenM (linkedCore reg (d + 1) fb (caller :: stack) linked) linked pay := by
  refine ⟨flatChain, flatMetas, openSg, openIx, openPid, flat_lenM, flatPay, openReg, 0, openFb,
    openCaller, openStack, openLinked,
    by
      rw [flat_K5]
      exact flat_pflRead.2.2.2.2.2,
    by
      rw [flat_K5]
      exact flat_L0.1,
    by
      rw [flat_K5]
      exact flat_L0.2.1,
    by
      rw [flat_K5, flat_L0.2.2]
      decide,
    by decide, ?_⟩
  exact witness_settled_of_base flatChain flatMetas 0 flat_lenM flatPay flat_pref flat_base
    (by
      rw [flat_K1, recOf, flat_A1, open_ixReq, open_recRead.2.2.2.1]
      decide)
    (by
      rw [flat_K0, vaultOf, flat_A0]
      exact open_vaultRead.2.2.2.2.1)
    (by decide)
    (by
      unfold vaultWithdrawPayout
      rw [flat_K0, flat_K1, flat_K5, vaultOf, recOf, flat_A0, flat_A1, open_ixReq, open_vaultRead.2.2.2.1,
        open_vaultRead.2.2.2.2.1, open_recRead.2.2.2.1, open_recRead.2.2.2.2.2.1,
        open_recRead.2.2.2.2.2.2.2, flat_pflRead.2.2.2.2.1, flat_pflRead.2.1]
      decide)
    (by
      rw [flat_K1, recOf, flat_A1, open_ixReq, open_recRead.2.2.2.1]
      decide)
    flat_funded flat_ledger open_cfg
    (by
      rw [flat_K10]
      exact List.mem_cons_self)
    (VaultClockReady.of_idle_flat flat_lenM
      (by
        rw [flat_K5]
        exact flat_pflRead.2.2.2.2.2)
      flat_legsFlat
      (by
        rw [flat_K5, flat_pnlSum]
        decide)
      (by
        rw [flat_K5, flat_pflRead.2.2.2.2.1, flat_pflRead.2.1]
        decide)
      (by
        rw [flat_K5, flat_pflRead.2.2.2.2.1, flat_pflRead.2.1, flat_pnlSum]
        decide))

end OpenWitness

end WithdrawVaultCpi

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultPayFwd.")
end Percolator.Verify.PromiseVaultPayFwd
