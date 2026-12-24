import Percolator.Verify.TypedAuthenticModuleLayout
import Percolator.Verify.TypedShareLedgerIns

/-!
Staged decomposition of `InsuranceModule.handleDepositK` into CPI-free prefix stages,
table readbacks, and `cpiDepositInsurance`.
-/
namespace Percolator.Verify.TypedAuthenticModuleDepositStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedAuthenticModuleLayout
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedShareLedgerIns

def depInitReceipt (receipt pool owner : AccountView) : SolanaM Unit := do
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData InsRecOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    CPI.zeroWords rData 0 (InsRecOff.size >>> 3)
    storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (rData + InsRecOff.pool) (AccountView.keyPtr pool)
    pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
  else
    SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + InsRecOff.pool) (AccountView.keyPtr pool)) IErr.poolMismatch
    SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

theorem cpiFree_depInitReceipt (receipt pool owner : AccountView) :
    CpiHandlerFree (depInitReceipt receipt pool owner) := by
  unfold depInitReceipt
  refine cpiFree_bind (by cpi_free) fun _ =>
    cpiFree_ite _ (cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (by cpi_free) fun _ =>
      cpiFree_bind (cpiFree_zeroWords _ _ _) fun _ => by cpi_free) (by cpi_free)

def depPreInit (kind : UInt8) (input : Ptr) :
    SolanaM (InsLiquidityAccounts × UInt64 × UInt64 × UInt64 × UInt64) := do
  let (n, pool, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor receipt
  let dex ← AccountView.nextCursor owner
  let mkt ← AccountView.nextCursor dex
  let srcTok ← AccountView.nextCursor mkt
  let mint ← AccountView.nextCursor srcTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vaultPda
  let percProg ← AccountView.nextCursor tokProg
  InsuranceModule.requireNonDup pool
  InsuranceModule.requireNonDup receipt
  InsuranceModule.requireNonDup owner
  InsuranceModule.requireNonDup dex
  InsuranceModule.requireNonDup mkt
  InsuranceModule.requireNonDup srcTok
  InsuranceModule.requireNonDup mint
  InsuranceModule.requireNonDup vaultPda
  InsuranceModule.requireNonDup tokProg
  InsuranceModule.requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
  checkInsPool pool progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0
  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (pData + InsPoolOff.dex)) IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (pData + InsPoolOff.market)) IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) (pData + InsPoolOff.quoteMint)) IErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireMarketId pData mData
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  let nav ← depositNav kind mData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData; SolanaM.require ((← AccountView.lamports receipt) != 0) Err.accountNotRentExempt
  let totSh ← loadU64 pData InsPoolOff.totalShares
  let (minted, newTotSh) ←
    if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let m := amount - DEAD_INS_SHARES
      let nTot ← checkedAdd64 nav amount
      pure (m, nTot)
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← Math.mulDiv64 amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let nTot ← checkedAdd64 totSh m
      pure (m, nTot)
  SolanaM.require (minted >= minShares) IErr.minSharesNotMet
  pure (⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    amount, minted, newTotSh, nav)

theorem cpiFree_depPreInit (kind : UInt8) (input : Ptr) : CpiHandlerFree (depPreInit kind input) := by
  unfold depPreInit
  cpi_free

def depWrites (a : InsLiquidityAccounts) (minted newTotSh : UInt64) : SolanaM Ptr := do
  let pData := AccountView.dataPtr a.pool
  let rData := AccountView.dataPtr a.receipt
  let oldRecSh ← loadU64 rData InsRecOff.shares
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newRecSh ← checkedAdd64 oldRecSh minted
  let curSlot ← InsuranceModule.getClockSlot
  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
  storeU64 pData InsPoolOff.totalShares newTotSh
  storeU64 rData InsRecOff.shares newRecSh
  storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32
  storeU64 rData InsRecOff.lastDepositSlot curSlot
  storeU64 rData InsRecOff.startSlot curSlot
  let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 rData InsRecOff.minShares newMin
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 a.dex
  storeU64 accs7 8 a.market
  storeU64 accs7 16 a.owner
  storeU64 accs7 24 a.token
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.vault
  storeU64 accs7 48 a.tokenProgram
  pure accs7

theorem cpiFree_depWrites (a : InsLiquidityAccounts) (minted newTotSh : UInt64) :
    CpiHandlerFree (depWrites a minted newTotSh) := by
  unfold depWrites
  cpi_free

private theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = (if c then a >>= f else b >>= f) := by
  split
  · rfl
  · rfl

theorem handleDepositK_eq_stages (kind : UInt8) (input : Ptr) :
    handleDepositK kind input =
      (depPreInit kind input >>= fun r =>
        depInitReceipt r.1.receipt r.1.pool r.1.owner >>= fun _ =>
        depWrites r.1 r.2.2.1 r.2.2.2.1 >>= fun accs7 =>
        cpiDepositInsurance r.1.core accs7 r.2.1 (poolDepositOp kind) >>= fun _ =>
        log64 EVT_INS_DEPOSIT r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := by
  simp only [handleDepositK, depPreInit, depInitReceipt, depWrites, bind_assoc, pure_bind, ite_bind]

theorem depPreInit_facts {kind : UInt8} {input : Ptr} {s priced : SvmState}
    {a : InsLiquidityAccounts} {amount minted newTot nav : UInt64}
    (hRoom : StackRoom s 16)
    (hRun : depPreInit kind input s = .ok (a, amount, minted, newTot, nav) priced) :
    InsLiquidityAdmission a input s ∧
    MktOff.size ≤ s.readU64 (a.market + ABI.accDataLenOffset) ∧
    (∃ navSt, SymExec.SymFrame (fun _ => False) s navSt ∧
      navSt.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size) ∧
    StackStep s priced 16 ∧ SymExec.SymFrame (fun _ => False) s priced := by
  unfold depPreInit at hRun
  svm_symexec hRun using [InsuranceModule.requireNonDup, checkInsPool]
  have hOpt {β : Type} {cond : Prop} [Decidable cond] {p : Ptr} {off : UInt64}
      {f : UInt64 → SolanaM β} {r : β}
      (h : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r priced) :
      ∃ v, f v s = .ok r priced := by
    by_cases hc : cond
    · simp only [hc, ite_true] at h
      exact ⟨_, SvmPeel.bind_loadU64_ok h⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using h⟩
  obtain ⟨minSh, hRun⟩ := hOpt hRun
  svm_symexec hRun using [requireMarketId]
  obtain ⟨nav0, navSt, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hRun
  have hR8 : StackRoom s 8 := ⟨Nat.le_trans (by decide : 8 ≤ 16) hRoom.1, hRoom.2⟩
  obtain ⟨hSt1, hFr1, _⟩ := ins_deposit_nav_frame hR8 hNav
  have hR8' : StackRoom navSt 8 := ⟨by
    have h1 := hRoom.1
    have h2 := hSt1.1
    omega, Nat.le_trans hSt1.2 hRoom.2⟩
  have hTail : a = ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩ ∧
      StackStep navSt priced 8 ∧ SymExec.SymFrame (fun _ => False) navSt priced := by
    svm_symexec +split hRun
    · subst priced
      exact ⟨(Prod.mk.inj hret).1, .refl _ _, .refl _ _⟩
    · have hSpec := mulDiv64_full_spec _ _ _ _ _ _ hR8' hmulDiv
      exact ⟨(Prod.mk.inj hret).1, hSpec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 hR8'.1 hmulDiv⟩
  obtain ⟨rfl, hSt2, hFr2⟩ := hTail
  have hLen9 : 9 ≤ ix.len.toNat := by
    rcases hreq.2 with eq | lg
    · rw [eq]
      decide
    · have hb := UInt64.le_iff_toNat_le.mp lg
      change 17 ≤ ix.len.toNat at hb
      omega
  refine ⟨⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, hLen9, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩, ?_,
      hreq_1, hreq_2, hreq_3, hreq_8, hreq_9, hreq_10⟩, hreq_17, ⟨navSt, hFr1, hreq_22⟩,
    hSt1.trans hSt2, hFr1.trans_same hFr2⟩
  simp only [List.forall_mem_cons]
  exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3,
    hrequireNonDup_4, hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7,
    hrequireNonDup_8, hrequireNonDup_9, fun _ m => False.elim (List.not_mem_nil m)⟩

private theorem insClockStep {β : Type} {f : UInt64 → SolanaM β} {r : β} {s u : SvmState}
    (hr : 41 ≤ s.stackSp.toNat) (h : (InsuranceModule.getClockSlot >>= f) s = .ok r u) :
    ∃ w, StackStep s w 40 ∧ f s.slot w = .ok r u := by
  have h' : (LeanSVM.getClockSlot >>= f) s = .ok r u := by
    obtain ⟨v, w, hc, ht⟩ := (bind_ok_iff ..).mp h
    refine (bind_ok_iff ..).mpr ⟨v, w, ?_, ht⟩
    unfold InsuranceModule.getClockSlot at hc
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using hc
  obtain ⟨w, _, _, st, tail⟩ := AgaveAuto.step_getClockSlot hr h'
  exact ⟨w, st, tail⟩

theorem depWrites_table {a : InsLiquidityAccounts} {minted newTot accs : UInt64}
    {inited cpiStart : SvmState} (hRoom : 97 ≤ inited.stackSp.toNat)
    (hHi : inited.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : depWrites a minted newTot inited = .ok accs cpiStart) :
    cpiStart.readU64 (accs + 0) = a.dex ∧ cpiStart.readU64 (accs + 8) = a.market ∧
    cpiStart.readU64 (accs + 16) = a.owner ∧ cpiStart.readU64 (accs + 24) = a.token ∧
    cpiStart.readU64 (accs + 32) = a.mint ∧ cpiStart.readU64 (accs + 40) = a.vault ∧
    cpiStart.readU64 (accs + 48) = a.tokenProgram := by
  unfold depWrites at hRun
  have hSplit : ((do
      let pData := AccountView.dataPtr a.pool
      let rData := AccountView.dataPtr a.receipt
      let oldRecSh ← loadU64 rData InsRecOff.shares
      let oldMin ← loadU64 rData InsRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh minted
      let curSlot ← InsuranceModule.getClockSlot
      let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
      storeU64 pData InsPoolOff.totalShares newTot
      storeU64 rData InsRecOff.shares newRecSh
      storeU32 rData InsRecOff.lastDepositBucket curBucket.toUInt32
      storeU64 rData InsRecOff.lastDepositSlot curSlot
      storeU64 rData InsRecOff.startSlot curSlot
      let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 rData InsRecOff.minShares newMin) >>= fun _ => do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 a.dex
      storeU64 accs7 8 a.market
      storeU64 accs7 16 a.owner
      storeU64 accs7 24 a.token
      storeU64 accs7 32 a.mint
      storeU64 accs7 40 a.vault
      storeU64 accs7 48 a.tokenProgram
      pure accs7) inited = .ok accs cpiStart := by
    simpa only [bind_assoc] using hRun
  obtain ⟨⟨⟩, preAcc, hBody, hTab⟩ := (bind_ok_iff ..).mp hSplit
  have hSp : preAcc.stackSp.toNat + 40 ≥ inited.stackSp.toNat ∧ preAcc.stackSp.toNat ≤ inited.stackSp.toNat := by
    svm_symexec hBody
    obtain ⟨w, hClkSt, hStores⟩ := insClockStep (by omega) hBody
    svm_symexec hStores
    have h1 := hClkSt.1
    have h2 := hClkSt.2
    have h3 : preAcc.stackSp = w.stackSp := by svm_pres_close
    rw [h3]
    exact ⟨by omega, by omega⟩
  exact accs7_table_reads (by omega) (by omega) hTab

#print axioms cpiFree_depPreInit
#print axioms cpiFree_depInitReceipt
#print axioms cpiFree_depWrites
#print axioms handleDepositK_eq_stages
#print axioms depPreInit_facts
#print axioms depWrites_table

end Percolator.Verify.TypedAuthenticModuleDepositStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleDepositStage."