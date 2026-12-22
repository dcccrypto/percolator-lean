import Percolator.Verify.TypedSameSlotPoolTypes

/-!
Flow extraction, compiled same-slot step and trace relations (`PoolFlowStep`,
`PoolSlotTrace`), slot equality, zero-burn payout lemma, and erasure to
`InsCompiledTraceNoSelf` and `VaultCompiledTraceNoSelf` for Issue #138.
-/

namespace Percolator.Verify.TypedSameSlotPoolTrace

open LeanSVM LeanSVM.Verify Percolator
open Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedShareLedgerVaultWithdrawFinal
open Percolator.Verify.TypedSameSlotPoolTypes

def insWithdrawPayout (c : Chain) (kind : PoolKind) (metas : List TxAccMeta) (ix : ByteArray) : Nat :=
  let poolKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
  let recKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
  let mktKey := ((metas[4]?).map TxAccMeta.key).getD Pubkey.zero
  let percKey := ((metas[9]?).map TxAccMeta.key).getD Pubkey.zero
  let pData := (c.acctOrEmpty poolKey).data
  let rData := (c.acctOrEmpty recKey).data
  let mktAcc := c.acctOrEmpty mktKey
  let mData := mktAcc.data
  let burn := (byteArrayReadU64 ix 1).toNat
  let totSh := (byteArrayReadU64 pData InsPoolOff.totalShares.toNat).toNat
  let delay := (byteArrayReadU64 pData InsPoolOff.withdrawDelaySlots.toNat).toNat
  let cashOff := match kind with | .insurance => MktOff.insurance.toNat | _ => MktOff.buffer.toNat
  let cash :=
    if mktAcc.owner = percKey ∧ MktOff.size.toNat ≤ mData.size ∧
        byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
        byteArrayReadU64 mData MktOff.marketId.toNat =
          byteArrayReadU64 pData InsPoolOff.marketId.toNat then
      (byteArrayReadU64 mData cashOff).toNat
    else 0
  let livePayout := if totSh = 0 then 0 else burn * cash / totSh
  if delay = 0 then livePayout
  else
    let pend := (byteArrayReadU64 rData InsRecOff.pendingWithdrawShares.toNat).toNat
    let cap := (byteArrayReadU64 rData InsRecOff.exitCapPayout.toNat).toNat
    min livePayout (if pend = 0 then 0 else burn * cap / pend)

def vaultWithdrawPayout (c : Chain) (metas : List TxAccMeta) (ix : ByteArray) : Nat :=
  let vaultKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
  let recKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
  let pflKey := ((metas[5]?).map TxAccMeta.key).getD Pubkey.zero
  let vData := (c.acctOrEmpty vaultKey).data
  let rData := (c.acctOrEmpty recKey).data
  let fData := (c.acctOrEmpty pflKey).data
  let burn := (byteArrayReadU64 ix 1).toNat
  let totSh := (byteArrayReadU64 vData PvOff.totalShares.toNat).toNat
  let delay := (byteArrayReadU64 vData PvOff.withdrawDelaySlots.toNat).toNat
  let cap := (byteArrayReadU64 fData PflOff.capital.toNat).toNat +
    (byteArrayReadU64 fData PflOff.totalLockedMm.toNat).toNat
  let livePayout := if totSh = 0 then 0 else burn * cap / totSh
  if delay = 0 then livePayout
  else
    let pend := (byteArrayReadU64 rData PvRecOff.pendingWithdrawShares.toNat).toNat
    let ecap := (byteArrayReadU64 rData PvRecOff.exitCapPayout.toNat).toNat
    min livePayout (if pend = 0 then 0 else burn * ecap / pend)

abbrev mkStepFlow {α : Type} (res : SvmStep α) (p : Pool) (metas : List TxAccMeta)
    (ix : ByteArray) (depOp wdOp : UInt8) (pay : Nat) : Flow :=
  match res with
  | .err _ _ => ⟨Pubkey.zero, 0, 0, 0⟩
  | .ok _ _ =>
      if 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
          (metas[2]?).map TxAccMeta.key = some p.owner then
        let rk := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
        let op := byteArrayRead ix 0
        if op = depOp then ⟨rk, (byteArrayReadU64 ix 1).toNat, 0, 0⟩
        else if op = wdOp then ⟨rk, 0, (byteArrayReadU64 ix 1).toNat, pay⟩
        else ⟨Pubkey.zero, 0, 0, 0⟩
      else ⟨Pubkey.zero, 0, 0, 0⟩

def insStepFlow (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Flow :=
  mkStepFlow (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi))
    p metas ix 1 2 (insWithdrawPayout c p.kind metas ix)

def vaultStepFlow (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Flow :=
  mkStepFlow (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi))
    p metas ix 2 3 (vaultWithdrawPayout c metas ix)

theorem insWithdrawPayout_burn_zero {c : Chain} {kind : PoolKind} {metas : List TxAccMeta}
    {ix : ByteArray} (h : (byteArrayReadU64 ix 1).toNat = 0) :
    insWithdrawPayout c kind metas ix = 0 := by
  unfold insWithdrawPayout
  simp [h]

theorem vaultWithdrawPayout_burn_zero {c : Chain} {metas : List TxAccMeta}
    {ix : ByteArray} (h : (byteArrayReadU64 ix 1).toNat = 0) :
    vaultWithdrawPayout c metas ix = 0 := by
  unfold vaultWithdrawPayout
  simp [h]

inductive PoolFlowStep (p : Pool) : Chain → Chain → Flow → Prop where
  | insExecute (kindOk : p.kind = .insurance ∨ p.kind = .buffer)
      (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveStrict p.program hCpi) (tokenDistinct : p.program ≠ splTokenProgId) :
      PoolFlowStep p c
        (executeChainTxnWithCpi c p.program InsuranceModule.dispatch metas signers ix hCpi)
        (insStepFlow p c metas signers ix hCpi)
  | vaultExecute (kindOk : p.kind = .vault)
      (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveTxStrict p.program
        (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
      (noSettle : byteArrayRead ix 0 ≠ 9) :
      PoolFlowStep p c
        (executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi)
        (vaultStepFlow p c metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (different : ext ≠ p.program)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
      (sameSlot : c.slot = c'.slot) :
      PoolFlowStep p c c' ⟨Pubkey.zero, 0, 0, 0⟩
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) (sameSlot : c.slot = c'.slot) :
      PoolFlowStep p c c' ⟨Pubkey.zero, 0, 0, 0⟩

inductive PoolSlotTrace (p : Pool) : Chain → Chain → List Flow → Prop where
  | refl (c : Chain) : PoolSlotTrace p c c []
  | snoc {c0 c1 c2 : Chain} {fs : List Flow} {f : Flow} :
      PoolSlotTrace p c0 c1 fs → PoolFlowStep p c1 c2 f →
      PoolSlotTrace p c0 c2 (fs ++ [f])

theorem PoolFlowStep.slot_eq {p : Pool} {c d : Chain} {f : Flow}
    (step : PoolFlowStep p c d f) : c.slot = d.slot := by
  cases step with
  | insExecute _ c metas signers ix hCpi _ _ _ =>
      unfold executeChainTxnWithCpi
      dsimp only
      cases InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi)
      all_goals rfl
  | vaultExecute _ c metas signers ix hCpi _ _ _ =>
      unfold executeChainTxnWithCpi
      dsimp only
      cases PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi)
      all_goals rfl
  | external _ _ _ _ _ _ sameSlot => exact sameSlot
  | frame _ sameSlot => exact sameSlot

private theorem stepFlow_burn_zero {α : Type} {res : SvmStep α} {p : Pool}
    {metas : List TxAccMeta} {ix : ByteArray} {depOp wdOp : UInt8} {pay : Nat}
    (hpay : (byteArrayReadU64 ix 1).toNat = 0 → pay = 0)
    (hb : (mkStepFlow res p metas ix depOp wdOp pay).burn = 0) :
    (mkStepFlow res p metas ix depOp wdOp pay).payout = 0 := by
  unfold mkStepFlow at hb ⊢
  cases res with
  | err _ _ => rfl
  | ok _ _ =>
      dsimp only at hb ⊢
      split
      · split
        · rfl
        · split
          · rename_i h1 h2 h3
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3] at hb
            exact hpay hb
          · rfl
      · rfl

theorem PoolFlowStep.burn_zero_payout_zero {p : Pool} {c d : Chain} {f : Flow}
    (step : PoolFlowStep p c d f) (hb : f.burn = 0) : f.payout = 0 := by
  cases step with
  | insExecute _ c metas signers ix hCpi _ _ _ =>
      exact stepFlow_burn_zero (fun h => insWithdrawPayout_burn_zero h) hb
  | vaultExecute _ c metas signers ix hCpi _ _ _ =>
      exact stepFlow_burn_zero (fun h => vaultWithdrawPayout_burn_zero h) hb
  | external _ _ _ _ _ _ _ => rfl
  | frame _ _ => rfl

theorem PoolFlowStep.toInsStep {p : Pool} {c d : Chain} {f : Flow}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (step : PoolFlowStep p c d f) :
    InsCompiledStepNoSelf p.program c d := by
  cases step with
  | insExecute _ c metas signers ix hCpi bounds env td =>
      exact .execute c metas signers ix hCpi bounds env td
  | vaultExecute hvk _ _ _ _ _ _ _ _ =>
      rcases hk with h | h
      · rw [h] at hvk
        cases hvk
      · rw [h] at hvk
        cases hvk
  | external ext diff io ip as' run _ => exact .external ext diff io ip as' run
  | frame accounts _ => exact .frame accounts

theorem PoolFlowStep.toVaultStep {p : Pool} {c d : Chain} {f : Flow}
    (hk : p.kind = .vault) (step : PoolFlowStep p c d f) :
    TypedShareLedgerVaultWithdrawFinal.VaultCompiledStepNoSelf p.program c d := by
  cases step with
  | insExecute hik _ _ _ _ _ _ _ _ =>
      rcases hik with h | h
      · rw [h] at hk
        cases hk
      · rw [h] at hk
        cases hk
  | vaultExecute _ c metas signers ix hCpi bounds env noSettle =>
      exact .execute c metas signers ix hCpi bounds env noSettle
  | external ext diff io ip as' run _ => exact .external ext diff io ip as' run
  | frame accounts _ => exact .frame accounts

theorem PoolSlotTrace.toInsTrace {p : Pool} {c d : Chain} {fs : List Flow}
    (hk : p.kind = .insurance ∨ p.kind = .buffer) (tr : PoolSlotTrace p c d fs) :
    InsCompiledTraceNoSelf p.program c d := by
  induction tr with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih (step.toInsStep hk)

theorem PoolSlotTrace.toVaultTrace {p : Pool} {c d : Chain} {fs : List Flow}
    (hk : p.kind = .vault) (tr : PoolSlotTrace p c d fs) :
    TypedShareLedgerVaultWithdrawFinal.VaultCompiledTraceNoSelf p.program c d := by
  induction tr with
  | refl => exact .refl _
  | snoc _ step ih => exact .snoc ih (step.toVaultStep hk)

end Percolator.Verify.TypedSameSlotPoolTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedSameSlotPoolTrace."

#print axioms Percolator.Verify.TypedSameSlotPoolTrace.PoolFlowStep.slot_eq
#print axioms Percolator.Verify.TypedSameSlotPoolTrace.PoolFlowStep.burn_zero_payout_zero
#print axioms Percolator.Verify.TypedSameSlotPoolTrace.PoolSlotTrace.toInsTrace
#print axioms Percolator.Verify.TypedSameSlotPoolTrace.PoolSlotTrace.toVaultTrace
