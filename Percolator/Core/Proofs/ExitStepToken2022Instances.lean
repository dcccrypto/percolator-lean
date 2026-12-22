import Percolator.Audit.ExitStepToken2022
import Percolator.Audit.ExitStepInstances
import Percolator.Core.Proofs.VaultPayoutsNV

/-!
# Percolator.Core.Proofs.ExitStepToken2022Instances

`ExitStepIffTok` at `.t22 false` for Core Ops 9 (`WithdrawInsurance`), 21 (`ClaimReward`) and
25 (`WithdrawBuffer`) over the real `Percolator.Core.dispatch`, with concrete witnesses.

The payout path does not inspect mint extensions. The token program rejects a paused `Pausable`
mint, and it accepts a `PermanentDelegate` mint. `InitDex` is where Core refuses the latter.

The instances of section 1 cover 82-byte base mints only (`SplChainPreDynSelfAuth`, witnessed in
`VaultPayoutsNV`), a dynamic pre that also allows classic SPL, while the extended-mint (`Pausable`,
`PermanentDelegate`) dispatcher witnesses of section 3 lie outside that domain.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslSplForward
open LeanSVM.Verify.DslSplSelfAuth LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Audit Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi Percolator.Verify.AbstractVaultSpecs

/-! ### 1. `ExitStepIffTok` instances -/

/-- Core Op 9 (`WithdrawInsurance`) under Token-2022 with the non-KYC mint policy. -/
theorem withdrawInsurance_exitStep_t22 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
      false false
    ExitStepIffTok (.t22 false) Percolator.Core.dispatch IxOp.withdrawInsurance
      (fun _ : Fin 7 => .distinct) (vaultToFin7 false .mint)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall false (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  .of_dyn (view := vaultInputs false) (spl := payoutSplCall) (fun _ => rfl)
    (fun _ h => Option.some.inj h ▸ rfl) (withdrawInsurance_exitStep_dyn2022 false pda)

/-- Core Op 21 (`ClaimReward`) under Token-2022 with the non-KYC mint policy. -/
theorem claimReward_exitStep_t22 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff
      true false
    ExitStepIffTok (.t22 false) Percolator.Core.dispatch IxOp.claimReward
      (fun _ : Fin 7 => .distinct) (vaultToFin7 true .mint)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall false (vaultInputs true x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.model (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  .of_dyn (view := vaultInputs true) (spl := payoutSplCall) (fun _ => rfl)
    (fun _ h => Option.some.inj h ▸ rfl) (claimReward_exitStep_dyn2022 false pda)

/-- Core Op 25 (`WithdrawBuffer`) under Token-2022 with the non-KYC mint policy. -/
theorem withdrawBuffer_exitStep_t22 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false
    ExitStepIffTok (.t22 false) Percolator.Core.dispatch IxOp.withdrawBuffer
      (fun _ : Fin 7 => .distinct) (vaultToFin7 false .mint)
      (fun x _ _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall false (vaultInputs false x) v x.pid))
      (fun x _ _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.bufferAuthOff Market.bufferOff
        Dex.totalBufferOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  .of_dyn (view := vaultInputs false) (spl := payoutSplCall) (fun _ => rfl)
    (fun _ h => Option.some.inj h ▸ rfl) (withdrawBuffer_exitStep_dyn2022 false pda)

/-! ### 2. Mint fixtures -/

/-- The fixture Token-2022 mint extended with one TLV entry. -/
def t22ExtMint (tlv : List UInt8) : ChainAcct :=
  { abiMint2022Acct with
    data := ⟨abiMintAcct.data.data ++ (List.replicate 83 (0 : UInt8) ++ 1 :: tlv).toArray⟩ }

/-- `Pausable` entry (type 26, 33 bytes: authority then the `paused` flag). -/
def t22PausableMint (paused : UInt8) : ChainAcct :=
  t22ExtMint ([26, 0, 33, 0] ++ List.replicate 32 0 ++ [paused])

/-- `PermanentDelegate` entry (type 12) naming `delegate`. -/
def t22PermanentDelegateMint (delegate : Pubkey) : ChainAcct :=
  t22ExtMint ([12, 0, 32, 0] ++ pubkeyToBytes delegate)

/-- `bufIns2022Chain` with its mint replaced. -/
def t22MintChain (mint : ChainAcct) : Chain :=
  WitnessAuto.mkChain 1
    [bufInsDexAcct, bufInsMktAcct, openVault2022Acct, openUserAta170Acct, mint]

/-- Op 9 for 40_000 on the real dispatcher under `token2022CpiHandler`. -/
abbrev t22Op9 : ProgramDispatch := ⟨Percolator.Core.dispatch, (TokFlavor.t22 false).handler⟩

/-! ### 3. Witnesses on the real dispatcher -/

/-- Success flag and committed vault and destination balances, from a single execution. -/
private def t22Outcome (c : Chain) (ix : ByteArray) : Bool × Option UInt64 × Option UInt64 :=
  let r := t22Op9.exec c abiVaultPid wIns2022Metas [abiWOwnerKey] ix
  let post := commitStep c ⟨abiVaultPid, wIns2022Metas, [abiWOwnerKey]⟩ r
  (Contract.succeeded r, (post.accts abiVaultKey).map ChainAcct.splAmount,
    (post.accts abiWDestKey).map ChainAcct.splAmount)

/-- Reads `t22Outcome` back as the run's flag and balances, over an abstract chain. -/
private theorem t22Outcome_read (c : Chain) (ix : ByteArray) (ok : Bool) (src dst : Option UInt64)
    (h : t22Outcome c ix = (ok, src, dst)) :
    t22Op9.ok c abiVaultPid wIns2022Metas [abiWOwnerKey] ix = ok ∧
    ((t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts abiVaultKey).map
      ChainAcct.splAmount = src ∧
    ((t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts abiWDestKey).map
      ChainAcct.splAmount = dst := by
  simp only [t22Outcome, Prod.mk.injEq] at h
  exact h

/-- Accept: an unpaused `Pausable` mint, with exact vault debit and destination credit. -/
theorem t22_op9_accept_witness :
    let c := t22MintChain (t22PausableMint 0)
    let ix := withdrawInsuranceIx 40_000
    t22Op9.ok c abiVaultPid wIns2022Metas [abiWOwnerKey] ix = true ∧
    (c.accts abiVaultKey).map ChainAcct.splAmount = some 1_000_000 ∧
    (c.accts abiWDestKey).map ChainAcct.splAmount = some 200_000 ∧
    ((t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts abiVaultKey).map
      ChainAcct.splAmount = some 960_000 ∧
    ((t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts abiWDestKey).map
      ChainAcct.splAmount = some 240_000 := by
  intro c ix
  have hOut : t22Outcome c ix = (true, some 960_000, some 240_000) := by
    decide +kernel
  obtain ⟨hOk, hSrc, hDst⟩ := t22Outcome_read c ix _ _ _ hOut
  exact ⟨hOk, by decide +kernel, by decide +kernel, hSrc, hDst⟩

/-- A failed run commits nothing. Stated over an abstract chain so that no run is evaluated. -/
private theorem t22Op9_rollback (c : Chain) (ix : ByteArray)
    (hOk : t22Op9.ok c abiVaultPid wIns2022Metas [abiWOwnerKey] ix = false) :
    (t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts = c.accts := by
  unfold ProgramDispatch.ok at hOk
  unfold ProgramDispatch.run
  cases hExec : t22Op9.exec c abiVaultPid wIns2022Metas [abiWOwnerKey] ix with
  | ok u t =>
    rw [hExec] at hOk
    cases hOk
  | err e t => rfl

/-- Reject: the same transaction with only the `paused` byte set, and nothing is committed. -/
theorem t22_op9_paused_reject_witness :
    let c := t22MintChain (t22PausableMint 1)
    let ix := withdrawInsuranceIx 40_000
    t22Op9.ok c abiVaultPid wIns2022Metas [abiWOwnerKey] ix = false ∧
    (t22Op9.run c abiVaultPid wIns2022Metas [abiWOwnerKey] ix).accts = c.accts := by
  intro c ix
  have hOk : t22Op9.ok c abiVaultPid wIns2022Metas [abiWOwnerKey] ix = false := by
    decide +kernel
  exact ⟨hOk, t22Op9_rollback c ix hOk⟩

/-- Boundary: a `PermanentDelegate` mint is NOT rejected at payout time. -/
theorem t22_op9_permanentDelegate_accepted :
    t22Op9.ok (t22MintChain (t22PermanentDelegateMint abiWMintKey)) abiVaultPid wIns2022Metas
      [abiWOwnerKey] (withdrawInsuranceIx 40_000) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs."

end Percolator.Core.Proofs
