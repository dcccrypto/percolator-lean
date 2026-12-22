import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Core.Dispatch
import LeanSVM.Verify.CalleeLinkDepth

/-!
# Percolator.Insurance.CrossAudit

Cross-program Audit bridge linking standalone `Percolator.Insurance.Audit.InsuranceCpi` (which has
ZERO `Percolator.Core` imports and stays `< 825` code LOC) to REAL compiled
`Percolator.Core.dispatch` via `CalleeLinkDepth.depthCpiHandler`:
- `RealCoreSatisfiesWithdrawContract`: REAL `Percolator.Core.dispatch` inhabits `CoreAccepts`.
- `RealCoreNoForgePid`: REAL `Percolator.Core.dispatch` + `defaultCpiHandler` inhabits
  `CpiNoForgePid` on Ops `8/9/24/25`.
- `RealCoreWithdrawLive` & `RealCoreDelayedExitLive`: universal paying instant/queued LP exit
  instantiated with REAL `Percolator.Core.dispatch`, crediting `dest.splAmount` by `+payout`.
- `DelayedExitLiveRealCoreNV`: concrete outer-existential Audit witness executing REAL
  `Percolator.Core.dispatch` through `DelayedExitLive` and paying an LP (`+payout` to `dest`).
-/
namespace Percolator.Insurance.CrossAudit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CalleeLinkDepth
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- Two-level CPI registry registering REAL compiled `Percolator.Core.dispatch` at `corePid`. -/
def realCoreRegistry (corePid : Pubkey) : ProgramRegistry :=
  fun k => if k == corePid then some Percolator.Core.dispatch else none

/-- Real-Core 2-level CPI runtime (`InsuranceModule -> Percolator.Core.dispatch -> SPL Token v1`),
    with `defaultCpiHandler` handling nested classic SPL Token transfers. -/
def realCoreCpi (callerPid corePid : Pubkey) : VerifyCpiHandler :=
  depthCpiHandler (realCoreRegistry corePid) 2 defaultCpiHandler [callerPid] [pubkeyToBytes corePid]

/-- REAL `Percolator.Core.dispatch` satisfies the conditional `CoreAccepts` payout contract
    (accepts Core Op 9 / Op 25, debits `dex`/`mkt`/`vault`, and credits `dest` by `+payout`). -/
def RealCoreSatisfiesWithdrawContract : Prop :=
  ∀ c pid pool dex mkt dest mint vault core pay,
    core ≠ pid → core ≠ splTokenProgId → core ≠ systemProgId →
    pid ≠ splTokenProgId → pid ≠ systemProgId →
    CoreAccepts c pid pool dex mkt dest mint vault core pay (realCoreCpi pid core)

/-- REAL `Percolator.Core.dispatch` + `defaultCpiHandler` satisfies `CpiNoForgePid` on 9-byte Core
    liquidity CPIs (`Ops 8/9/24/25`): never forges `pid` ownership on any active account. -/
def RealCoreNoForgePid : Prop :=
  ∀ pid core, core ≠ splTokenProgId → core ≠ splToken2022ProgId → core ≠ systemProgId →
    pid ≠ splTokenProgId → pid ≠ systemProgId →
    CpiNoForgePid pid (realCoreCpi pid core)

/-- Universal paying `Op 2 Withdraw` liveness instantiated with REAL `Percolator.Core.dispatch`. -/
def RealCoreWithdrawLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault core burn,
    let ms := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let payout := insWithdrawPayout c pool receipt mkt burn
    let cpi := realCoreCpi pid core
    let linked := [pubkeyToBytes core]
    core ≠ pid → core ≠ splTokenProgId → core ≠ systemProgId →
    pid ≠ splTokenProgId → pid ≠ systemProgId →
    LocalTxSetup c ms [owner] (withdrawIx burn) pid → InsLive c ms →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < burn → burn ≤ r0.shares → r0.shares ≤ p0.totalShares →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) →
    (0 < p0.delay → 0 < r0.pending ∧ burn ≤ r0.pending ∧ r0.unlock ≤ c.slot) →
    (0 < payout →
      NonExec4 c dex mkt dest vault ∧
      pdaDerive (insPoolSeedBytes p0.kind mkt p0.cooldown p0.delay p0.bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool ∧
      ConcreteIsOffCurvePda pool ∧ CoreWithdrawPre c pool dex mkt dest mint vault core payout) →
    insCpiOkL c pid ms [owner] (withdrawIx burn) cpi linked = true ∧
    WithdrawSettled c (runInsCpiL c pid ms [owner] (withdrawIx burn) cpi linked) pool receipt dex mkt dest vault
      payout (withdrawnPool burn p0) (withdrawnReceipt p0 burn r0)

/-- Universal 2-tx `Op 4 RequestWithdraw -> slot2 -> Op 2 Withdraw` liveness instantiated with
    REAL `Percolator.Core.dispatch`, paying exact `+payout` into `dest.splAmount`. -/
def RealCoreDelayedExitLive : Prop :=
  ∀ c pid pool receipt owner dex mkt dest mint vault core req slot2,
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let c2 := { runIns c pid reqMs [owner] (requestWithdrawIx req) with slot := slot2 }
    let payout := insWithdrawPayout c2 pool receipt mkt req
    let cpi := realCoreCpi pid core
    let linked := [pubkeyToBytes core]
    core ≠ pid → core ≠ splTokenProgId → core ≠ systemProgId →
    pid ≠ splTokenProgId → pid ≠ systemProgId →
    LocalTxSetup c reqMs [owner] (requestWithdrawIx req) pid → InsLive c reqMs →
    LocalTxSetup c wdMs [owner] (withdrawIx req) pid → InsLive c wdMs →
    PoolBound c pid pool core dex mkt mint → RecBound c pid receipt pool owner →
    0 < p0.delay → r0.pending = 0 → 0 < req → req ≤ r0.shares → r0.shares ≤ p0.totalShares →
    floorMulDivNat req.toNat (insPoolNav c pool mkt).toNat p0.totalShares.toNat < 2 ^ 64 →
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 → c.slot + p0.delay ≤ slot2 →
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ slot2.toNat) →
    (0 < payout →
      NonExec4 c2 dex mkt dest vault ∧
      pdaDerive (insPoolSeedBytes (InsPoolView.readBytes (c2.acctOrEmpty pool).data).kind mkt
        (InsPoolView.readBytes (c2.acctOrEmpty pool).data).cooldown
        (InsPoolView.readBytes (c2.acctOrEmpty pool).data).delay
        (InsPoolView.readBytes (c2.acctOrEmpty pool).data).bump) (pubkeyToBytes pid) =
        pubkeyToBytes pool ∧
      ConcreteIsOffCurvePda pool ∧ CoreWithdrawPre c2 pool dex mkt dest mint vault core payout) →
    insOk c pid reqMs [owner] (requestWithdrawIx req) = true ∧
    insCpiOkL c2 pid wdMs [owner] (withdrawIx req) cpi linked = true ∧
    WithdrawSettled c2 (runInsCpiL c2 pid wdMs [owner] (withdrawIx req) cpi linked) pool receipt dex mkt dest
      vault payout (withdrawnPool req p0) (withdrawnReceipt p0 req (requestedReceipt c pool mkt req r0))

/-- Concrete outer-existential Audit witness running REAL `Percolator.Core.dispatch` through
    `DelayedExitLive` (with `insFronted > 0`) and paying exact `+payout` into `dest.splAmount`. -/
def DelayedExitLiveRealCoreNV : Prop :=
  ∃ c pid pool receipt owner dex mkt dest mint vault core req slot2,
    let reqMs := requestWithdrawMetas pool receipt owner mkt
    let wdMs := withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    let c2 := { runIns c pid reqMs [owner] (requestWithdrawIx req) with slot := slot2 }
    let pay := insWithdrawPayout c2 pool receipt mkt req
    let cpi := realCoreCpi pid core
    let linked := [pubkeyToBytes core]
    core ≠ pid ∧ core ≠ splTokenProgId ∧ core ≠ systemProgId ∧
    LocalTxSetup c reqMs [owner] (requestWithdrawIx req) pid ∧ InsLive c reqMs ∧
    LocalTxSetup c wdMs [owner] (withdrawIx req) pid ∧ InsLive c wdMs ∧
    0 < p0.delay ∧ r0.pending = 0 ∧ 0 < req ∧ c.slot + p0.delay ≤ slot2 ∧ 0 < pay ∧
    0 < (Market.readBytes (c.acctOrEmpty mkt).data).insFronted ∧
    insOk c pid reqMs [owner] (requestWithdrawIx req) = true ∧
    insCpiOkL c2 pid wdMs [owner] (withdrawIx req) cpi linked = true ∧
    WithdrawSettled c2 (runInsCpiL c2 pid wdMs [owner] (withdrawIx req) cpi linked) pool receipt dex mkt dest
      vault pay (withdrawnPool req p0) (withdrawnReceipt p0 req (requestedReceipt c pool mkt req r0))

/-- Linked (`runInsCpiL`) preservation of `InsOwnedTyped` (and hence `CoreDistinctFromPid`)
    across ALL `InsuranceModule` ops `0..5` and unknown `≥ 6` with REAL `Percolator.Core.dispatch`. -/
def RealCoreInsOwnedTypedPreserved : Prop :=
  ∀ c pid core ms sg ix,
    core ≠ pid → core ≠ splTokenProgId → core ≠ splToken2022ProgId → core ≠ systemProgId →
    pid ≠ Pubkey.zero → pid ≠ splTokenProgId → pid ≠ systemProgId →
    LocalTxSetup c ms sg ix pid → InsLive c ms →
    InsOwnedTyped c pid →
    InsOwnedTyped (runInsCpiL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core]) pid

@[irreducible] def RealCoreExitPromises : Prop :=
  RealCoreSatisfiesWithdrawContract ∧ RealCoreNoForgePid ∧ RealCoreInsOwnedTypedPreserved ∧
  RealCoreWithdrawLive ∧ RealCoreDelayedExitLive ∧ DelayedExitLiveRealCoreNV

end Percolator.Insurance.CrossAudit
