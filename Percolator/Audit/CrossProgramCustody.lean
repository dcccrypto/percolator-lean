import Percolator.Core.Audit.Ledger
import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Core.Dispatch
import LeanSVM.Verify.CalleeLinkDepth

/-!
# Percolator.Audit.CrossProgramCustody

Cross-program user-facing audit promises directly over REAL compiled
`Percolator.InsuranceModule.dispatch` invoking REAL compiled `Percolator.Core.dispatch` via
`CalleeLinkDepth.depthCpiFullHandler` (with classic SPL Token v1 `defaultCpiHandler` at depth 1):

1. **`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`**: from purely pre-state chain facts
   (including Core C13 `dexBucketVaultSolvent`, pool/receipt/market/DEX/vault PDA & SPL transfer
   readiness, and positive cash payout `pay`), executing the real 2-level compiled
   `InsuranceModule.dispatch → Core.dispatch → SPL Token v1` Op 2 (`Withdraw`) transaction:
   - succeeds (`insLinkedOk = true`),
   - preserves **Core Audit C13 (`dexBucketVaultSolvent`)** (`C + I + R + F + B = vaultBalance ≤
     SPL(vault)` in exact `Nat`, zero delegate, zero close authority), and
   - faithfully settles the **depositor's claim** (burns `req` shares from `pool.totalShares` and
     `receipt.shares`, and credits `dest.splAmount` by `pay`).
2. **`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`**: concrete outer-existential (`∃`)
   witness executing a live 2-level compiled `InsuranceModule.dispatch → Core.dispatch → SPL v1`
   withdrawal (`500` shares burned, `2_500` tokens paid out, C13 preserved before and after).

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies `c.slot`.
- **`SplTokenV1`:** Classic SPL Token v1 transfer semantics (`defaultCpiHandler`) at CPI depth 1
  underneath `Percolator.Core.dispatch`.
-/
namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.InsuranceModule Percolator.Insurance.Audit

/-- Two-level linked CPI handler registering real compiled `Percolator.Core.dispatch` at `corePid`
    over classic SPL Token v1 / System fallback (`defaultCpiHandler`). -/
def coreLinkedCpiRuntime (callerPid corePid : Pubkey) : VerifyCpiHandler :=
  let reg : ProgramRegistry := fun k => if k == corePid then some Percolator.Core.dispatch else none
  let fb : VerifyCpiFullHandler := fun m inv => (defaultCpiHandler m inv, none)
  fun m inv => (depthCpiFullHandler reg 2 fb [callerPid] [pubkeyToBytes corePid] m inv).1

/-- Run real compiled `Percolator.InsuranceModule.dispatch` with `linkedCalleeProgs := [corePid]`. -/
abbrev runInsLinked (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) : Chain :=
  let s0 := { serializeTxWithCpi c ms sg ix pid cpi with
    linkedCalleeProgs := [pubkeyToBytes corePid] }
  match Percolator.InsuranceModule.dispatch ACC_MEM_LO s0 with
  | .ok () sPost => commitTx c ms sg sPost
  | .err _ _ => c

/-- Whether real compiled `Percolator.InsuranceModule.dispatch` succeeds with `linkedCalleeProgs := [corePid]`. -/
abbrev insLinkedOk (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) : Bool :=
  LeanSVM.Verify.HandlerContract.Contract.succeeded
    (Percolator.InsuranceModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with
        linkedCalleeProgs := [pubkeyToBytes corePid] })

/-- Standard 10-account `InsuranceModule` Op 2 (`Withdraw`) meta list. -/
def insWithdrawLinkedMetas (pool receipt owner dex mkt dest mint vault tok core : Pubkey)
    (tail : List TxAccMeta) : List TxAccMeta :=
  [ ⟨pool, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨dex, true⟩, ⟨mkt, true⟩,
    ⟨dest, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩, ⟨core, false⟩ ] ++ tail

/-- Purely pre-state readiness for a 2-level linked `InsuranceModule` Op 2 (`Withdraw`) →
    `Core.dispatch` (Op 9/25) → SPL Token v1 execution. -/
structure InsWithdrawCorePreReady (c : Chain)
    (pid core pool receipt owner dex mkt dest mint vault tok : Pubkey)
    (tail : List TxAccMeta) (sg : List Pubkey) (req minOut pay : UInt64) : Prop where
  pidNeCore : pid ≠ core
  pidNeSpl : pid ≠ splTokenProgId
  coreNeSpl : core ≠ splTokenProgId
  coreNe22 : core ≠ splToken2022ProgId
  pidNeSys : pid ≠ systemProgId
  coreNeSys : core ≠ systemProgId
  tokIsSpl : tok = splTokenProgId
  setup : LocalTxSetup c (insWithdrawLinkedMetas pool receipt owner dex mkt dest mint vault tok core tail)
    sg ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩ pid
  funded : (∀ k a, c.accts k = some a → a.lamports ≠ 0) ∧
    (∀ k a, c.accts k = some a → a.owner = splTokenProgId → a.data.size = 165 →
      a.splIsNative ≠ 0 → a.splAmount < a.lamports)
  ownerSig : owner ∈ sg
  poolOwn : (c.acctOrEmpty pool).owner = pid
  poolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
    (c.acctOrEmpty pool).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  poolPda : let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    p0.magic = MAGIC_INS_POOL ∧ p0.core = core ∧ p0.dex = dex ∧ p0.market = mkt ∧
    p0.quoteMint = mint ∧ pool ≠ Pubkey.zero ∧
    LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes pool) = true ∧
    pdaDerive (insPoolSeedBytes p0.kind mkt p0.cooldown p0.delay
      (byteArrayRead (c.acctOrEmpty pool).data InsPoolOff.bump.toNat))
      (pubkeyToBytes pid) = pubkeyToBytes pool
  recReady : let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    (c.acctOrEmpty receipt).owner = pid ∧
    (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat ∧
    r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner ∧
    0 < req ∧ req ≤ r0.shares ∧ r0.shares ≤ p0.totalShares ∧
    (0 < p0.cooldown → r0.depositSlot.toNat + p0.cooldown.toNat ≤ c.slot.toNat) ∧
    (0 < p0.delay → 0 < r0.pending ∧ req ≤ r0.pending ∧ r0.unlock ≤ c.slot)
  mktReady : let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    (c.acctOrEmpty mkt).owner = core ∧ (c.acctOrEmpty mkt).executable = false ∧
    (c.acctOrEmpty mkt).data.size = Market.size.toNat ∧
    m0.magic = MAGIC_MARKET ∧ m0.dex = dex ∧ m0.marketId = p0.marketId ∧
    (if p0.kind == 0 then m0.insuranceAuth else m0.bufferAuth) = pool
  dexReady : let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let d0 := Dex.readBytes (c.acctOrEmpty dex).data
    (c.acctOrEmpty dex).executable = false ∧
    d0.quoteMint = mint ∧
    pay ≤ (if p0.kind == 0 then d0.totalInsurance else d0.totalBuffer) ∧
    pay ≤ d0.vaultBalance ∧
    LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes vault) = true ∧
    pdaDerive (dexVaultSeeds dex d0.vaultBump) (pubkeyToBytes core) = pubkeyToBytes vault
  tokReady : let d0 := Dex.readBytes (c.acctOrEmpty dex).data
    (c.acctOrEmpty tok).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
    (c.acctOrEmpty mint).owner = splTokenProgId ∧ (c.acctOrEmpty mint).data.size = 82 ∧
    byteArrayRead (c.acctOrEmpty mint).data 44 = d0.decimals ∧
    byteArrayRead (c.acctOrEmpty mint).data 45 = 1 ∧
    (c.acctOrEmpty dest).owner = splTokenProgId ∧ (c.acctOrEmpty dest).data.size = 165 ∧
    (c.acctOrEmpty dest).splMint = mint ∧ (c.acctOrEmpty dest).splState = 1 ∧
    (c.acctOrEmpty dest).splAmount.toNat + pay.toNat < 2 ^ 64 ∧
    (c.acctOrEmpty vault).splIsNative = 0 ∧ (c.acctOrEmpty dest).splIsNative = 0 ∧
    (c.acctOrEmpty vault).executable = false ∧ (c.acctOrEmpty dest).executable = false ∧
    pay ≤ (c.acctOrEmpty vault).splAmount
  payVal : pay = insWithdrawPayout c pool receipt mkt req ∧ 0 < pay ∧ minOut ≤ pay

/-- **Cross-program Audit Promise (`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim`)**:
    From purely pre-state facts (`dexBucketVaultSolvent` + `InsWithdrawCorePreReady`), executing
    real compiled `Percolator.InsuranceModule.dispatch` Op 2 calling real compiled
    `Percolator.Core.dispatch` → SPL Token v1 succeeds, preserves **Core Audit C13
    (`dexBucketVaultSolvent`)**, burns `req` shares from `pool.totalShares` and `receipt.shares`,
    and credits `dest.splAmount` by `pay`. -/
def InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaim : Prop :=
  ∀ (c : Chain) (pid core pool receipt owner dex mkt dest mint vault tok : Pubkey)
    (tail : List TxAccMeta) (sg : List Pubkey) (req minOut pay : UInt64),
    let ms := insWithdrawLinkedMetas pool receipt owner dex mkt dest mint vault tok core tail
    let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩
    let cpi := coreLinkedCpiRuntime pid core
    let c' := runInsLinked c pid core ms sg ix cpi
    dexBucketVaultSolvent c core dex vault →
    InsWithdrawCorePreReady c pid core pool receipt owner dex mkt dest mint vault tok tail sg req minOut pay →
    insLinkedOk c pid core ms sg ix cpi = true ∧
    dexBucketVaultSolvent c' core dex vault ∧
    (InsPoolView.readBytes (c'.acctOrEmpty pool).data).totalShares =
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares - req ∧
    (InsReceiptView.readBytes (c'.acctOrEmpty receipt).data).shares =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares - req ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat

/-- **Concrete Non-Vacuity Witness (`InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV`)**:
    Exists a concrete C13-solvent chain `c` and live 2-level linked `InsuranceModule.dispatch →
    Percolator.Core.dispatch → SPL Token v1` Op 2 (`Withdraw`) execution (`insLinkedOk = true`)
    with pinned numerical outcomes (`req = 500`, `pay = 2_500`, `pool.totalShares' = 1_500`,
    `receipt.shares' = 500`, `dex.vaultBalance' = 7_500`, `vault.splAmount' = 7_500`,
    `dest.splAmount' = 22_500`), preserving **Core C13 (`dexBucketVaultSolvent`)** before and after. -/
def InsuranceWithdrawLinkedCoreCpiPreservesC13AndClaimNV : Prop :=
  ∃ (c : Chain) (pid core pool receipt owner dex mkt dest mint vault tok : Pubkey)
    (tail : List TxAccMeta) (sg : List Pubkey) (req minOut pay : UInt64),
    let ms := insWithdrawLinkedMetas pool receipt owner dex mkt dest mint vault tok core tail
    let ix : ByteArray := ⟨⟨[2] ++ u64ToLeBytes req ++ u64ToLeBytes minOut⟩⟩
    let cpi := coreLinkedCpiRuntime pid core
    let c' := runInsLinked c pid core ms sg ix cpi
    req = 500 ∧ pay = 2_500 ∧
    dexBucketVaultSolvent c core dex vault ∧
    InsWithdrawCorePreReady c pid core pool receipt owner dex mkt dest mint vault tok tail sg req minOut pay ∧
    insLinkedOk c pid core ms sg ix cpi = true ∧
    dexBucketVaultSolvent c' core dex vault ∧
    (InsPoolView.readBytes (c'.acctOrEmpty pool).data).totalShares = 1_500 ∧
    (InsReceiptView.readBytes (c'.acctOrEmpty receipt).data).shares = 500 ∧
    (Dex.readBytes (c'.acctOrEmpty dex).data).vaultBalance = 7_500 ∧
    (c'.acctOrEmpty vault).splAmount = 7_500 ∧
    (c'.acctOrEmpty dest).splAmount = 22_500 ∧
    (InsPoolView.readBytes (c'.acctOrEmpty pool).data).totalShares =
      (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares - req ∧
    (InsReceiptView.readBytes (c'.acctOrEmpty receipt).data).shares =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares - req ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat

end Percolator.Audit
