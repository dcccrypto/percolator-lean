import Percolator.Vault.Audit.VaultCpi

/-!
# Percolator.Vault.Audit.VaultSpotEquity

Standalone user-facing audit promises for Issue `#200` Story S03 stated directly over the
REAL compiled `Percolator.PercolatorVault.dispatch` (with ZERO `Percolator.Core`, `Verify/`,
`Proofs/`, `CPI`, or `QueryByte` imports):
- **`S03.b` (`WithdrawVaultSpotEquityCap`):** Every passing Op 3 (`WithdrawVault`) or Op 9
  (`SettleMaturedWithdrawVault`) emits a Core `WithdrawCollateral` CPI payout `pay` (or `pay = 0`
  with empty CPI trace) bounded by `pay ≤ ⌊burn · spotEquity / totalShares⌋`, where `spotEquity`
  is read directly from the pre-state vault portfolio's `PortfolioHeader` bytes.
- **`S03.a` (`VaultSpotNoDilution`):** Op 2 (`DepositVault`, when `totalShares > 0`) spot NAV
  non-dilution: `minted ≤ ⌊deposit · S / spotEquity⌋` (which implies
  `spotEquity · (S + minted) ≤ (spotEquity + deposit) · S`, and Ops 3 & 9 withdrawal non-dilution
  likewise follows from `WithdrawVaultSpotEquityCap`'s `pay ≤ ⌊burn · spotEquity / S⌋`).
- Paired 1-to-1 with concrete outer-existential (`∃`) non-vacuity witnesses
  (`WithdrawVaultSpotEquityCapNV`, `VaultSpotNoDilutionNV`) exercising strictly positive payouts
  and positive deposits.
-/
namespace Percolator.Vault.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

/-! ### Pure Pre-State Equity & Observable CPI-Transfer Views -/

/-- Committed post-transaction `Chain` under REAL `Percolator.PercolatorVault.dispatch` with
    an explicit CPI handler `cpiH`. -/
abbrev runVaultWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : Chain :=
  executeChainTxn c pid
    (fun ptr s => Percolator.PercolatorVault.dispatch ptr { s with cpiHandler := cpiH })
    ms sg ix

/-- Pre-state conservative spot equity (`capital + totalLockedMm`) decoded directly from
    a vault portfolio account's raw `PortfolioHeader` bytes (`Percolator.Layout`). -/
def spotEquityOf (b : ByteArray) : Nat :=
  let p := PortfolioHeader.readBytes b
  p.capital.toNat + p.totalLockedMm.toNat

/-- Observable Core `WithdrawCollateral` CPI payout emitted by a passing Op 3 (`WithdrawVault`)
    or Op 9 (`SettleMaturedWithdrawVault`) run into `post`: either `pay = 0` with zero CPI calls
    (`post.cpiTrace = []`), or `0 < pay` with a single `WithdrawCollateral` CPI to `percProg`
    carrying `pay` as its little-endian `u64` amount (`post.readU64 (inv.dataPtr + 1) = pay`). -/
def WithdrawCpiPayout (post : SvmState) (percProg : Pubkey) (pay : UInt64) : Prop :=
  (pay = 0 ∧ post.cpiTrace = []) ∨
  (0 < pay ∧ ∃ inv, post.cpiTrace = [inv] ∧
    readPubkey post inv.progKeyPtr = percProg ∧
    inv.dataLen = 9 ∧
    post.readU8 inv.dataPtr = IxOp.withdrawCollateral ∧
    post.readU64 (inv.dataPtr + 1) = pay)

/-- Observable Core `DepositCollateral` CPI transfer emitted by a passing Op 2 (`DepositVault`)
    run into `post`: a single `DepositCollateral` CPI to `percProg` carrying `amount` as its
    little-endian `u64` amount (`post.readU64 (inv.dataPtr + 1) = amount`). -/
def DepositCpiTransfer (post : SvmState) (percProg : Pubkey) (amount : UInt64) : Prop :=
  ∃ inv, post.cpiTrace = [inv] ∧
    readPubkey post inv.progKeyPtr = percProg ∧
    inv.dataLen = 9 ∧
    post.readU8 inv.dataPtr = IxOp.depositCollateral ∧
    post.readU64 (inv.dataPtr + 1) = amount

/-! ### Story S03.b: `WithdrawVaultSpotEquityCap` (Ops 3 & 9) -/

/-- **Story S03.b (`WithdrawVaultSpotEquityCap`):** Under `LocalTxSetup c ms sg ix pid` and ANY
    CPI handler `cpiH : VerifyCpiHandler`, every passing Op 3 (`WithdrawVault`) or Op 9
    (`SettleMaturedWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch` enforces
    `0 < burn ≤ r0.shares ≤ v0.totalShares` and `spotEquity < 2 ^ 64` (read directly from
    `vaultPfl`'s pre-state `PortfolioHeader` bytes), emits an observable Core `WithdrawCollateral`
    CPI request (`WithdrawCpiPayout`, or zero CPI when `pay = 0`) whose **requested CPI amount**
    `pay` satisfies `pay ≤ ⌊burn · spotEquity / v0.totalShares⌋` and `pay ≤ spotEquity`, and
    commits `v1.totalShares = v0.totalShares - burn` whenever `(c.acctOrEmpty vault.key).lamports ≠ 0`.
    Scope boundary: bounds the requested CPI payout against pre-state spot equity under arbitrary
    `cpiH` (post-CPI portfolio equity updates and actual SPL token movements are proved under linked
    `coreSplCpiHandler` in `Percolator/Vault/CrossAudit.lean`). -/
def WithdrawVaultSpotEquityCap : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size →
    (byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 9) →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest
        pay,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let c' := runVaultWith c pid ms sg ix cpiH
      let v1 := readVault (c'.acctOrEmpty vault.key).data
      let burn := if byteArrayRead ix 0 = 3 then byteArrayReadU64 ix 1 else r0.pendingWithdrawShares
      let spotEquity := spotEquityOf (c.acctOrEmpty vaultPfl.key).data
      WithdrawCpiPayout post percProg.key pay ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      spotEquity < 2 ^ 64 ∧
      pay.toNat ≤ burn.toNat * spotEquity / v0.totalShares.toNat ∧
      pay.toNat ≤ spotEquity ∧
      ((c.acctOrEmpty vault.key).lamports ≠ 0 → v1.totalShares = v0.totalShares - burn)

/-! ### Story S03.a: `VaultSpotNoDilution` (`dispatch_spot_no_dilution`, Op 2) -/

/-- **Story S03.a (`VaultSpotNoDilution` — `dispatch_spot_no_dilution`):** Under
    `LocalTxSetup c ms sg ix pid` and ANY CPI handler `cpiH : VerifyCpiHandler`, every passing
    Op 2 (`DepositVault`) on REAL `Percolator.PercolatorVault.dispatch` emits a
    `DepositCollateral(deposit)` CPI request (`0 < deposit`) and, whenever `0 < v0.totalShares`
    and `(c.acctOrEmpty vault.key).lamports ≠ 0`, commits
    `0 < minted = v1.totalShares - v0.totalShares` with `v0.totalShares + minted < 2 ^ 64`,
    `0 < spotEquity`, `spotEquity + deposit < 2 ^ 64`, and
    `minted ≤ ⌊deposit · S / spotEquity⌋` (which implies spot NAV non-dilution
    `spotEquity · (S + minted) ≤ (spotEquity + deposit) · S` in pure `Nat`, while withdrawal
    non-dilution for Ops 3 & 9 likewise follows from `WithdrawVaultSpotEquityCap`).
    Scope boundary: bounds the requested `DepositCpiTransfer` amount against pre-state spot
    equity under arbitrary `cpiH`. -/
def VaultSpotNoDilution : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
        tokProg :: percProg :: rest ∧
      let deposit := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let c' := runVaultWith c pid ms sg ix cpiH
      let v1 := readVault (c'.acctOrEmpty vault.key).data
      let spotEquity := spotEquityOf (c.acctOrEmpty vaultPfl.key).data
      0 < deposit ∧
      DepositCpiTransfer post percProg.key deposit ∧
      (0 < v0.totalShares → (c.acctOrEmpty vault.key).lamports ≠ 0 →
        let minted := v1.totalShares - v0.totalShares
        0 < spotEquity ∧
        spotEquity + deposit.toNat < 2 ^ 64 ∧
        0 < minted ∧
        v0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧
        v1.totalShares = v0.totalShares + minted ∧
        minted.toNat ≤ deposit.toNat * v0.totalShares.toNat / spotEquity)

/-! ### Paired Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses -/

/-- Paired concrete witness for `WithdrawVaultSpotEquityCap` (`S03.b`): exhibits BOTH a passing
    Op 3 (`WithdrawVault`, with live vault `lamports ≠ 0` and committed share burn) AND a passing
    Op 9 (`SettleMaturedWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch` with strictly
    positive payouts `0 < pay` satisfying `pay ≤ ⌊burn · spotEquity / totalShares⌋`. -/
def WithdrawVaultSpotEquityCapNV : Prop :=
  ∃ c3 c9 pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid
      burn3 cpiH post3 post9 pay3 pay9,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix3 := withdrawVaultIx burn3
    let ix9 := settleMaturedIx
    let v3 := readVault (c3.acctOrEmpty vault).data
    let c3' := runVaultWith c3 pid ms [owner] ix3 cpiH
    let v3' := readVault (c3'.acctOrEmpty vault).data
    let eq3 := spotEquityOf (c3.acctOrEmpty pfl).data
    let v9 := readVault (c9.acctOrEmpty vault).data
    let r9 := readReceipt (c9.acctOrEmpty receipt).data
    let eq9 := spotEquityOf (c9.acctOrEmpty pfl).data
    LocalTxSetup c3 ms [owner] ix3 pid ∧ (c3.acctOrEmpty vault).lamports ≠ 0 ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = 3 ∧
    vaultDispatchWith c3 pid ms [owner] ix3 cpiH = .ok () post3 ∧
    WithdrawCpiPayout post3 corePid pay3 ∧
    0 < burn3 ∧ 0 < pay3 ∧
    v3'.totalShares = v3.totalShares - burn3 ∧
    pay3.toNat ≤ burn3.toNat * eq3 / v3.totalShares.toNat ∧
    LocalTxSetup c9 ms [] ix9 pid ∧
    0 < ix9.size ∧ byteArrayRead ix9 0 = 9 ∧
    vaultDispatchWith c9 pid ms [] ix9 cpiH = .ok () post9 ∧
    WithdrawCpiPayout post9 corePid pay9 ∧
    0 < r9.pendingWithdrawShares ∧ 0 < pay9 ∧
    pay9.toNat ≤ r9.pendingWithdrawShares.toNat * eq9 / v9.totalShares.toNat

/-- Paired concrete witness for `VaultSpotNoDilution` (`S03.a`): exhibits a passing positive
    Op 2 (`DepositVault`, `0 < v0.totalShares`, `0 < minted`) on REAL
    `Percolator.PercolatorVault.dispatch` with a live vault account (`lamports ≠ 0`) satisfying
    `minted ≤ ⌊deposit · S / spotEquity⌋`. -/
def VaultSpotNoDilutionNV : Prop :=
  ∃ cDep pid vault receipt owner tok dex pfl mint dexVault tokProg corePid
      deposit cpiH postDep,
    let msDep := depositVaultMetas vault receipt owner tok dex pfl mint dexVault tokProg corePid
    let ixDep := depositVaultIx deposit
    let vDep0 := readVault (cDep.acctOrEmpty vault).data
    let cDep' := runVaultWith cDep pid msDep [owner] ixDep cpiH
    let vDep1 := readVault (cDep'.acctOrEmpty vault).data
    let eqDep := spotEquityOf (cDep.acctOrEmpty pfl).data
    let minted := vDep1.totalShares - vDep0.totalShares
    LocalTxSetup cDep msDep [owner] ixDep pid ∧ (cDep.acctOrEmpty vault).lamports ≠ 0 ∧
    0 < ixDep.size ∧ byteArrayRead ixDep 0 = 2 ∧
    vaultDispatchWith cDep pid msDep [owner] ixDep cpiH = .ok () postDep ∧
    DepositCpiTransfer postDep corePid deposit ∧
    0 < deposit ∧ 0 < vDep0.totalShares ∧ 0 < minted ∧
    vDep1.totalShares = vDep0.totalShares + minted ∧
    minted.toNat ≤ deposit.toNat * vDep0.totalShares.toNat / eqDep

/-! ### Story S03 Bundle -/

def VaultSpotEquityPromises : Prop :=
  WithdrawVaultSpotEquityCap ∧ VaultSpotNoDilution ∧
  WithdrawVaultSpotEquityCapNV ∧ VaultSpotNoDilutionNV

end Percolator.Vault.Audit
