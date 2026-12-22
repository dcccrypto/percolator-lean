import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.TradeAndLiq

/-!
# Percolator.Core.Audit.Ledger

Canonical chain-level Core audit ledgers directly over REAL compiled `Percolator.Core.dispatch`:
  - **C13 (`CoreBucketVaultLedger` + `CoreBucketVaultLedgerNV`):** DEX 5-bucket conservation
    (`totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer = vaultBalance`)
    backed by the real SPL Token v1 vault (`SPL(dex.vault) ≥ C + I + R + F + B`, exact `Nat`, no
    wrap), proved at Genesis (`InitDex`, Op 0), preserved across single steps, and carried
    inductively over ALL multi-step `CoreAuditReachable` chains from Genesis with ZERO per-step
    `VaultLive` premise.
  - **C14 (`PflMarginHeaderLedger` + `PflMarginHeaderLedgerNV`):** Portfolio header margin-sum
    synchronization (`pflTotalsExact`), proved at Genesis (`InitPortfolio`, Op 5), preserved across
    single steps, and carried inductively over ALL multi-step `CoreAuditReachable` chains from
    Genesis with ZERO per-step `VaultLive` premise.
  - **P6 Reachable (`WithdrawCollateralIMReachable` + `WithdrawCollateralIMReachableNV`):**
    Unconditional `WithdrawCollateral` IM safety at current marks on EVERY `CoreAuditReachable`
    chain state (composing C14 directly into Op 7 in Audit, with ZERO `pflTotalsExact` premise and
    ZERO `VaultLive` premise).

Note on `PortfolioHeader.legCount`: `InitPortfolio` zeroes `legCount` (`0`) alongside `activeLegCount = 0`.
Live leg operations scan the 8 fixed slots directly via `leg.active` without mutating `legCount`.

## Named Trust Assumptions
- **`VaultPdaScoped`:** The DEX vault key is an off-curve PDA derived from `(TAG_DEX_VAULT, dexKey,
  vaultBump)` with no SHA-256 collision on the transaction's slot-0 DEX seed, and cannot sign top-level txs.
- **`auditLedgerFunds` (Genesis only) / `defaultCpiHandler`:** Pre-genesis accounts hold nonzero
  lamports and native wSOL accounts hold `splAmount < lamports` (carried inductively by
  `CoreAuditReachable`, never re-assumed per step). Classic SPL Token v1 transfer semantics.
- **`matcherCtxZeroAtExit` (Op 23 fallback only):** Non-Agave matcher-CPI hypothesis needed only
  when pre-state `matcherCtx` is all-zero (when pre-state `matcherCtx` has any nonzero byte, the
  pinned `CpiPolicyAgave` model alone suffices). -/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Pure `Layout`-Level Ledger Predicates -/

/-- Canonical PDA seed bytes for a DEX's SPL vault (`"dvlt" || dexKey || bump`). -/
def dexVaultSeeds (dexKey : Pubkey) (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT dexKey bump

/-- Scoped off-curve PDA derivation and single-tx slot-0 non-collision for a DEX vault. -/
def vaultPdaScoped (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8) (ms : List TxAccMeta) : Prop :=
  LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes vaultKey) = true ∧
  pdaDerive (dexVaultSeeds dexKey vaultBump) (pubkeyToBytes pid) = pubkeyToBytes vaultKey ∧
  (∀ b : UInt8, pdaDerive (dexVaultSeeds dexKey b) (pubkeyToBytes pid) = pubkeyToBytes vaultKey →
    b = vaultBump) ∧
  (∀ m b, ms[0]? = some m →
    pdaDerive (dexVaultSeeds m.key b) (pubkeyToBytes pid) = pubkeyToBytes vaultKey →
    m.key = dexKey ∧ b = vaultBump)

/-- Number of active leg slots (`0..7`) in raw portfolio account bytes `d`. -/
def activeLegCount (d : ByteArray) : Nat :=
  (List.range MAX_LEGS.toNat).foldl
    (fun acc j => if (legAt d j).active = 0 then acc else acc + 1) 0

/-- Per-market global invariant maintained by all 21 live Core opcodes. -/
def mktLedgerInv (m : Market) : Prop :=
  m.adlLong ≤ ADL_ONE ∧ m.adlShort ≤ ADL_ONE ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  (m.realizedPool = 0 ∨ m.insFronted = 0) ∧ (m.maxFrontBps = 0 → m.insFronted = 0) ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat)

/-- **C13 Core DEX 5-Bucket ↔ Real SPL Vault Solvency Invariant:**
    `dexKey` holds an initialized `pid`-owned `Dex` whose 5 accounting buckets
    (`totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer`) equal
    `vaultBalance`, and whose pinned SPL Token v1 vault account at `vaultKey` holds at least
    `vaultBalance` (hence `SPL(vault) ≥ C + I + R + F + B` in exact `Nat`, no wrap) with
    no delegate or close authority. -/
def dexBucketVaultSolvent (c : Chain) (pid dexKey vaultKey : Pubkey) : Prop :=
  ∃ dA vA,
    c.accts dexKey = some dA ∧ dA.owner = pid ∧ dA.data.size = Dex.size.toNat ∧
    (Dex.readBytes dA.data).magic = MAGIC_DEX ∧ (Dex.readBytes dA.data).vaultPda = vaultKey ∧
    dexBucketSum (Dex.readBytes dA.data) = (Dex.readBytes dA.data).vaultBalance.toNat ∧
    c.accts vaultKey = some vA ∧ vA.owner = splTokenProgId ∧ vA.data.size = 165 ∧
    vA.splState = 1 ∧ vA.splMint = (Dex.readBytes dA.data).quoteMint ∧
    vA.splOwner = vaultKey ∧ vA.splDelegateOpt = 0 ∧ vA.splCloseAuthOpt = 0 ∧
    (Dex.readBytes dA.data).vaultBalance.toNat ≤ vA.splAmount.toNat ∧
    dexBucketSum (Dex.readBytes dA.data) ≤ vA.splAmount.toNat

/-- Full inductive chain-level Core ledger invariant for DEX `(pid, dexKey, vaultKey)`:
    C13 bucket↔vault solvency + market risk invariant on all DEX markets + C14 `pflTotalsExact`
    on all DEX portfolios. -/
def coreChainLedgerInv (c : Chain) (pid dexKey vaultKey : Pubkey) : Prop :=
  dexBucketVaultSolvent c pid dexKey vaultKey ∧
  (∀ k a, c.accts k = some a → a.owner = pid → a.data.size = Market.size.toNat →
    (Market.readBytes a.data).magic = MAGIC_MARKET → (Market.readBytes a.data).dex = dexKey →
    mktLedgerInv (Market.readBytes a.data)) ∧
  (∀ k a, c.accts k = some a → a.owner = pid → a.data.size = PflOff.size.toNat →
    (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
    (PortfolioHeader.readBytes a.data).dex = dexKey →
    pflTotalsExact a.data)

/-- Pure SDK-level Token-2022 CPI isolation guard (equivalent to `Token2022NoOwnerEscalation`):
    every successful Token-2022 invocation preserves info metadata (`owner`, `key`, `dataLen`) and
    writes only within original writable Token-2022-owned account data spans. -/
def token2022CpiIsolated (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv, isProgInv splToken2022ProgId mem inv →
    h mem inv = (0, mem') →
    (∀ i ∈ inv.infos, memEqRange mem' mem i.ownerPtr 32 ∧
      memEqRange mem' mem i.keyPtr 32 ∧ memEqRange mem' mem (i.lamportsPtr + 8) 8) ∧
    (∀ x, (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
      memEq32 mem i.ownerPtr inv.progKeyPtr = true → ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
      mem' x = mem x)

/-- Opcode is one of the 5 vault-outflow opcodes (`7, 9, 12, 21, 25`). -/
def isCoreOutflowOp (op : UInt8) : Prop :=
  op = IxOp.withdrawCollateral ∨ op = IxOp.withdrawInsurance ∨ op = IxOp.liquidate ∨
  op = IxOp.claimReward ∨ op = IxOp.withdrawBuffer

/-- Carried lamport-liveness and native-SPL reserve invariant on chain `c` (mirrors `LedgerFunds`
    using pure SDK primitives, eliminating per-step `VaultLive` re-assumption). -/
def auditLedgerFunds (c : Chain) : Prop :=
  (∀ k a, c.accts k = some a → a.lamports ≠ 0) ∧
  (∀ k a, c.accts k = some a →
    a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → a.splAmount < a.lamports)

/-- What Solana does at the end of a transaction: accounts left with zero lamports disappear.
    Everything else stays as it is in `raw`. -/
def emptyAccountsRemoved (raw : Chain) : Chain :=
  { raw with
    accts := fun k => (raw.accts k).filter fun a => a.lamports != 0
    keysConsistent := fun k a h => raw.keysConsistent k a (Option.filter_eq_some_iff.mp h).1 }

/-- One instruction of another program `ext` under the Solana runtime rules
    (`AgaveExternalIxStep`): any key may sign except the vault PDA `vaultKey`. -/
def anyoneButVaultStep (vaultKey ext : Pubkey) (c raw : Chain) : Prop :=
  AgaveExternalIxStep ext (fun _ => False) (fun _ => False) (· ≠ vaultKey) c raw

/-- **Assumption about the deployed SPL Token program, not a Solana runtime rule** (lean-svm's
    token rule does not give it): (a) an initialized token account owned by the vault PDA, with no
    delegate or close authority, so that no authority of it can sign, keeps nonzero lamports;
    (b) `auditLedgerFunds` is preserved. -/
def splTokenLamportRule (vaultKey : Pubkey) (c raw : Chain) : Prop :=
  (∀ k a a', c.accts k = some a → a.isInitSplTokenV1 → a.splOwner = vaultKey →
    a.splDelegateOpt = 0 → a.splCloseAuthOpt = 0 → raw.accts k = some a' → a'.lamports ≠ 0) ∧
  (auditLedgerFunds c → auditLedgerFunds (emptyAccountsRemoved raw))

/-- Non-Agave matcher-CPI hypothesis (`matcherCtxZeroAtExit`): if a foreign callee mutates a
    writable callee-owned account's owner, then the account's data is still all-zero at CPI exit.
    Not implied by Agave alone (which allows a callee to `assign` a zeroed account and then CPI the
    new owner to write nonzero bytes before returning), needed only when pre-state `matcherCtx` is
    all-zero. When pre-state `matcherCtx` has any nonzero byte, `CpiPolicyAgave` alone suffices. -/
def matcherCtxZeroAtExit (pid : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv → ¬ isProgInv pid mem inv →
    h mem inv = (0, mem') →
    ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      (∃ x, inSpan info.ownerPtr 32 x ∧ mem' x ≠ mem x) →
      ∀ j, j < info.dataLen.toNat → mem' (info.dataPtr + UInt64.ofNat j) = 0

/-- Audit-level Genesis + multi-step Core reachability inductive (`#229`, `#245`, `#247`) with
    **zero** per-step `VaultLive` / reserve re-assumption:
    - `genesis`: starts from pre-genesis `c0` satisfying `auditLedgerFunds c0` and a passing
      non-native `InitDex` (Op 0) establishing DEX `(pid, dexKey, vaultKey)`.
    - `idle`: clock tick / no-op preserving `accts`.
    - `coreStep`: ANY `runCoreWithCpi` transaction on REAL `Percolator.Core.dispatch` under
      `AgaveTxBounds`, `CpiPolicyAgave`, `token2022CpiIsolated`, `vaultKey ∉ sg`, and
      `vaultPdaScoped`, covering all 21 live Core opcodes plus dead/failing opcodes (rollbacks
      need zero eligibility premises, Op 0 needs non-native mint or positive rent under
      `defaultCpiHandler`, and Op 23 uses the disjunction matching `invokeMatcher_owner_kept`:
      either pre-state `matcherCtx` has a nonzero byte, or `matcherCtxZeroAtExit`). Model note: the
      first disjunct rests on the pinned `CpiPolicyAgave` (`ChainExt.lean:684`, `memAllZero` on
      CPI-entry memory). Real Agave checks zeroed data at `assign` time after deserialization, so
      it is a model-level guarantee, not an unconditional real-Agave runtime rule.
    - `otherProgram`: an instruction of any program other than `pid` and SPL Token (including
      System and Token-2022).
    - `splToken`: any classic SPL Token instruction, under `splTokenLamportRule`.

    **NOT covered:**
    - `FreezeAccount`: lean-svm's token rule keeps every initialized token account in state 1.
      `InitDex` with `allowFreeze = 0` rejects a classic SPL mint that has a freeze authority;
      with the `allowFreeze = 1` opt-in such a mint is accepted, and its authority freezing the
      vault is outside this model.
    - Core entered by CPI from the Vault or Insurance program.
    - Transactions whose CPIs write accounts that the outer program does not own.
    - A Token-2022 `InitDex` of another DEX.

    There is no worked example yet of a state reached through `otherProgram` or `splToken`. -/
inductive CoreAuditReachable (pid dexKey vaultKey : Pubkey) (vaultBump : UInt8) (c0 : Chain) :
    Chain → Prop where
  | genesis {ms sg ix dex admin mint vault tokProg sysProg rest}
      (hFunds0 : auditLedgerFunds c0) (hNe22 : pid ≠ splToken2022ProgId)
      (hSetup : LocalTxSetup c0 ms sg ix pid)
      (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.initDex)
      (hOk : coreOk c0 pid ms sg ix = true)
      (hMs : ms = dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest)
      (hDex : dex.key = dexKey) (hVault : vault.key = vaultKey)
      (hNonNatMint : mint.key ≠ nativeMintPubkey)
      (hNoPre : ∀ k a, k ≠ dexKey → k ≠ admin.key → k ≠ vaultKey → c0.accts k = some a →
        a.owner = pid →
        ((a.data.size = Market.size.toNat ∧ (Market.readBytes a.data).magic = MAGIC_MARKET →
            (Market.readBytes a.data).dex ≠ dexKey) ∧
         (a.data.size = PflOff.size.toNat ∧ (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
            (PortfolioHeader.readBytes a.data).dex ≠ dexKey)))
      (hNoFresh : ∀ k, k ≠ dexKey → k ≠ admin.key → k ≠ vaultKey →
        c0.accts k = none → metaIsWritable ms k = false)
      (hAdm : (runCore c0 pid ms sg ix).accts admin.key = none ∨
        ∀ aA, (runCore c0 pid ms sg ix).accts admin.key = some aA → aA.owner ≠ pid) :
      CoreAuditReachable pid dexKey vaultKey vaultBump c0 (runCore c0 pid ms sg ix)
  | idle {c c'} (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c)
      (hSame : c'.accts = c.accts) :
      CoreAuditReachable pid dexKey vaultKey vaultBump c0 c'
  | coreStep {c ms sg ix hCpi}
      (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c)
      (hB : AgaveTxBounds c ms sg ix)
      (hPol : CpiPolicyAgave pid hCpi) (h22 : token2022CpiIsolated hCpi)
      (hNe22 : pid ≠ splToken2022ProgId) (hNoVaultSg : vaultKey ∉ sg)
      (hSc : vaultPdaScoped pid dexKey vaultKey vaultBump ms)
      (hElig : coreOkWithCpi c pid ms sg ix hCpi = true →
        (byteArrayRead ix 0 = IxOp.initDex → hCpi = defaultCpiHandler ∧
          ((ms[2]?.map TxAccMeta.key).getD Pubkey.zero ≠ nativeMintPubkey ∨
            (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64))) ∧
        (byteArrayRead ix 0 = IxOp.tradeWithMatcher →
          (∃ j, j < (c.acctOrEmpty ((ms[5]?.map TxAccMeta.key).getD Pubkey.zero)).data.size ∧
            byteArrayRead (c.acctOrEmpty ((ms[5]?.map TxAccMeta.key).getD Pubkey.zero)).data j ≠ 0) ∨
          matcherCtxZeroAtExit pid hCpi)) :
      CoreAuditReachable pid dexKey vaultKey vaultBump c0 (runCoreWithCpi c pid ms sg ix hCpi)
  | otherProgram {c raw ext} (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c)
      (hNePid : ext ≠ pid) (hNeSpl : ext ≠ splTokenProgId)
      (hRun : anyoneButVaultStep vaultKey ext c raw) :
      CoreAuditReachable pid dexKey vaultKey vaultBump c0 (emptyAccountsRemoved raw)
  | splToken {c raw} (hReach : CoreAuditReachable pid dexKey vaultKey vaultBump c0 c)
      (hNePid : splTokenProgId ≠ pid)
      (hRun : anyoneButVaultStep vaultKey splTokenProgId c raw)
      (hSpl : splTokenLamportRule vaultKey c raw) :
      CoreAuditReachable pid dexKey vaultKey vaultBump c0 (emptyAccountsRemoved raw)

/-! ### C13 — Core Bucket↔Vault Solvency Ledger & Non-Vacuity Witness -/

/-- **C13 Core Bucket↔Vault Solvency Ledger:**
    1. **Genesis (`InitDex`, Op 0):** Every passing `InitDex` initializes all 5 buckets and
       `vaultBalance` to `0` and establishes `dexBucketVaultSolvent` (and full `coreChainLedgerInv`
       under the three Genesis isolation premises: no pre-existing initialized markets/portfolios
       pointing to `dex.key`, no newly created writable absent accounts outside `{dex, admin, vault}`,
       and `admin` absent or not `pid`-owned post-init).
    2. **All-21-Op Step Preservation (`runCoreWithCpi` under ANY `CpiPolicyAgave` +
       `token2022CpiIsolated` handler, covering all 21 live Core ops including Op 23
       `TradeWithMatcher` + dead/failing ops):** Starting from any `coreChainLedgerInv` state,
       EVERY `runCoreWithCpi` transaction on REAL `Percolator.Core.dispatch` preserves
       `coreChainLedgerInv` (hence `dexBucketVaultSolvent` and `SPL(vault) ≥ C + I + R + F + B`),
       obeys `spl_pre + vaultBal_post ≤ spl_post + vaultBal_pre`, and never decreases `SPL(vault)`
       outside the 5 outflow opcodes `{7, 9, 12, 21, 25}`. -/
def CoreBucketVaultLedger : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initDex → coreOk c pid ms sg ix = true →
    ∃ dex admin mint vault tokProg sysProg rest d' v',
      ms = dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest ∧
      let c' := runCore c pid ms sg ix
      c'.accts dex.key = some d' ∧ c'.accts vault.key = some v' ∧
      let b1 := Dex.readBytes d'.data
      b1.vaultBalance = 0 ∧ b1.totalCapital = 0 ∧ b1.totalInsurance = 0 ∧
      b1.totalResidual = 0 ∧ b1.totalRewards = 0 ∧ b1.totalBuffer = 0 ∧
      dexBucketSum b1 = 0 ∧ 0 ≤ v'.splAmount.toNat ∧
      dexBucketVaultSolvent c' pid dex.key vault.key ∧
      ((∀ k a, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key → c.accts k = some a →
          a.owner = pid →
          ((a.data.size = Market.size.toNat ∧ (Market.readBytes a.data).magic = MAGIC_MARKET →
              (Market.readBytes a.data).dex ≠ dex.key) ∧
           (a.data.size = PflOff.size.toNat ∧ (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
              (PortfolioHeader.readBytes a.data).dex ≠ dex.key))) →
        (∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
          c.accts k = none → metaIsWritable ms k = false) →
        (c'.accts admin.key = none ∨ ∀ aA, c'.accts admin.key = some aA → aA.owner ≠ pid) →
        coreChainLedgerInv c' pid dex.key vault.key)) ∧
  (∀ c pid dexKey vaultKey vaultBump ms sg ix hCpi,
    coreChainLedgerInv c pid dexKey vaultKey →
    AgaveTxBounds c ms sg ix → VaultLive c ms →
    CpiPolicyAgave pid hCpi → token2022CpiIsolated hCpi →
    pid ≠ splToken2022ProgId → vaultKey ∉ sg →
    vaultPdaScoped pid dexKey vaultKey vaultBump ms →
    let c' := runCoreWithCpi c pid ms sg ix hCpi
    coreChainLedgerInv c' pid dexKey vaultKey ∧
    dexBucketVaultSolvent c' pid dexKey vaultKey ∧
    (c.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c'.acctOrEmpty dexKey).data).vaultBalance.toNat ≤
    (c'.acctOrEmpty vaultKey).splAmount.toNat +
      (Dex.readBytes (c.acctOrEmpty dexKey).data).vaultBalance.toNat ∧
    ((ix.size = 0 ∨ ¬ isCoreOutflowOp (byteArrayRead ix 0)) →
      (c.acctOrEmpty vaultKey).splAmount.toNat ≤ (c'.acctOrEmpty vaultKey).splAmount.toNat)) ∧
  (∀ pid dexKey vaultKey vaultBump c0 c,
    CoreAuditReachable pid dexKey vaultKey vaultBump c0 c →
    auditLedgerFunds c ∧ coreChainLedgerInv c pid dexKey vaultKey ∧
    dexBucketVaultSolvent c pid dexKey vaultKey)

/-- Concrete 4-step live chain witness (`InitDex` → `InitPortfolio` → `DepositCollateral` →
    `WithdrawCollateral`) on REAL `Percolator.Core.dispatch` establishing Genesis `0`-bucket
    solvency and preserving `coreChainLedgerInv` + `dexBucketVaultSolvent` with strictly positive
    post-trade/withdraw vault and bucket balances. -/
def CoreBucketVaultLedgerNV : Prop :=
  ∃ c0 pid dex admin mint vault vaultBump pfl owner userTok sysProg
      ix0 ix1 ix2 ix3 d1 v1 d3 v3 d4 v4,
    let ms0 := initDexMetas dex admin mint vault splTokenProgId sysProg
    let ms1 := initPortfolioMetas dex pfl owner
    let ms2 := vault7Metas dex pfl owner userTok mint vault
    let ms3 := vault7Metas dex pfl owner userTok mint vault
    let c1 := runCore c0 pid ms0 [admin] ix0
    let c2 := runCore c1 pid ms1 [owner] ix1
    let c3 := runCore c2 pid ms2 [owner] ix2
    let c4 := runCore c3 pid ms3 [owner] ix3
    pid ≠ splToken2022ProgId ∧
    LocalTxSetup c0 ms0 [admin] ix0 pid ∧ Live c0 ms0 ∧
    0 < ix0.size ∧ byteArrayRead ix0 0 = IxOp.initDex ∧ coreOk c0 pid ms0 [admin] ix0 = true ∧
    c1.accts dex = some d1 ∧ c1.accts vault = some v1 ∧
    dexBucketSum (Dex.readBytes d1.data) = 0 ∧ v1.splAmount = 0 ∧
    coreChainLedgerInv c1 pid dex vault ∧
    LocalTxSetup c1 ms1 [owner] ix1 pid ∧ VaultLive c1 ms1 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms1 ∧
    0 < ix1.size ∧ byteArrayRead ix1 0 = IxOp.initPortfolio ∧ coreOk c1 pid ms1 [owner] ix1 = true ∧
    coreChainLedgerInv c2 pid dex vault ∧
    LocalTxSetup c2 ms2 [owner] ix2 pid ∧ VaultLive c2 ms2 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms2 ∧
    0 < ix2.size ∧ byteArrayRead ix2 0 = IxOp.depositCollateral ∧ coreOk c2 pid ms2 [owner] ix2 = true ∧
    c3.accts dex = some d3 ∧ c3.accts vault = some v3 ∧
    0 < dexBucketSum (Dex.readBytes d3.data) ∧ coreChainLedgerInv c3 pid dex vault ∧
    LocalTxSetup c3 ms3 [owner] ix3 pid ∧ VaultLive c3 ms3 ∧ vault ∉ [owner] ∧
    vaultPdaScoped pid dex vault vaultBump ms3 ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = IxOp.withdrawCollateral ∧ coreOk c3 pid ms3 [owner] ix3 = true ∧
    c4.accts dex = some d4 ∧ c4.accts vault = some v4 ∧
    0 < dexBucketSum (Dex.readBytes d4.data) ∧
    dexBucketSum (Dex.readBytes d4.data) < dexBucketSum (Dex.readBytes d3.data) ∧
    dexBucketSum (Dex.readBytes d4.data) ≤ v4.splAmount.toNat ∧
    coreChainLedgerInv c4 pid dex vault

/-! ### C14 — Portfolio Header Margin Ledger & Non-Vacuity Witness -/

/-- **C14 Portfolio Header Margin Ledger (`pflTotalsExact`):**
    1. **Genesis (`InitPortfolio`, Op 5):** Every passing `InitPortfolio` produces an initialized
       portfolio with all 8 leg slots inactive, `activeLegCount = 0`, `legCount = 0`,
       `totalLockedMm = totalMm = totalIm = 0`, and `pflTotalsExact`.
    2. **All-21-Op Step Preservation (`runCoreWithCpi` under ANY `CpiPolicyAgave` +
       `token2022CpiIsolated` handler, covering all 21 live Core ops including Op 23
       `TradeWithMatcher` + dead/failing ops):** Starting from any `coreChainLedgerInv` state,
       EVERY `runCoreWithCpi` transaction on REAL `Percolator.Core.dispatch` preserves
       `pflTotalsExact` on every initialized portfolio belonging to `dexKey`. -/
def PflMarginHeaderLedger : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initPortfolio → coreOk c pid ms sg ix = true →
    ∃ dex pfl owner rest p',
      ms = dex :: pfl :: owner :: rest ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let h := PortfolioHeader.readBytes p'.data
      h.magic = MAGIC_PORTFOLIO ∧ h.dex = dex.key ∧
      h.legCount = 0 ∧ activeLegCount p'.data = 0 ∧
      h.totalLockedMm = 0 ∧ h.totalMm = 0 ∧ h.totalIm = 0 ∧
      (∀ j, j < MAX_LEGS.toNat →
        (legAt p'.data j).active = 0 ∧ (legAt p'.data j).lockedMm = 0 ∧
        (legAt p'.data j).cachedMm = 0 ∧ (legAt p'.data j).cachedIm = 0) ∧
      pflTotalsExact p'.data) ∧
  (∀ c pid dexKey vaultKey vaultBump ms sg ix hCpi,
    coreChainLedgerInv c pid dexKey vaultKey →
    AgaveTxBounds c ms sg ix → VaultLive c ms →
    CpiPolicyAgave pid hCpi → token2022CpiIsolated hCpi →
    pid ≠ splToken2022ProgId → vaultKey ∉ sg →
    vaultPdaScoped pid dexKey vaultKey vaultBump ms →
    ∀ k p', (runCoreWithCpi c pid ms sg ix hCpi).accts k = some p' →
      p'.owner = pid → p'.data.size = PflOff.size.toNat →
      (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO →
      (PortfolioHeader.readBytes p'.data).dex = dexKey →
      pflTotalsExact p'.data) ∧
  (∀ pid dexKey vaultKey vaultBump c0 c,
    CoreAuditReachable pid dexKey vaultKey vaultBump c0 c →
    ∀ k p', c.accts k = some p' →
      p'.owner = pid → p'.data.size = PflOff.size.toNat →
      (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO →
      (PortfolioHeader.readBytes p'.data).dex = dexKey →
      pflTotalsExact p'.data)

/-- Concrete outer-existential witness for C14: instantiates both (a) `PflMarginHeaderLedger.1`
    on a live `InitPortfolio` Genesis tx (`activeLegCount = 0`, `legCount = 0`, `pflTotalsExact`)
    and (b) `PflMarginHeaderLedger.2` directly on a live active-1-leg `WithdrawCollateral` step
    over REAL `Percolator.Core.dispatch` preserving `pflTotalsExact` with an open leg and strictly
    positive `totalIm`, `totalMm`, and `totalLockedMm`. -/
def PflMarginHeaderLedgerNV : Prop :=
  ∃ cInit pid0 dex0 pfl0 owner0 p0'
      cAct pid dex vault vaultBump pfl owner destTok mint mkt amt pPre pPost,
    let msInit := initPortfolioMetas dex0 pfl0 owner0
    let msAct := withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
    let ixAct := withdrawIx amt
    LocalTxSetup cInit msInit [owner0] initPortfolioIx pid0 ∧ Live cInit msInit ∧
    coreOk cInit pid0 msInit [owner0] initPortfolioIx = true ∧
    (runCore cInit pid0 msInit [owner0] initPortfolioIx).accts pfl0 = some p0' ∧
    activeLegCount p0'.data = 0 ∧ (PortfolioHeader.readBytes p0'.data).legCount = 0 ∧
    pflTotalsExact p0'.data ∧
    pid ≠ splToken2022ProgId ∧ coreChainLedgerInv cAct pid dex vault ∧
    LocalTxSetup cAct msAct [owner] ixAct pid ∧ VaultLive cAct msAct ∧
    vault ∉ [owner] ∧ vaultPdaScoped pid dex vault vaultBump msAct ∧
    0 < ixAct.size ∧ byteArrayRead ixAct 0 = IxOp.withdrawCollateral ∧
    coreOk cAct pid msAct [owner] ixAct = true ∧
    cAct.accts pfl = some pPre ∧
    (runCore cAct pid msAct [owner] ixAct).accts pfl = some pPost ∧
    0 < activeLegCount pPre.data ∧ 0 < activeLegCount pPost.data ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalIm.toNat ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalMm.toNat ∧
    0 < (PortfolioHeader.readBytes pPost.data).totalLockedMm.toNat ∧
    pflTotalsExact pPre.data ∧ pflTotalsExact pPost.data

/-! ### P6 Reachable (`#245`) — Unconditional `WithdrawCollateral` IM Safety on Audit-Reachable States -/

/-- **P6 Reachable (`#245`): Unconditional `WithdrawCollateral` IM Safety at Current Marks on
    Every `CoreAuditReachable` Chain State.**
    Composes C14 (`PflMarginHeaderLedger` over `CoreAuditReachable`) directly into Op 7
    (`WithdrawCollateralIMAtCurrentMarks`) in Audit, discharging BOTH `VaultLive` (via carried
    `auditLedgerFunds`) and `pflTotalsExact` unconditionally with ZERO per-step antecedents. -/
def WithdrawCollateralIMReachable : Prop :=
  ∀ pid dexKey vaultKey vaultBump c0 c ms sg ix,
    CoreAuditReachable pid dexKey vaultKey vaultBump c0 c →
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.withdrawCollateral → coreOk c pid ms sg ix = true →
    (∀ dex rest, ms = dex :: rest → dex.key = dexKey) →
    ∃ dex pfl owner destTok mint vault tok rest pAcct,
      ms = stdVaultMs dex pfl owner destTok mint vault tok rest ∧
      c.accts pfl.key = some pAcct ∧ pAcct.owner = pid ∧ pAcct.data.size = PflOff.size.toNat ∧
      (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes pAcct.data).dex = dexKey ∧
      pflTotalsExact pAcct.data ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j)
            (Market.readBytes (c.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      sumOpenExpIm c pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat

/-- Concrete Genesis-reachable active-leg witness for `WithdrawCollateralIMReachable`:
    reaches an active-1-leg portfolio state `c` from pre-Genesis `c0` via `CoreAuditReachable`
    (`0 < activeLegCount pAcct.data`, `0 < sumOpenExpIm c pAcct.data`), then executes a passing
    Op 7 (`WithdrawCollateral`) directly on REAL `Percolator.Core.dispatch`. -/
def WithdrawCollateralIMReachableNV : Prop :=
  ∃ pid dexKey vaultKey vaultBump c0 c pfl owner destTok mint mkt amt pAcct pPost,
    let ms := withdrawMetas dexKey pfl owner destTok mint vaultKey splTokenProgId [mkt]
    let ix := withdrawIx amt
    CoreAuditReachable pid dexKey vaultKey vaultBump c0 c ∧
    LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.withdrawCollateral ∧ 0 < amt ∧
    c.accts pfl = some pAcct ∧
    0 < activeLegCount pAcct.data ∧
    0 < sumOpenExpIm c pAcct.data ∧
    coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts pfl = some pPost ∧
    sumOpenExpIm c pAcct.data ≤
      (PortfolioHeader.readBytes pPost.data).capital.toNat +
        (PortfolioHeader.readBytes pAcct.data).totalLockedMm.toNat

end Percolator.Core.Audit
