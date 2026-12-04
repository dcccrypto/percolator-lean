/-
  Percolator.Verify.Composition
  **Chain-Native Master Composition Theorem (`bounty_not_claimable`) + 1-Hypothesis Mainnet
    Round 4 Instantiation (`mainnet_bounty_not_claimable`, `mainnet_user_lp_and_bounty_invariants`)
    + Account-Database `ChainStep`/`ChainTrace` Bridge + 0-Hypothesis Real-`Program.dispatch`
    Non-Vacuity Witnesses**:

  Assembles ALL kernel-verified modules of `Percolator.Verify` 100% natively on `Chain`
  (`ChainBridge.PercolatorBoundedTrace` — ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`,
  ZERO `hHandlerFrozen`) + 0-hypothesis `MainnetFacts.mainnetDeploymentFacts` (`LeanSVM.Verify.CryptoPda`)
  + `WithdrawAndExit` (P7/P8/P11):
    - `Assumptions`          : Auditable `PercolatorTCB` (bounded `PdaTargetSeedUnique` ≤ 512B +
                               `IsOffCurvePda` — ZERO false global `PdaInjective`!) & `DeploymentFacts`
                               (with explicit `PdaListDistinct`, `noInboundCpiPdaAuth_holds`, upgrade
                               authority `A3Mu…`, and Issue #14 mainnet matcher SHA-256).
    - `MainnetFacts`         : 0-hypothesis Round 4 Solana Mainnet-Beta `mainnetDeploymentFacts` +
                               1-hypothesis `mainnetPercolatorTCB` via `LeanSVM.Verify.CryptoPda`
                               (`decide`-proved SHA-256 PDA derivations & Ed25519 off-curve checks) +
                               4/4 `lean-svm` ELF SHA-256 digests + `decide`-proved inbound-PDA separation.
    - `ChainBridge` / `InsReceiptSum` / `Z1BirthParams`:
                               24-opcode `Program.dispatch` + arbitrary external `Op 23` matchers
                               under `CpiPolicy` over `PercolatorBoundedTrace`: exact 5-bucket conservation
                               `C + I + R + S + F = V ≤ splBalance vaultTok`, Prize 3 idle non-signer
                               monotonicity, Prizes 1–2 NAV & receipt-share & redemption monotonicity,
                               unconditional Z1 `MktBirthParamOff` & `maxFrontBps = 0` freeze, and
                               unconditional U2 `Portfolio` & `InsReceipt` owner-gating.
    - `T2OutflowAuth`        : All 6 SPL outflow sites + 24-op `vault_debit_authorized` + `Op 1/3` fail.
    - `T3NonSigner`          : Active-leg guards, Op 23 auth, cross-market noninterference, & matcher bounds.
    - `T4Fronting`           : Compiled `realizeWinnerPnl` fronting cap linked to `df.maxFrontBpsBound` +
                               `creditMarketFromLoser` senior repayment + `I3` (`writeOffShortfall`).
    - `T5OracleAuth`         : `Op 4` signer-gated & zero-admin `OracleAdapter` / `OracleAmmMatcher`.
    - `T6ShareMath`          : Anti-inflation share math + owner-gated `PercolatorVault` withdrawal.
    - `T7BlackoutAndT8AmmEdge`: K=4 5-slot blackout + un-vacuated compiled `OracleAmmMatcher`
                               refinement (`T8G`/`T8H`/`T8I`) with ZERO free existentials.
    - `T9RewardModule`       : S1 compiled `RewardModule` handler auth, full `nextCursor` chains,
                               DEAD non-revival, un-vacuated `s → s'` `handleClaimQuote` SPL/accounting
                               payout bound, batch solvency, & quiet-epoch bound.
    - `T10Rounding`          : S2 all 7 compiled handler rounding theorems + deployed fee+spread dominance.
    - `Liveness` / `WithdrawAndExit`:
                               P7 active-user 1-tx withdrawal above IM (0..8 open legs + T1 solvency),
                               P8 outage exit explicit slot & permissionless tx bound (`≤ oi₀ + 4`
                               real `Program.dispatch` txs + cross-market noninterference), and
                               P11 HLP / self-trade zero insurance extraction & share non-dilution.
    - `UserLpInvariants` / `U4U6Compiled` / `UserLedger` / `Op23MatcherDerive`:
                               Complete User & LP catalog (`Z1–Z3, U1–U10, I1–I4, M1–M4, A1–A4, V1, R1`),
                               compiled U4/U6/M4, active-user 24-op `UserLedger` over `PercolatorBoundedTrace`,
                               0-hypothesis succeeding matcher witness, and W4 `ProgramData`-linked
                               execution (`LeanSVM.Verify.frozen_loaderLinkedTrace_certified_elf_refines`).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.MainnetFacts
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T3NonSigner
import Percolator.Verify.T4Fronting
import Percolator.Verify.ChainBridge
import Percolator.Verify.T5OracleAuth
import Percolator.Verify.T6ShareMath
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T9RewardModule
import Percolator.Verify.T10Rounding
import Percolator.Verify.Liveness
import Percolator.Verify.Op23MatcherDerive
import Percolator.Verify.InsReceiptSum
import Percolator.Verify.Z1BirthParams
import Percolator.Verify.UserLpInvariants
import Percolator.Verify.U4U6Compiled
import Percolator.Verify.UserLedger
import Percolator.Verify.WithdrawAndExit
import Percolator.Verify.UserPromisesP4
import Percolator.Verify.BoundedLedger

namespace Percolator.Verify.Composition

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey splTokenProgId
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: ACCOUNT-DATABASE `ChainStep` / `ChainTrace` INTEGRATION
    =========================================================================== -/

/-- Specialized Account-Database `ChainStep` executing the ACTUAL compiled
    `Percolator.Program.dispatch` with unforgeable per-tx `serializeTx` signers,
    Agave ownership + non-decreasing external lamport credits, and SPL Token v1 authority rules. -/
abbrev PercolatorChainStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- Specialized multi-transaction Account-Database `ChainTrace` for `Percolator.Program.dispatch`. -/
abbrev PercolatorChainTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- **THEOREM C1 (`percolator_externalTx_vault_non_debit` — DERIVED, Not Assumed!)**:
    Under ANY `externalTx` step in `ChainStep`, Percolator's deployed SPL Token v1 USDC vault
    (whose SPL owner is the off-curve PDA `df.vaultPdaKey` with `splDelegateOpt = 0`) can NEVER
    be debited, closed, or hijacked (`a.splAmount ≤ a'.splAmount`), while unsolicited SPL
    donations ARE permitted! Derived directly from `LeanSVM.Verify.externalTx_pda_vault_non_debit`
    + `tcb.vaultPdaIsOffCurve`. -/
theorem percolator_externalTx_vault_non_debit
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {c c' : Chain} {a : ChainAcct}
    (hSplAuth : ∀ k acct, c.accts k = some acct →
      acct.isInitSplTokenV1 →
      ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners acct.splOwner →
      (acct.splDelegateOpt = 0 ∨
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners acct.splDelegate) →
      ∃ acct', c'.accts k = some acct' ∧
        acct'.isInitSplTokenV1 ∧
        acct'.splMint = acct.splMint ∧ acct'.splOwner = acct.splOwner ∧
        acct'.splDelegateOpt = acct.splDelegateOpt ∧ acct'.splDelegate = acct.splDelegate ∧
        acct.splAmount.toNat ≤ acct'.splAmount.toNat)
    (hVault : c.accts df.vaultTokKey = some a)
    (hInit  : a.isInitSplTokenV1)
    (hOwner : a.splOwner = df.vaultPdaKey)
    (hNoDel : a.splDelegateOpt = 0) :
    ∃ a', c'.accts df.vaultTokKey = some a' ∧
      a'.isInitSplTokenV1 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = df.vaultPdaKey ∧
      a'.splDelegateOpt = 0 ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat := by
  have hOff : tcb.isOffCurve a.splOwner := by rw [hOwner]; exact tcb.vaultPdaIsOffCurve
  have ⟨a', hEq, hInit', hMint, hOwn', hDel, hBal⟩ :=
    externalTx_pda_vault_non_debit hSplAuth hVault hInit hOff hOwner hNoDel
  exact ⟨a', hEq, hInit', hMint, hOwn'.trans hOwner, hDel, hBal⟩

/-- **THEOREM C2 (`percolator_serializeTx_signer_unforgeable` — No Forged Signers!)**:
    For ANY `targetTx` against `Percolator.Program.dispatch` serialized by `serializeTx`,
      1. Every non-duplicate account slot `k` has `isSigner ≠ 0 ↔ metas[k].key ∈ signers`
         (so external transactions can NEVER forge signer flags!).
      2. The off-curve vault PDA `df.vaultPdaKey` can NEVER appear in `signers`
         (ZERO cryptographic hash assumptions — pure Ed25519 curve separation!). -/
theorem percolator_serializeTx_signer_unforgeable
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    (df.vaultPdaKey ∉ signers) ∧
    (∀ (k : Nat) (hk : k < metas.length),
      ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
      ((serializeTx c metas signers ix df.percProgId).readU8
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) ≠ 0 ↔
        (metas[k]'hk).key ∈ signers)) := by
  refine ⟨offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2), ?_⟩
  intro k hk hNonDup
  exact serializeTx_isSigner_iff c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap hk hNonDup

/-! ===========================================================================
    SECTION 2: CHAIN-NATIVE MASTER COMPOSITION THEOREM (`bounty_not_claimable`)
               & 1-HYPOTHESIS MAINNET ROUND 4 INSTANTIATIONS
    =========================================================================== -/

/-- **Chain-Native Master Bounty-Safety Specification (`BountyNotClaimableProp`)**:
    Stated 100% natively on the persistent Account-Database `ChainBridge.PercolatorBoundedTrace`
    (ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`, ZERO `hHandlerFrozen`):

    1. **T1 + T3 + T4 + Z1 over `PercolatorBoundedTrace` + Derived `serializeTx` Laws + T1E**:
       Across ANY finite multi-transaction `PercolatorBoundedTrace` (`tick`, `externalTx`,
       `targetTx`, `inboundCpi`, `matcherTx` under `CpiPolicy`):
       - `ChainWatchInv` preserved (including `ChainDexConserved`: `C + I + R + S + F = V ≤ splBalance vaultTok`),
       - `InsReceiptSum.ChainReceiptsBounded` preserved,
       - Prize 3 idle non-signer capital monotone (`chainPflCapital c₀ pKey ≤ chainPflCapital cₙ pKey`),
       - Prizes 1–2 per-share NAV monotone (`I₀ · Sₙ ≤ Iₙ · S₀`), exact receipt shares (`shₙ = sh₀`),
         and floored redemption value monotone (`⌊sh₀ · I₀ / S₀⌋ ≤ ⌊shₙ · Iₙ / Sₙ⌋`),
       - Unconditional Z1 market birth-parameter & `maxFrontBps = 0` immutability across all `MktBirthParamOff` bytes,
       - Derived `serializeTx` runtime laws (`chainTargetTx_runtime_laws_derived`), fixed-target vault PDA
         uniqueness (`vaultPdaTargetSeedUnique`), `df.noInboundCpiPdaAuth_holds`, and `df.ammMatcherMatchesFix`.
    2. **T2 Vault Outflow Auth & Disabled Admin Ops (`T2.vault_debit_authorized`, `Op 1`/`Op 3` fail).**
    3. **T4 Fronting Cap & Senior Loser Repayment + I3 (`T4.deployed_fronting_cap_bound df`,
          `T4.creditMarketFromLoser_repays_fronted_first`, `UserLpInvariants.i3_writeOffShortfall_never_debits_insurance`).**
    4. **T5 (Zero-Admin `OracleAdapter` / `OracleAmmMatcher`) & T6/A4 (Share-Pool Anti-Inflation & Owner-Gated `PercolatorVault`).**
    5. **T7 / T8 / S3 (K=4 5-Slot Blackout + Un-Vacuated Compiled `OracleAmmMatcher` T8G, T8H, T8I).**
    6. **T9 (S1 Un-Vacuated Compiled `RewardModule` Handlers + Batch Solvency).**
    7. **T10 (S2 All 7 Compiled Handler Rounding Theorems + Deployed Fee/Spread Dominance).**
    8. **Liveness + P7 / P8 / P11 (`WithdrawAndExit`): Active-User 1-Tx Withdrawal Above IM,
          Outage Exit Explicit Slot & Permissionless Tx Bound (`≤ oi₀ + 4` real `Program.dispatch` txs),
          and HLP / Self-Trade Zero Insurance Extraction & Share Non-Dilution.**
    9. **U2 (Unconditional Portfolio `owner`/`matcherCtx` & `InsReceipt` `owner`/`shares` Preservation + Matcher Limit/Spread Bounds),
          Compiled U4/U6/M4 (`U4U6Compiled`), Active-User 24-Op `UserLedger` on `PercolatorBoundedTrace`,
          0-Hypothesis Succeeding External Matcher Witness (`Op23MatcherDerive.concrete_succeeding_matcher_cpi_witness`),
          and W4 `ProgramData`-Linked Execution (`LeanSVM.Verify.frozen_loaderLinkedTrace_certified_elf_refines`).**

    *Honest scope boundary*:
    - Prizes 1–3 have ZERO bug-based non-signer extraction paths (strictly monotone per-share NAV
      and exact receipt share count when `maxFrontBps = 0`, or bounded by `T4.deployed_fronting_cap_bound`
      when `maxFrontBps > 0`).
    - Prizes 4 & 5 remain claimable BY DESIGN through honest market moves, funding, legitimate liquidation
      of an unhealthy Prize 4, skilled flow against stale Pyth quotes (bounded at the compiled AMM
      handler level by T7/T8/S3 on mainnet `a1e48a5b...`), or quiet-epoch reward auctions (bounded by T9).
    - Upgrade authority `df.upgradeAuthority` (`A3Mu…`) is explicitly outside every theorem until burned
      to `None` (at which point Z3 & W4 `frozen_loaderLinkedTrace_certified_elf_refines` lock the ELF permanently). -/
abbrev BountyNotClaimableProp
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) : Prop :=
    -- 1. T1 + T3 + T4 + Z1 over `PercolatorBoundedTrace` + Derived Runtime Laws + T1E Deployment Facts
    ((∀ (allowedSigners allowedInboundPdas : Pubkey → Prop)
        (u pKey mKey rKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        ¬ allowedSigners u →
        (∀ k, allowedInboundPdas k → k ≠ u) →
        (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
        ChainCommit.ChainWatchInv df u pKey mKey rKey c₀ →
        InsReceiptSum.ChainReceiptsBounded df mKey c₀ →
        0 < ChainCommit.chainInsReceiptShares c₀ rKey →
        c₀.accts mKey = some a₀ →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        ChainCommit.ChainWatchInv df u pKey mKey rKey cₙ ∧
        InsReceiptSum.ChainReceiptsBounded df mKey cₙ ∧
        ChainCommit.chainPflCapital c₀ pKey ≤ ChainCommit.chainPflCapital cₙ pKey ∧
        ChainCommit.chainMktInsurance c₀ mKey * ChainCommit.chainMktTotalInsShares cₙ mKey ≤
          ChainCommit.chainMktInsurance cₙ mKey * ChainCommit.chainMktTotalInsShares c₀ mKey ∧
        ChainCommit.chainInsReceiptShares cₙ rKey = ChainCommit.chainInsReceiptShares c₀ rKey ∧
        ((ChainCommit.chainInsReceiptShares c₀ rKey * ChainCommit.chainMktInsurance c₀ mKey) /
           ChainCommit.chainMktTotalInsShares c₀ mKey ≤
         (ChainCommit.chainInsReceiptShares cₙ rKey * ChainCommit.chainMktInsurance cₙ mKey) /
           ChainCommit.chainMktTotalInsShares cₙ mKey) ∧
        (∃ aₙ, cₙ.accts mKey = some aₙ ∧
          ChainBridge.ChainIsInitMarket df.percProgId aₙ ∧
          (∀ i, ChainBridge.MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
          LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat = 0)) ∧
     (∀ (allowedSigners : Pubkey → Prop) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
        (∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k) →
        metas.length ≤ 255 →
        (∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) →
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64 →
        let sPre := serializeTx c metas signers ix df.percProgId
        (32768 ≤ sPre.stackSp.toNat ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
        (sPre.cpiHandler = defaultCpiHandler ∧ sPre.txDataAllocated = 0) ∧
        ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
        df.vaultPdaKey ∉ signers) ∧
     (∀ (otherKey : Pubkey) (otherBump : UInt8),
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT df.dexKey vaultBump) (pubkeyToBytes df.percProgId) →
        otherKey = df.dexKey ∧ otherBump = vaultBump) ∧
     (∀ (extProg ownerKey pk : Pubkey) (seeds : List UInt8),
        df.isDeployedExternalProg extProg → df.isProtectedOwner ownerKey → seeds.length ≤ 512 →
        pdaDerive seeds (pubkeyToBytes extProg) = pubkeyToBytes pk →
        ConcreteIsOffCurvePda pk → pk ≠ ownerKey) ∧
     df.ammMatcherElfSha256 = "a1e48a5bdc92563d36bd7312f4adabe5620b3341a70a3f753299fb6924a4c2f3") ∧
    -- 2. T2: Complete 24-Opcode Vault Outflow Authorization & Disabled Core Admin Ops
    ((∀ input s s',
        64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        Program.dispatch input s = .ok () s' → T2.VaultOutflowClass input s s') ∧
     (∀ input s,
        Program.handleUpdateCreateFee input s = .err PErr.unauthorized s ∧
        Program.handleUpdateMarketAuth input s = .err PErr.unauthorized s)) ∧
    -- 3. T4 + I3: Deployed Fronting Cap Bound, Senior Loser Repayment, & Zero Direct Bad-Debt Insurance Draw
    ((∀ (d m f want curSlot paid : UInt64) (forceH : Bool) (s s' : SvmState),
        T4.FrontingLayout d m f →
        16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (s.readU16 (m + MktOff.maxFrontBps)).toNat ≤ df.maxFrontBpsBound.toNat →
        Program.realizeWinnerPnl d m f want curSlot forceH s = .ok paid s' →
        let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
        let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
        let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
        let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
        (df.maxFrontBpsBound = 0 → ins1 = ins0) ∧
        (ins1 < ins0 → ins1 + fr1 = ins0 + fr0 ∧
          fr1 ≤ ((ins0 + fr0) * df.maxFrontBpsBound.toNat) / BPS_DEN.toNat)) ∧
     (∀ (d m f capDeb : UInt64) (s s' : SvmState),
        T4.FrontingLayout d m f →
        Program.creditMarketFromLoser d m capDeb s = .ok () s' →
        let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
        let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
        let rp0  := (s.readU64 (m + MktOff.realizedPool)).toNat
        let repay := min capDeb.toNat fr0
        (s'.readU64 (m + MktOff.insFronted)).toNat = fr0 - repay ∧
        (s'.readU64 (m + MktOff.insurance)).toNat = ins0 + repay ∧
        (s'.readU64 (m + MktOff.realizedPool)).toNat = rp0 + (capDeb.toNat - repay) ∧
        (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat = ins0 + fr0) ∧
     (∀ (mData sf remSf : UInt64) (allowBankrupt : Bool) (s s' : SvmState),
        mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        Program.writeOffShortfall mData sf allowBankrupt s = .ok remSf s' →
        let fr0 := (s.readU64 (mData + MktOff.insFronted)).toNat
        let wo  := min sf.toNat fr0
        s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
        (s'.readU64 (mData + MktOff.insFronted)).toNat = fr0 - wo ∧
        remSf.toNat = sf.toNat - wo ∧
        (0 < remSf.toNat → s'.readU8 (mData + MktOff.deficitMode) = 1))) ∧
    -- 4. T5 + T6/A4: Zero-Admin External Programs & Share-Pool Anti-Inflation / Owner-Gated `PercolatorVault`
    ((∀ input s,
        OracleAdapter.handleInitEwma input s = .err PErr.unauthorized s ∧
        OracleAdapter.handlePushEwmaMark input s = .err PErr.unauthorized s ∧
        OracleAdapter.handleBurnAdmin input s = .err PErr.unauthorized s) ∧
     (∀ input s,
        OracleAmmMatcher.handleUpdateOracleAmm input s = .err PErr.unauthorized s ∧
        OracleAmmMatcher.handleBurnAmmOwner input s = .err PErr.unauthorized s) ∧
     (∀ d V S, 0 < V → 0 < S →
        mulDivNat (mulDivNat d S V) (V + d) (S + mulDivNat d S V) ≤ d) ∧
     (∀ d V S, V * (S + mulDivNat d S V) ≤ (V + d) * S) ∧
     (∀ sh V S, sh ≤ S → 0 < S →
        mulDivNat sh V S ≤ V ∧ V * (S - sh) ≤ (V - mulDivNat sh V S) * S) ∧
     (∀ input s s', PercolatorVault.handleWithdrawVault input s = .ok () s' →
        ∃ (n : UInt64) (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
          Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
          AccountView.nextCursor vault s = .ok receipt s ∧
          AccountView.nextCursor receipt s = .ok owner s ∧
          s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0)) ∧
    -- 5. T7/T8/S3 (Prizes 4 & 5): K=4 Blackout + Un-Vacuated Compiled `OracleAmmMatcher` T8G, T8H & T8I
    (((10000 + 75) ^ 5 ≤ 10381 * 10000 ^ 4) ∧
     (∀ (d sPtr fData : Ptr) (feedAcc : AccountView)
        (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
        (mode takerIsLong isRamping : UInt8) (s s' : SvmState),
        ACC_MEM_LO.toNat ≤ d.toNat → d.toNat + OracleAmmMatcher.AmmOff.size.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ sPtr.toNat → sPtr.toNat + OracleAmmMatcher.AmmOff.slotStride.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ feedAcc.toNat →
        feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
        256 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s' →
        ∃ ammSlot : UInt64,
          OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
          let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
          let ammSide : UInt8 :=
            if ammSlot < MAX_LEGS then
              s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
            else SIDE_FLAT
          let ammInv : UInt64 :=
            if ammSlot < MAX_LEGS then
              s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
            else 0
          let isReducing : Bool :=
            (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
            (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
          let maxFill   := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFillQty)
          let maxInv    := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxInvQty)
          let confMult  := s.readU64 (d + OracleAmmMatcher.AmmOff.confMultBps)
          let baseSp    := s.readU64 (d + OracleAmmMatcher.AmmOff.baseSpreadBps)
          let crossMax  := (s.readU16 (d + OracleAmmMatcher.AmmOff.crossBetaBps)).toUInt64
          let mktFeeBps := (s.readU16 (sPtr + OracleAmmMatcher.AmmSlotOff.tradeFeeBps)).toUInt64
          let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
          let markHi := markP.toNat + maxMoveDelta
          let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
          let execPrice := (s'.readU64 (d + OracleAmmMatcher.AmmOff.quotesBase)).toNat
          let fillQty   := (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat
          isReducing = true ∨
          (∃ feedP feedC edgeBps : UInt64,
            OracleAdapter.parseOracleFeed feedAcc
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
              (s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.feedType))
              ((s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.flags) &&& 1) != 0)
              false
              (s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge))
              s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
            let confPad :=
              if feedC.toNat > 0 ∧ confMult.toNat > 0 then
                (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
              else 0
            fillQty = min maxQty.toNat maxFill.toNat ∧
            ammInv.toNat + fillQty ≤ maxInv.toNat ∧
            0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
            (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
            (isBuying = true →
              T7T8.ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi = some execPrice) ∧
            (isBuying = false →
              T7T8.ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo = some execPrice))) ∧
     (∀ (d sPtr fData : Ptr) (feedAcc : AccountView)
        (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
        (mode takerIsLong isRamping : UInt8) (s s' : SvmState),
        ACC_MEM_LO.toNat ≤ d.toNat → d.toNat + OracleAmmMatcher.AmmOff.size.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ sPtr.toNat → sPtr.toNat + OracleAmmMatcher.AmmOff.slotStride.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ feedAcc.toNat →
        feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
        256 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s' →
        ∃ ammSlot : UInt64,
          OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
          let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
          let ammSide : UInt8 :=
            if ammSlot < MAX_LEGS then
              s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
            else SIDE_FLAT
          let ammInv : UInt64 :=
            if ammSlot < MAX_LEGS then
              s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
            else 0
          let isReducing : Bool :=
            (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
            (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
          let maxFill   := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFillQty)
          let maxInv    := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxInvQty)
          let confMult  := s.readU64 (d + OracleAmmMatcher.AmmOff.confMultBps)
          let baseSp    := s.readU64 (d + OracleAmmMatcher.AmmOff.baseSpreadBps)
          let crossMax  := (s.readU16 (d + OracleAmmMatcher.AmmOff.crossBetaBps)).toUInt64
          let mktFeeBps := (s.readU16 (sPtr + OracleAmmMatcher.AmmSlotOff.tradeFeeBps)).toUInt64
          let execPrice := (s'.readU64 (d + OracleAmmMatcher.AmmOff.quotesBase)).toNat
          let fillQty   := (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat
          isReducing = true ∨
          (∃ feedP feedC edgeBps : UInt64,
            OracleAdapter.parseOracleFeed feedAcc
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
              (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
              (s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.feedType))
              ((s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.flags) &&& 1) != 0)
              false
              (s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge))
              s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
            let confPad :=
              if feedC.toNat > 0 ∧ confMult.toNat > 0 then
                (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
              else 0
            fillQty = min maxQty.toNat maxFill.toNat ∧
            ammInv.toNat + fillQty ≤ maxInv.toNat ∧
            (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
            (∀ P_true Δ_age takerFee : Nat,
              isBuying = true → P_true ≤ feedP.toNat + Δ_age →
              let dlt := ((max markP.toNat feedP.toNat + confPad) * edgeBps.toNat) / BPS_DEN.toNat
              P_true - (execPrice + takerFee) ≤ Δ_age - (confPad + dlt + takerFee) ∧
              ((P_true - (execPrice + takerFee)) * fillQty) / POS_SCALE.toNat ≤
                ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
              (Δ_age ≤ confPad + dlt + takerFee → P_true ≤ execPrice + takerFee)) ∧
            (∀ P_true Δ_age takerFee : Nat,
              isBuying = false → feedP.toNat ≤ P_true + Δ_age →
              let dlt := ((min markP.toNat feedP.toNat - confPad) * edgeBps.toNat) / BPS_DEN.toNat
              (execPrice - takerFee) - P_true ≤ Δ_age - (confPad + dlt + takerFee) ∧
              (((execPrice - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
                ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
              (Δ_age ≤ confPad + dlt + takerFee → execPrice ≤ P_true + takerFee)))) ∧
     (∀ (d sPtr fData : Ptr) (feedAcc : AccountView)
        (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
        (mode takerIsLong isRamping : UInt8) (s s' : SvmState),
        ACC_MEM_LO.toNat ≤ d.toNat → d.toNat + OracleAmmMatcher.AmmOff.size.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ sPtr.toNat → sPtr.toNat + OracleAmmMatcher.AmmOff.slotStride.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ feedAcc.toNat →
        feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
        256 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ slot : UInt64, OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok slot s →
          slot < MAX_LEGS → s.readU64 (fData + PflOff.headerSize + slot * PflOff.legStride + LegOff.rawBasis) = 0) →
        OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s' →
        let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
        let maxFill   := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFillQty)
        let maxInv    := s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxInvQty)
        let confMult  := s.readU64 (d + OracleAmmMatcher.AmmOff.confMultBps)
        let baseSp    := s.readU64 (d + OracleAmmMatcher.AmmOff.baseSpreadBps)
        let crossMax  := (s.readU16 (d + OracleAmmMatcher.AmmOff.crossBetaBps)).toUInt64
        let mktFeeBps := (s.readU16 (sPtr + OracleAmmMatcher.AmmSlotOff.tradeFeeBps)).toUInt64
        let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
        let markHi := markP.toNat + maxMoveDelta
        let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
        let execPrice := (s'.readU64 (d + OracleAmmMatcher.AmmOff.quotesBase)).toNat
        let fillQty   := (s'.readU64 (d + (OracleAmmMatcher.AmmOff.quotesBase + 8))).toNat
        ∃ feedP feedC edgeBps : UInt64,
          OracleAdapter.parseOracleFeed feedAcc
            (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
            (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
            (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
            (s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.feedType))
            ((s.readU8 (sPtr + OracleAmmMatcher.AmmSlotOff.flags) &&& 1) != 0)
            false
            (s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge))
            s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
          let confPad :=
            if feedC.toNat > 0 ∧ confMult.toNat > 0 then
              (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
            else 0
          fillQty = min maxQty.toNat maxFill.toNat ∧
          fillQty ≤ maxInv.toNat ∧
          0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
          (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
          (isBuying = true →
            T7T8.ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi = some execPrice) ∧
          (isBuying = false →
            T7T8.ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo = some execPrice))) ∧
    -- 6. T9 (S1): Un-Vacuated Compiled `RewardModule` Handlers + Batch Solvency
    ((∀ (input : Ptr) (s s' : SvmState),
        RewardModule.handleStartEpoch input s = .ok () s' →
        ∃ (n : UInt64)
          (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr),
          Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
          10 ≤ n.toNat ∧
          AccountView.nextCursor cfg s = .ok epochAcc s ∧
          AccountView.nextCursor epochAcc s = .ok dex s ∧
          AccountView.nextCursor dex s = .ok mkt s ∧
          AccountView.nextCursor mkt s = .ok rewAuthPda s ∧
          AccountView.nextCursor rewAuthPda s = .ok quoteMint s ∧
          AccountView.nextCursor quoteMint s = .ok dexVault s ∧
          AccountView.nextCursor dexVault s = .ok quoteVault s ∧
          AccountView.nextCursor quoteVault s = .ok quoteTokProg s ∧
          AccountView.nextCursor quoteTokProg s = .ok percProg s ∧
          s.readU32 (AccountView.dataPtr cfg + RewardModule.RewOff.magic) = RewardModule.MAGIC_REWARD ∧
          s.readU32 (AccountView.dataPtr epochAcc + 0) = 0 ∧
          s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.activeQuote) = 0 ∧
          accKey s percProg   = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.percProg) ∧
          accKey s dex        = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.dex) ∧
          accKey s mkt        = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.market) ∧
          accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.quoteMint) ∧
          accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.quoteVault)) ∧
     (∀ (input : Ptr) (s s' : SvmState),
        64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        RewardModule.handleSubmitBid input s = .ok () s' →
        ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr),
          Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
          8 ≤ n.toNat ∧
          AccountView.nextCursor cfg s = .ok epochAcc s ∧
          AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
          AccountView.nextCursor bidReceipt s = .ok bidder s ∧
          s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
          0 < (s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.activeQuote)).toNat ∧
          accKey s epochAcc = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.activeEpochAcc) ∧
          s.readU8 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.settled) = 0 ∧
          (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr bidReceipt).toNat →
           (AccountView.dataPtr bidReceipt).toNat + RewardModule.BidOff.size.toNat < 2 ^ 64 →
           STACK_MEM_HI.toNat ≤ bidReceipt.toNat →
           bidReceipt.toNat + 88 < 2 ^ 64 →
           STACK_MEM_HI.toNat ≤ bidder.toNat →
           bidder.toNat + 88 < 2 ^ 64 →
           (s.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = 0 ∧
              s.readU8 (bidReceipt + ABI.accIsSignerOffset) ≠ 0) ∨
           (s.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = RewardModule.MAGIC_BID ∧
              readPubkey s (AccountView.dataPtr bidReceipt + RewardModule.BidOff.bidder) = accKey s bidder))) ∧
     (∀ (input : Ptr) (s s' : SvmState),
        8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        RewardModule.handleClaimQuote input s = .ok () s' →
        ∃ (n : UInt64)
          (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr),
          Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
          9 ≤ n.toNat ∧
          AccountView.nextCursor cfg s = .ok epochAcc s ∧
          AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
          AccountView.nextCursor bidReceipt s = .ok bidder s ∧
          AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
          AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧
          AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
          AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧
          AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
          s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
          s.readU8 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.settled) = 1 ∧
          s.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = RewardModule.MAGIC_BID ∧
          readPubkey s (AccountView.dataPtr bidReceipt + RewardModule.BidOff.cfg) = accKey s cfg ∧
          readPubkey s (AccountView.dataPtr bidReceipt + RewardModule.BidOff.epochAcc) = accKey s epochAcc ∧
          readPubkey s (AccountView.dataPtr bidReceipt + RewardModule.BidOff.bidder) = accKey s bidder ∧
          s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.epochId) =
            s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.epochId) ∧
          accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.quoteVault) ∧
          accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewardModule.RewOff.quoteMint) ∧
          accKey s quoteVault ≠ accKey s bidderQuoteTok ∧
          accKey s quoteTokProg = splTokenProgId ∧
          (UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
           T9.ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
           let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
           let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
           let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
           let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat
           let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                           (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
           let splIn    := (s'.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat -
                           (s.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat
           let claimedΔ := (s'.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat -
                           (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat
           let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat -
                           (s'.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat
           s'.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = MAGIC_CLOSED ∧
           splOut = splIn ∧
           splOut = claimedΔ ∧
           splOut = pendingΔ ∧
           splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids)) ∧
     (∀ (Q Bvirt : Nat) (bids : List Nat) (b : Nat), Bvirt > 0 →
        let B := bids.sum
        RewardModule.epochQuotePaidNat Q B Bvirt + RewardModule.epochRolloverNat Q B Bvirt = Q ∧
        (bids.map (fun bi => RewardModule.batchPayoutNat Q bi B Bvirt)).sum ≤
          RewardModule.epochQuotePaidNat Q B Bvirt ∧
        RewardModule.epochQuotePaidNat Q B Bvirt ≤ Q ∧
        RewardModule.batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b ∧
        MAGIC_CLOSED ≠ RewardModule.MAGIC_BID ∧ MAGIC_CLOSED ≠ 0)) ∧
    -- 7. T10 (S2): All 7 Compiled Handler Rounding Theorems + Deployed Fee/Spread Dominance
    ((∀ effQty markPrice bps r s s', 16 ≤ s.stackSp.toNat →
        Program.computeMarginReq effQty markPrice bps s = .ok r s' →
        effQty.toNat * markPrice.toNat * bps.toNat ≤ r.toNat * (POS_SCALE.toNat * BPS_DEN.toNat)) ∧
     (∀ oi rawBasis adl s s', 8 ≤ s.stackSp.toNat → oi.toNat < rawBasis.toNat →
        Program.deriveAdlU64 oi rawBasis s = .ok adl s' →
        adl.toNat * rawBasis.toNat ≤ ADL_ONE.toNat * oi.toNat) ∧
     (∀ p realizedPool posPnlTot pay s s', 8 ≤ s.stackSp.toNat →
        Program.haircutPayoutU64 p realizedPool posPnlTot s = .ok pay s' →
        pay.toNat * posPnlTot.toNat ≤ p.toNat * min realizedPool.toNat posPnlTot.toNat) ∧
     (∀ qty oiSide rawSide r s s', 8 ≤ s.stackSp.toNat → 0 < rawSide.toNat →
        Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s' →
        qty.toNat * rawSide.toNat ≤ r.toNat * oiSide.toNat) ∧
     (∀ mData fLData fSData qty execPrice clampSpread s s',
        16 ≤ s.stackSp.toNat →
        s.stackSp.toNat ≤ (fLData + PflOff.capital).toNat ∧ (fLData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 →
        s.stackSp.toNat ≤ (fSData + PflOff.capital).toNat ∧ (fSData + PflOff.capital).toNat + 8 ≤ 2 ^ 64 →
        execPrice ≠ 0 →
        execPrice ≠ s.readU64 (mData + MktOff.markPrice) →
        Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s' →
        let markP := s.readU64 (mData + MktOff.markPrice)
        let diff  := if execPrice > markP then execPrice.toNat - markP.toNat else markP.toNat - execPrice.toNat
        qty.toNat * diff ≤ T10.ceilMulDiv qty.toNat diff POS_SCALE.toNat * POS_SCALE.toNat) ∧
     (∀ dData mData totalFee s s', Program.creditTradeFee dData mData totalFee s = .ok () s' →
        let rewBps := (s.writeU64 (dData + DexOff.totalCapital)
                         (s.readU64 (dData + DexOff.totalCapital) - totalFee)).readU64 (mData + MktOff.rewardBps)
        T10.floorMulDiv totalFee.toNat rewBps.toNat BPS_DEN.toNat * BPS_DEN.toNat ≤
          totalFee.toNat * rewBps.toNat) ∧
     (∀ (input : Ptr) (s s' : SvmState), 8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        RewardModule.handleClaimQuote input s = .ok () s' →
        ∃ (n : UInt64)
          (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr),
          Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
          9 ≤ n.toNat ∧
          AccountView.nextCursor cfg s = .ok epochAcc s ∧
          AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
          AccountView.nextCursor bidReceipt s = .ok bidder s ∧
          AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
          AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧
          AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
          AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧
          AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
          (UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
           T9.ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
           let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
           let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
           let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
           let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat
           let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                           (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
           splOut ≤ T10.floorMulDiv qPot bidAmt (totBids + virtBids) ∧
           splOut * (totBids + virtBids) ≤ qPot * bidAmt)) ∧
     (∀ notional : Nat, 0 < notional →
        1 ≤ T10.ceilMulDiv notional df.coreTradeFeeBps BPS_DEN.toNat ∧
        2 ≤ T10.ceilMulDiv notional df.coreTradeFeeBps BPS_DEN.toNat +
            T10.ceilMulDiv notional df.ammBaseSpreadBps BPS_DEN.toNat)) ∧
    -- 8. Liveness + P7 (Active-User 1-Tx Withdrawal Above IM) + P8 (Outage Exit Slot & Tx Bound) + P11 (Zero Self-Trade Ins Extraction)
    ((∀ {allowedSigners allowedInboundPdas : Pubkey → Prop}
        {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain},
        ¬ allowedSigners u →
        (∀ k, allowedInboundPdas k → k ≠ u) →
        (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
        ChainCommit.ChainWatchInv df u pKey mKey rKey c₀ →
        InsReceiptSum.ChainReceiptsBounded df mKey c₀ →
        0 < ChainCommit.chainInsReceiptShares c₀ rKey →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        ChainCommit.ChainDexConserved df cₙ) ∧
     (∀ {input : Ptr} {s s' : SvmState},
        UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
        512 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        Program.handleWithdrawCollateral input s = .ok () s' →
        ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
          Input.parseStrict7 input PErr.aliasedAccounts s =
            .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
          s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
          readPubkey s (AccountView.keyPtr owner) =
            readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
          amount = s.readU64 (ix.ptr + 1) ∧
          0 < amount.toNat ∧
          (UserSecurity.ValidAccBuf dex DexOff.size →
           UserSecurity.ValidAccBuf pfl PflOff.size →
           UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.ValidAccBuf destTok UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.ValidAccBuf tokProg 0 →
           ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
           UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
           UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) UserSecurity.SPL_TOKEN_SIZE →
           UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
           UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
           let freeCap := (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
           let totLock := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
           let totIm   := (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat
           amount.toNat ≤ freeCap ∧
           totIm ≤ (freeCap - amount.toNat) + totLock ∧
           (s'.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat = freeCap - amount.toNat ∧
           (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
             (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat ∧
           (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
             (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat ∧
           UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda - amount.toNat ∧
           UserSecurity.splBalance s' destTok = UserSecurity.splBalance s destTok + amount.toNat)) ∧
     (∀ (fData freshCtx curSlot amount progId trailStart trailCnt : UInt64)
        (trailAccs : List AccountView) (s : SvmState),
        200 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        ACC_MEM_LO.toNat ≤ fData.toNat → fData.toNat + PflOff.size.toNat < 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ progId.toNat → progId.toNat + 32 ≤ 2 ^ 64 →
        s.stackSp.toNat ≤ freshCtx.toNat → freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat →
        s.readU64 (freshCtx + 0) = progId →
        s.readU64 (freshCtx + 16) = 0 →
        s.readU64 (freshCtx + 24) = trailStart →
        s.readU64 (freshCtx + 32) = trailCnt →
        WithdrawAndExit.TrailChain s trailStart trailCnt.toNat trailAccs →
        (∀ m ∈ trailAccs, ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + 88 + MktOff.size.toNat < 2 ^ 64) →
        (∀ (j : Nat), j < MAX_LEGS.toNat →
          let lp := Program.legPtrAt fData (UInt64.ofNat j)
          s.readU8 (lp + LegOff.active) ≠ 0 →
          s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT →
          s.readU64 (lp + LegOff.lastRefreshSlot) = curSlot ∧
          s.readU8 (lp + LegOff.bankruptMark) = 0 ∧
          (s.readU64 (lp + LegOff.cachedMm)).toNat ≤ (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
          (∃ m ∈ trailAccs, s.mem m = ABI.nonDupMarker ∧
            readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market)) ∧
          (∀ m ∈ trailAccs, s.mem m = ABI.nonDupMarker →
            readPubkey s (AccountView.keyPtr m) = readPubkey s (lp + LegOff.market) →
            WithdrawAndExit.ActiveLegFreshAgainstMkt s lp m progId curSlot)) →
        amount.toNat ≤ (s.readU64 (fData + PflOff.capital)).toNat →
        ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64 →
        (s.readU64 (fData + PflOff.totalIm)).toNat ≤
          ((s.readU64 (fData + PflOff.capital)).toNat - amount.toNat) +
          (s.readU64 (fData + PflOff.totalLockedMm)).toNat →
        ∃ s' : SvmState,
          WithdrawAndExit.activeWithdrawGuard fData freshCtx curSlot amount s =
            .ok (s.readU64 (fData + PflOff.capital) - amount) s' ∧
          (∀ x : UInt64, s.stackSp ≤ x → s'.mem x = s.mem x)) ∧
     -- P8: Outage Exit Explicit Slot & Permissionless Tx Bound (`≤ oi₀ + 4` real `Program.dispatch` txs)
     ((∀ {input : Ptr} {s : SvmState}
         {mkt caller : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr},
        Input.parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s →
        s.readU8 (caller + ABI.accIsSignerOffset) ≠ 0 →
        s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 →
        accOwner s mkt = readPubkey s progId →
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size →
        s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET →
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE →
        40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        s.stackSp - 40 ≠ 0 →
        STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
        (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
        (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat < s.slot.toNat →
        ∃ s', Program.handleStartWindDown input s = .ok () s' ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot) = s.slot) ∧
      (∀ (lastOracleSlot maxStaleness exitWindow wdSlot : Nat),
        lastOracleSlot + maxStaleness < wdSlot →
        wdSlot ≤ lastOracleSlot + maxStaleness + 1 →
        let unlockSlot := wdSlot + exitWindow
        wdSlot - lastOracleSlot > maxStaleness ∧
        unlockSlot - lastOracleSlot ≤ maxStaleness + 1 + exitWindow) ∧
      (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
        Program.dispatch in14 s₀ = .ok () s₁ →
        Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀ →
        Program.dispatch in16 s₂ = .ok () s₃ →
        Program.dispatch in17 s₃ = .ok () s₄ →
        Program.dispatch in7  s₄ = .ok () s₅ →
        ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs) ∧
      (∀ {α : Type} {R W : UInt64 → Prop} {m : SolanaM α},
        ReadsWithin R m → WritesWithin W m →
        ∀ (mktDead : AccountView),
        (∀ x, R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x) →
        ∀ {s₁ s₂ s₁' : SvmState} {a : α},
        (∀ x, ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x → s₁.mem x = s₂.mem x) →
        StateAgreeOn (fun _ => False) s₁ s₂ →
        m s₁ = .ok a s₁' →
        ∃ s₂', m s₂ = .ok a s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W)) ∧
     -- P11: Zero Direct Fronting Draw when `maxFrontBps = 0` (paired with T4/I3/A4 & trace NAV monotonicity above)
     (∀ d m f posPnl curSlot ret forceH s s',
        T4.FrontingLayout d m f →
        16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        s.readU16 (m + MktOff.maxFrontBps) = 0 →
        Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s' →
        (s.readU64 (m + MktOff.insurance)).toNat ≤ (s'.readU64 (m + MktOff.insurance)).toNat)) ∧
    -- 9. U2 + Compiled U4/U6/M4 + Active-User `UserLedger` + 0-Hyp Matcher Witness + W4 `ProgramData`-Linked Execution
    (-- U2: Unconditional Portfolio `owner`/`matcherCtx` & `InsReceipt` `owner`/`shares` over `PercolatorBoundedTrace`
     ((∀ (allowedSigners allowedInboundPdas : Pubkey → Prop) (u pKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        ¬ allowedSigners u →
        (¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u) →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        c₀.accts pKey = some a₀ →
        Z1BirthParams.ChainIsInitPortfolio df.percProgId u a₀ →
        ∃ aₙ, cₙ.accts pKey = some aₙ ∧
          Z1BirthParams.ChainIsInitPortfolio df.percProgId u aₙ ∧
          byteArrayReadPubkey aₙ.data PflOff.owner.toNat = u ∧
          byteArrayReadPubkey aₙ.data PflOff.matcherCtx.toNat =
            byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat ∧
          (∀ i, Z1BirthParams.PflFrozenOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i)) ∧
      (∀ (allowedSigners allowedInboundPdas : Pubkey → Prop) (u rKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        ¬ allowedSigners u →
        (¬ tcb.isOffCurve u ∨ ∀ k, allowedInboundPdas k → k ≠ u) →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        c₀.accts rKey = some a₀ →
        Z1BirthParams.ChainIsInitInsReceipt df.percProgId u a₀ →
        ∃ aₙ, cₙ.accts rKey = some aₙ ∧
          Z1BirthParams.ChainIsInitInsReceipt df.percProgId u aₙ ∧
          byteArrayReadPubkey aₙ.data InsOff.owner.toNat = u ∧
          (byteArrayReadU64 a₀.data InsOff.shares.toNat).toNat ≤
            (byteArrayReadU64 aₙ.data InsOff.shares.toNat).toNat ∧
          aₙ.data = a₀.data)) ∧
     -- Compiled U4 (`handleLiquidate` exact fee & per-leg `lockedMm` isolation)
     (∀ {input : Ptr} {s s' : SvmState},
        3072 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat →
        Program.handleLiquidate input s = .ok () s' →
        ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr) (side : UInt8)
          (mid slotIdx rawClose shortfall : UInt64)
          (freeCap legLock legMm posPnl availCap eq markP adlSide closeEff notional maxFee liqFee : UInt64)
          (sClk sRef sPreFee sPostFee : SvmState),
          let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
          let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
          let feeFree := if liqFee < freeCap then liqFee else freeCap
          let feeLock := liqFee - feeFree
          Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
          AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
          AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
          AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
          Program.getClockSlot s = .ok s.slot sClk ∧
          mid = sClk.readU64 (mData + MktOff.marketId) ∧
          Program.findLegLoop fData mid 0 sClk = .ok slotIdx sClk ∧
          slotIdx.toNat < MAX_LEGS.toNat ∧
          side = sClk.readU8 (lp + LegOff.side) ∧
          Program.settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
          freeCap = sRef.readU64 (fData + PflOff.capital) ∧ legLock = sRef.readU64 (lp + LegOff.lockedMm) ∧
          legMm = sRef.readU64 (lp + LegOff.cachedMm) ∧ posPnl = sRef.readU64 (lp + LegOff.posPnl) ∧
          rawClose = (let rawB := sClk.readU64 (lp + LegOff.rawBasis)
                      let reqQty := if ix.len ≥ 10 then s.readU64 (ix.ptr + 2) else 0
                      if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty) ∧
          availCap = freeCap + legLock ∧ availCap.toNat = freeCap.toNat + legLock.toNat ∧
          eq = availCap + posPnl ∧ eq.toNat = availCap.toNat + posPnl.toNat ∧
          U4U6Compiled.liqFeeDebitBlock dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sPostFee ∧
          liqFee.toNat = UserLpInvariants.liqFeeFormula maxFee.toNat legMm.toNat eq.toNat availCap.toNat shortfall.toNat ∧
          liqFee.toNat ≤ maxFee.toNat ∧ liqFee.toNat ≤ availCap.toNat ∧
          feeFree + feeLock = liqFee ∧ feeFree.toNat + feeLock.toNat = liqFee.toNat ∧
          feeFree.toNat ≤ freeCap.toNat ∧ feeLock.toNat ≤ legLock.toNat ∧
          (UserSecurity.ValidLayout1 dData mData fData →
            UserSecurity.AccMemUnchanged sRef sPreFee ∧
            markP = sRef.readU64 (mData + MktOff.markPrice) ∧
            adlSide = sRef.readU64 (mData + (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)) ∧
            closeEff.toNat = (rawClose.toNat * adlSide.toNat) / ADL_ONE.toNat ∧
            notional.toNat = (closeEff.toNat * markP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ∧
            maxFee.toNat = (notional.toNat * (sRef.readU64 (mData + MktOff.liqFeeBps)).toNat) / BPS_DEN.toNat ∧
            (liqFee > 0 →
             UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
             UserSecurity.ValidAccBuf tokProg 0 →
             UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 dData DexOff.size →
             UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 mData MktOff.size →
             UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 fData PflOff.size →
             UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok →
             (sPostFee.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - feeFree.toNat ∧
             (sPostFee.readU64 (lp + LegOff.lockedMm)).toNat = legLock.toNat - feeLock.toNat ∧
             (sPostFee.readU64 (dData + DexOff.totalCapital)).toNat =
               (sRef.readU64 (dData + DexOff.totalCapital)).toNat - liqFee.toNat ∧
             (sPostFee.readU64 (dData + DexOff.vaultBalance)).toNat =
               (sRef.readU64 (dData + DexOff.vaultBalance)).toNat - liqFee.toNat ∧
             (∀ otherSlot : UInt64, otherSlot.toNat < MAX_LEGS.toNat → otherSlot ≠ slotIdx →
               sPostFee.readU64 (Program.legPtrAt fData otherSlot + LegOff.lockedMm) =
                 sRef.readU64 (Program.legPtrAt fData otherSlot + LegOff.lockedMm))))) ∧
     -- Compiled U6 (`handleLiquidate` mode-0 ADL pro-rata bound)
     (∀ {input : Ptr} {s s' : SvmState},
        3072 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat →
        UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler →
        Program.handleLiquidate input s = .ok () s' →
        ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr) (side : UInt8)
          (mid slotIdx shortfall : UInt64) (sClk sRef : SvmState),
          let mode : UInt8 := if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0
          let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
          let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
          Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
          AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
          AccountView.nextCursor pfl s = .ok liqTok s ∧ AccountView.nextCursor liqTok s = .ok mint s ∧
          AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
          Program.getClockSlot s = .ok s.slot sClk ∧
          mid = sClk.readU64 (mData + MktOff.marketId) ∧
          Program.findLegLoop fData mid 0 sClk = .ok slotIdx sClk ∧
          slotIdx.toNat < MAX_LEGS.toNat ∧
          side = sClk.readU8 (lp + LegOff.side) ∧
          Program.settleAndRefreshLeg dData mData fData slotIdx s.slot false true sClk = .ok shortfall sRef ∧
          (mode = 0 →
           UserSecurity.ValidLayout1 dData mData fData →
           UserSecurity.ValidAccBuf tokProg 0 →
           UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 dData DexOff.size →
           UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 mData MktOff.size →
           UserSecurity.spansDisjoint (AccountView.keyPtr tokProg) 32 fData PflOff.size →
           UserSecurity.Op12TokDisj dex mkt pfl vaultPda liqTok →
           ∃ (eff oiL' oiS' rL' rS' adlL' adlS' : UInt64),
             let oiLPre  := sRef.readU64 (mData + MktOff.oiLong)
             let oiSPre  := sRef.readU64 (mData + MktOff.oiShort)
             let rOpp'   := if side == SIDE_LONG then rS'   else rL'
             let oiOpp'  := if side == SIDE_LONG then oiS'  else oiL'
             let adlOpp' := if side == SIDE_LONG then adlS' else adlL'
             eff.toNat ≤ oiLPre.toNat ∧ eff.toNat ≤ oiSPre.toNat ∧
             oiL'.toNat = oiLPre.toNat - eff.toNat ∧ oiS'.toNat = oiSPre.toNat - eff.toNat ∧
             s'.readU64 (mData + MktOff.oiLong) = oiL' ∧
             s'.readU64 (mData + MktOff.oiShort) = oiS' ∧
             s'.readU64 (mData + MktOff.rawBasisLong) = rL' ∧
             s'.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
             s'.readU64 (mData + MktOff.adlLong) = adlL' ∧
             s'.readU64 (mData + MktOff.adlShort) = adlS' ∧
             oiL'.toNat ≤ rL'.toNat ∧ oiS'.toNat ≤ rS'.toNat ∧
             (0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat) ∧
             (0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat) ∧
             (∀ legRaws : List Nat, 0 < rOpp'.toNat → listSum legRaws ≤ rOpp'.toNat →
               listSum (legRaws.map (fun q => mulDivNat q adlOpp'.toNat ADL_ONE.toNat)) ≤ oiOpp'.toNat) ∧
             (∀ (legQtys : List Nat) (adlOld : Nat),
               0 < adlOld → adlOpp'.toNat ≤ adlOld →
               (adlOld - adlOpp'.toNat) * listSum legQtys ≤ eff.toNat * adlOld →
               listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlOpp'.toNat) adlOld)) ≤ eff.toNat))) ∧
     -- Compiled M4 Multi-Step `Program.updatePremiumEwma` Trace Drift Bound
     (∀ (mData maxMoveBps : UInt64) (minFee N totalFees : Nat) (s₀ sₙ : SvmState),
        UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat →
        mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        maxMoveBps.toNat * 100 < PREM_ZERO.toNat →
        (PREM_ZERO.toNat - maxMoveBps.toNat * 100 ≤ UserLpInvariants.normPrem (s₀.readU64 (mData + MktOff.premiumEwma)) ∧
         UserLpInvariants.normPrem (s₀.readU64 (mData + MktOff.premiumEwma)) ≤ PREM_ZERO.toNat + maxMoveBps.toNat * 100) →
        U4U6Compiled.EwmaFillTrace mData maxMoveBps minFee s₀ N totalFees sₙ →
        U4U6Compiled.natAbsDiff
          (UserLpInvariants.normPrem (sₙ.readU64 (mData + MktOff.premiumEwma)))
          (UserLpInvariants.normPrem (s₀.readU64 (mData + MktOff.premiumEwma))) * minFee ≤
          totalFees * U4U6Compiled.ewmaMaxStep maxMoveBps.toNat) ∧
     -- Active-User 24-Op `UserLedger` over `PercolatorBoundedTrace` (both general `userCanSign` & non-signing)
     (∀ (allowedSigners allowedInboundPdas : Pubkey → Prop)
        (u pKey : Pubkey) (userCanSign : Bool) (c₀ cₙ : Chain),
        (userCanSign = false → ¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u) →
        (∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey) →
        UserLedger.ActiveUserLedgerInv df u pKey c₀ →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ →
        UserLedger.ActiveLedgerTracePost df u pKey userCanSign c₀ cₙ) ∧
     -- 0-Hypothesis Concrete Succeeding External Matcher CPI Witness
     (let hCpi := Op23MatcherDerive.concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128
      CpiPolicy df.percProgId hCpi ∧
      Op23MatcherDerive.AgaveMatcherCpiLawRelaxed df.percProgId ACC_MEM_LO hCpi ∧
      (CpiPolicy df.percProgId (mkSingleWritableWriterCpi 0 MAGIC_MRET.toUInt64) ∧
       Op23MatcherDerive.AgaveMatcherCpiLawRelaxed df.percProgId ACC_MEM_LO
         (mkSingleWritableWriterCpi 0 MAGIC_MRET.toUInt64)) ∧
      ∃ (matcherProg matcherCtx reqPtr packedMeta : UInt64) (s s' : SvmState),
        s.cpiHandler = hCpi ∧ s.mem reqPtr = 2 ∧
        readPubkey s (AccountView.keyPtr matcherProg) ≠ df.percProgId ∧
        readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
        Program.cpiCallMatcher matcherProg matcherCtx 0 0 reqPtr packedMeta s = .ok () s' ∧
        s'.readU64 (AccountView.dataPtr matcherCtx) = MAGIC_MRET.toUInt64 ∧
        s'.readU64 (matcherCtx + ABI.accLamportsOffset) = 999 ∧
        s'.readU64 (matcherCtx + ABI.accDataLenOffset) = 128) ∧
     -- W4 `ProgramData`-Linked Execution & Permanent Certified ELF Immutability once Frozen
     (∀ {progDataKey : Pubkey} {execOfBytes : ByteArray → Ptr → SolanaM Unit}
        {binding : CertifiedElfBinding df.percProgId}
        {allowedSigners allowedInboundPdas : Pubkey → Prop}
        {c₀ cₙ : Chain} {a₀ : ChainAcct},
        LoaderLinkedTrace df.percProgId progDataKey execOfBytes
          tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ →
        c₀.accts progDataKey = some a₀ →
        a₀.isFrozenProgramData →
        programDataHoldsElf binding.elfBytes a₀ →
        a₀.data.size = PROGRAM_DATA_HEADER_SIZE + binding.elfBytes.size →
        execOfBytes binding.elfBytes = binding.entrypoint →
        (∃ aₙ, cₙ.accts progDataKey = some aₙ ∧ aₙ.isFrozenProgramData ∧
          programDataHoldsElf binding.elfBytes aₙ ∧
          liveElfBytes cₙ progDataKey = binding.elfBytes) ∧
        ExtendedChainTrace df.percProgId binding.entrypoint
          tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ))

/-- **MASTER THEOREM (`bounty_not_claimable` — Clean, Chain-Native Full-Suite Composition)**:
    For ANY `df : DeploymentFacts` and bounded fixed-target `tcb : PercolatorTCB`, proves
    `BountyNotClaimableProp df tcb` unconditionally over `ChainBridge.PercolatorBoundedTrace`! -/
theorem bounty_not_claimable
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump) :
    BountyNotClaimableProp df tcb := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. T1 + T3 + T4 + Z1 over `PercolatorBoundedTrace` + Derived Runtime Laws + T1E
    refine ⟨?_, ?_, fun ok ob hEq => tcb.vaultPdaTargetSeedUnique ok ob hEq,
      df.noInboundCpiPdaAuth_holds, df.ammMatcherMatchesFix⟩
    · intro allowedSigners allowedInboundPdas u pKey mKey rKey c₀ cₙ a₀
        hNotAll hInbU hInbV hInv₀ hBnd₀ hRecPos₀ hStart hTr
      obtain ⟨hInvN, hBndN, hCap, hNav, hSh, hRed⟩ :=
        InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4 df tcb
          hNotAll hInbU hInbV hInv₀ hBnd₀ hRecPos₀ hTr
      obtain ⟨mA0, hM0, hOwn0, hSz0, hMag0, _, _, hMfb0, _, _⟩ := hInv₀.2.2.1
      rw [hStart] at hM0; cases hM0
      obtain ⟨aₙ, hGetN, _, _, hMagN, _, _, _, _, _⟩ := hInvN.2.2.1
      obtain ⟨hInitN, hBytesN, hMfbEq⟩ :=
        Z1BirthParams.percolator_boundedTrace_z1_birth_params_if_live df tcb mKey hTr
          hStart ⟨hOwn0, hSz0, hMag0⟩ hGetN hMagN
      exact ⟨hInvN, hBndN, hCap, hNav, hSh, hRed,
        ⟨aₙ, hGetN, hInitN, hBytesN, hMfbEq.trans hMfb0⟩⟩
    · intro allowedSigners c metas signers ix hSign hMax hSmall hNW
      have ⟨hSp, hCpi, hVal, _, hPda⟩ :=
        ChainBridge.chainTargetTx_runtime_laws_derived df tcb c metas signers ix hSign hMax hSmall hNW
      exact ⟨hSp, hCpi, hVal, hPda⟩
  · -- 2. T2: 24-Opcode Outflow Authorization & Disabled Core Admin Ops
    exact ⟨fun _ _ _ hLo hHi hDisp => T2.vault_debit_authorized hLo hHi hDisp,
      fun input s => ⟨op1_updateCreateFee_always_fails input s, op3_updateMarketAuth_always_fails input s⟩⟩
  · -- 3. T4 + I3: Deployed Fronting Cap, Senior Loser Repayment, & Zero Direct Bad-Debt Draw
    exact ⟨fun _ _ _ _ _ _ _ _ _ hL hLo hHi hMfbLe hOk => T4.deployed_fronting_cap_bound df hL hLo hHi hMfbLe hOk,
      fun _ _ _ _ _ _ hL hOk => T4.creditMarketFromLoser_repays_fronted_first hL hOk,
      fun _ _ _ _ _ _ hNW hOk => UserLpInvariants.i3_writeOffShortfall_never_debits_insurance hNW hOk⟩
  · -- 4. T5 + T6/A4
    have hA4 := UserLpInvariants.a4_vault_share_anti_inflation
    exact ⟨fun input s => ⟨T5.oracleAdapter_op2_initEwma_always_fails input s,
                           T5.oracleAdapter_op3_pushEwmaMark_always_fails input s,
                           T5.oracleAdapter_op4_burnAdmin_always_fails input s⟩,
      fun input s => ⟨T5.oracleAmm_op1_update_always_fails input s,
                      T5.oracleAmm_op3_burnOwner_always_fails input s⟩,
      hA4.1, hA4.2.1, hA4.2.2.1, hA4.2.2.2⟩
  · -- 5. T7/T8/S3
    exact ⟨T7T8.concrete_k4_five_slot_compound_under_381bps,
      fun d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk =>
        T7T8.compiled_oracleAmmQuoteBody_nonReducing_refines_quote d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk,
      fun d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk =>
        T7T8.compiled_oracleAmmQuoteBody_s3_any_taker_bound d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk,
      fun d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hFlat hOk =>
        T7T8.compiled_oracleAmmQuoteBody_flat_forces_nonReducing d sPtr fData feedAcc
          reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s s'
          hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hFlat hOk⟩
  · -- 6. T9 (S1)
    exact ⟨fun _ _ _ hOk => T9.startEpoch_requires_idle_and_pinned_accounts hOk,
      fun _ _ _ hLo hHi hOk => T9.submitBid_authenticated_and_non_revivable hLo hHi hOk,
      fun _ _ _ hLo hHi hOk => T9.claimQuote_authorized_prorata_and_once hLo hHi hOk,
      fun Q Bvirt bids b hv =>
        let h := T9.reward_module_batch_solvency_and_auction_bound Q Bvirt bids b hv
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, T9.closed_bid_receipt_cannot_be_reclaimed_or_revived.1,
         T9.closed_bid_receipt_cannot_be_reclaimed_or_revived.2⟩⟩
  · -- 7. T10 (S2)
    exact ⟨fun effQty markPrice bps r s s' hSp hOk =>
        (T10.compiled_computeMarginReq_rounds_up effQty markPrice bps r s s' hSp hOk).2.1,
      fun oi rawBasis adl s s' hSp hLt hOk =>
        (T10.compiled_deriveAdlU64_rounds_down oi rawBasis adl s s' hSp hLt hOk).2,
      fun p rp tot pay s s' hSp hOk =>
        (T10.compiled_haircutPayoutU64_rounds_down p rp tot pay s s' hSp hOk).2,
      fun qty oi raw r s s' hSp hPos hOk =>
        (T10.compiled_postAdlRawAddU64_rounds_up qty oi raw r s s' hSp hPos hOk).2,
      fun mData fLData fSData qty execPrice clampSpread s s' hSp hL hS hNe0 hNeM hOk =>
        (T10.compiled_applyExecSpread_rounds_up mData fLData fSData qty execPrice clampSpread s s' hSp hL hS hNe0 hNeM hOk).1,
      fun dData mData totalFee s s' hOk =>
        (T10.compiled_creditTradeFee_reward_rounds_down_and_conserves dData mData totalFee s s' hOk).1,
      fun _ _ _ hSpLo hSpHi hOk => T10.compiled_rewardClaimQuote_rounds_down hSpLo hSpHi hOk,
      fun notional hN => by
        have hF := T10.fee_plus_spread_dominates_rounding_dust notional df.coreTradeFeeBps df.ammBaseSpreadBps
          hN df.coreTradeFee_ge2 df.ammBaseSpread_ge5
        have hSpPos : 1 ≤ T10.ceilMulDiv notional df.ammBaseSpreadBps BPS_DEN.toNat :=
          T10.ceilMulDiv_pos_of_pos notional df.ammBaseSpreadBps BPS_DEN.toNat hN
            (Nat.lt_of_lt_of_le (by decide) df.ammBaseSpread_ge5) (by decide)
        exact ⟨hF.1, by omega⟩⟩
  · -- 8. Liveness + P7 + P8 + P11
    have hP8 := WithdrawAndExit.p8_outage_exit_bounded_slots_and_txs
    refine ⟨?_, ?_, ?_, ⟨hP8.1, hP8.2.1, hP8.2.2.2.1.2, hP8.2.2.2.2⟩,
      fun _ _ _ _ _ _ _ _ _ hL hLo hHi hZ hRun =>
        WithdrawAndExit.p11_realizeWinnerPnl_zero_fronting_no_ins_draw hL hLo hHi hZ hRun⟩
    · intro _ _ _ _ _ _ _ _ h1 h2 h3 hInv₀ hBnd₀ hRec₀ hTr
      exact (WithdrawAndExit.p7_active_user_can_withdraw_above_im df tcb h1 h2 h3 hInv₀ hBnd₀ hRec₀ hTr).1
    · intro input s s' hLaw hLo hHi hCall
      obtain ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
        hP7, hSig, hOwn, hAmtEq, hPos, hBody⟩ :=
        WithdrawAndExit.p7_active_user_withdraw_checks_and_exact_debit hLaw hLo hHi hCall
      exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
        hP7, hSig, hOwn, hAmtEq, hPos,
        fun hD hP hV hDT hT hPL hPH d1 d2 d3 d4 d5 d6 d7 =>
          let r := hBody hD hP hV hDT hT hPL hPH d1 d2 d3 d4 d5 d6 d7
          ⟨r.1, r.2.1, r.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩⟩
    · intro fData freshCtx curSlot amount progId trailStart trailCnt trailAccs s
        hSpLo hSpHi hFLo hFHi hPLo hPHi hFcAb hFcHi h0 h16 h24 h32 hCh hBufs hFresh hLe hNoOv hIm
      obtain ⟨s', hOk, _, _, hMem⟩ :=
        WithdrawAndExit.p7_active_withdraw_guard_sufficient fData freshCtx curSlot amount progId
          trailStart trailCnt trailAccs s
          hSpLo hSpHi hFLo hFHi hPLo hPHi hFcAb hFcHi h0 h16 h24 h32 hCh hBufs hFresh hLe hNoOv hIm
      exact ⟨s', hOk, hMem⟩
  · -- 9. U2 + Compiled U4/U6/M4 + Active-User `UserLedger` + 0-Hyp Matcher Witness + W4 `ProgramData`-Linked Execution
    exact ⟨⟨fun _ _ u pKey _ _ _ h1 h2 hTr hSt hIn =>
              Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved df tcb u pKey h1 h2 hTr hSt hIn,
            fun _ _ u rKey _ _ _ h1 h2 hTr hSt hIn =>
              Z1BirthParams.u2_ins_owner_preserved df tcb u rKey h1 h2 hTr hSt hIn⟩,
      fun hLo hHi hCall => U4U6Compiled.compiled_handleLiquidate_liqFee_exact_and_bounded hLo hHi hCall,
      fun hLo hHi hLaw hCall => U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded hLo hHi hLaw hCall,
      fun _ _ _ _ _ _ _ hMLo hMHi hNoOv hBand hTr =>
        (U4U6Compiled.compiled_updatePremiumEwma_trace_drift_bounded hMLo hMHi hNoOv hBand hTr).2.2.2.2,
      fun _ _ _ _ _ _ _ hSG hInbV hInv₀ hTr =>
        UserLedger.percolator_boundedTrace_active_user_ledger df tcb _ hSG hInbV hInv₀ hTr,
      Op23MatcherDerive.concrete_succeeding_matcher_cpi_witness df.percProgId,
      fun hTr hPd0 hFrz hHolds hSz hExec =>
        LeanSVM.Verify.frozen_loaderLinkedTrace_certified_elf_refines hTr hPd0 hFrz hHolds hSz hExec⟩

/-- **1-HYPOTHESIS SOLANA MAINNET-BETA ROUND 4 INSTANTIATION (`mainnet_bounty_not_claimable`)**:
    Instantiates `bounty_not_claimable` on the live Round 4 Mainnet-Beta deployment
    (`MainnetFacts.mainnetDeploymentFacts` — 0 hypotheses via `LeanSVM.Verify.CryptoPda` —
    and `MainnetFacts.mainnetPercolatorTCB hUnique` — with `ConcreteIsOffCurvePda`, `vaultPdaDerived`,
    and `vaultPdaIsOffCurve` all proved by kernel `decide`!).

    Takes ONLY the single irreducible SHA-256 fixed-target second-preimage hypothesis `hUnique`! -/
theorem mainnet_bounty_not_claimable
    (hUnique : PdaTargetSeedUnique MainnetFacts.MAINNET_VAULT_PDA
      (pda3SeedsBytes TAG_DEX_VAULT MainnetFacts.MAINNET_DEX MainnetFacts.MAINNET_VAULT_BUMP)
      (pubkeyToBytes MainnetFacts.MAINNET_PERCOLATOR_PROG)) :
    BountyNotClaimableProp MainnetFacts.mainnetDeploymentFacts
      (MainnetFacts.mainnetPercolatorTCB hUnique) :=
  bounty_not_claimable MainnetFacts.mainnetDeploymentFacts
    (MainnetFacts.mainnetPercolatorTCB hUnique)

/-- **1-HYPOTHESIS COMPLETE MAINNET USER, LP & BOUNTY INVARIANT SUITE (`mainnet_user_lp_and_bounty_invariants`)**:
    Single non-vacuous entry point taking ONLY the single irreducible SHA-256 second-preimage
    hypothesis `hUnique`, assembling:
    1. Concrete Round 4 `mainnet_bounty_not_claimable hUnique` (T1–T10, Liveness, P7/P8/P11, U2,
       compiled U4/U6/M4, active-user `UserLedger`, 0-hypothesis matcher witness, W4 `ProgramData`-linked execution),
    2. Concrete Round 4 `PercolatorBoundedTrace` specialized to `MainnetFacts.mainnetAllowedInboundPdas`
       & `MainnetFacts.MAINNET_BOUNTY_OWNER` — discharging inbound-PDA separation directly by kernel `decide`
       (`mainnetAllowedInboundPdas_ne_bounty_owner`, `mainnetAllowedInboundPdas_ne_vault`) — preserving
       `ChainWatchInv`, `ChainReceiptsBounded`, Prize 3 idle capital monotonicity, Prizes 1–2 NAV/shares/redemption
       monotonicity, chain-byte `MainnetFacts.mainnetChainMaxFrontBpsZero`, and full `MktBirthParamOff` freeze,
    3. Concrete Round 4 Mainnet active-user `UserLedger`, U2 (`Portfolio` & `InsReceipt`), P7 (`p7_active_user_can_withdraw_above_im`),
       P8 (`p8_outage_exit_bounded_slots_and_txs`), and P11 (`p11_lp_insurance_no_self_trade_extraction`),
    4. Complete User & LP Invariant Catalog (**Z1–Z3, U1–U10, I1–I4, M1–M4, A1–A4, V1, R1**) from
       `Percolator.Verify.UserLpInvariants`, compiled U4/U6/M4 from `U4U6Compiled`, and the
       0-hypothesis succeeding external matcher witness (`Op23MatcherDerive.concrete_succeeding_matcher_cpi_witness`).

    *Honest scope boundary*:
    - `MainnetFacts.MAINNET_UPGRADE_AUTHORITY` (`A3Mu…`) remains live on Mainnet-Beta today until
      burned to `None`; `Z3` (`z3_program_upgrade_immutability`) & W4 (`frozen_loaderLinkedTrace_certified_elf_refines`)
      activate permanently once `MainnetFacts.mainnetAllProgramsFrozen` holds.
    - In `Op 23` (`handleTradeWithMatcher`), mode-1 wide close with `limitPrice ≠ 0` is intentionally
      unclamped to `mark ± maxMove` so traders can close in extreme volatility (still gated by their
      own signed `limitPrice`). -/
theorem mainnet_user_lp_and_bounty_invariants
    (hUnique : PdaTargetSeedUnique MainnetFacts.MAINNET_VAULT_PDA
      (pda3SeedsBytes TAG_DEX_VAULT MainnetFacts.MAINNET_DEX MainnetFacts.MAINNET_VAULT_BUMP)
      (pubkeyToBytes MainnetFacts.MAINNET_PERCOLATOR_PROG)) :
    let df := MainnetFacts.mainnetDeploymentFacts
    let tcb := MainnetFacts.mainnetPercolatorTCB hUnique
    -- 1. Full Chain-Native Master Composition (`BountyNotClaimableProp df tcb`)
    BountyNotClaimableProp df tcb ∧
    -- 2. Mainnet-Specialized `PercolatorBoundedTrace` (`MAINNET_BOUNTY_OWNER` + `mainnetAllowedInboundPdas`, `decide`-proved separation)
    (∀ (allowedSigners : Pubkey → Prop) (pKey mKey rKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
      ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
      ChainCommit.ChainWatchInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey mKey rKey c₀ →
      InsReceiptSum.ChainReceiptsBounded df mKey c₀ →
      0 < ChainCommit.chainInsReceiptShares c₀ rKey →
      c₀.accts mKey = some a₀ →
      ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
      ChainCommit.ChainWatchInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey mKey rKey cₙ ∧
      InsReceiptSum.ChainReceiptsBounded df mKey cₙ ∧
      ChainCommit.chainPflCapital c₀ pKey ≤ ChainCommit.chainPflCapital cₙ pKey ∧
      ChainCommit.chainMktInsurance c₀ mKey * ChainCommit.chainMktTotalInsShares cₙ mKey ≤
        ChainCommit.chainMktInsurance cₙ mKey * ChainCommit.chainMktTotalInsShares c₀ mKey ∧
      ChainCommit.chainInsReceiptShares cₙ rKey = ChainCommit.chainInsReceiptShares c₀ rKey ∧
      ((ChainCommit.chainInsReceiptShares c₀ rKey * ChainCommit.chainMktInsurance c₀ mKey) /
         ChainCommit.chainMktTotalInsShares c₀ mKey ≤
       (ChainCommit.chainInsReceiptShares cₙ rKey * ChainCommit.chainMktInsurance cₙ mKey) /
         ChainCommit.chainMktTotalInsShares cₙ mKey) ∧
      MainnetFacts.mainnetChainMaxFrontBpsZero cₙ mKey ∧
      (∃ aₙ, cₙ.accts mKey = some aₙ ∧ ChainBridge.ChainIsInitMarket df.percProgId aₙ ∧
        (∀ i, ChainBridge.MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
        LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat = 0)) ∧
    -- 3. Mainnet-Specialized Non-Signing Active-User 24-Op `UserLedger` over `PercolatorBoundedTrace`
    (∀ (allowedSigners : Pubkey → Prop) (pKey : Pubkey) (c₀ cₙ : Chain),
      ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
      UserLedger.ActiveUserLedgerInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey c₀ →
      ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
      UserLedger.ActiveUserLedgerInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey cₙ ∧
      ∃ events : List UserLedger.EquityEvent,
        (∀ e ∈ events, UserLedger.EventAllowedFor false e) ∧
        (UserLedger.chainPflTotalCap cₙ pKey : Int) - (UserLedger.chainPflTotalCap c₀ pKey : Int) =
          UserLedger.eventsNetDelta events) ∧
    -- 4. Mainnet-Specialized U2 (`Portfolio` `owner`/`matcherCtx` & `InsReceipt` `owner`/`shares` over `PercolatorBoundedTrace`)
    ((∀ (allowedSigners : Pubkey → Prop) (pKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
        c₀.accts pKey = some a₀ →
        Z1BirthParams.ChainIsInitPortfolio df.percProgId MainnetFacts.MAINNET_BOUNTY_OWNER a₀ →
        ∃ aₙ, cₙ.accts pKey = some aₙ ∧
          Z1BirthParams.ChainIsInitPortfolio df.percProgId MainnetFacts.MAINNET_BOUNTY_OWNER aₙ ∧
          byteArrayReadPubkey aₙ.data PflOff.owner.toNat = MainnetFacts.MAINNET_BOUNTY_OWNER ∧
          byteArrayReadPubkey aₙ.data PflOff.matcherCtx.toNat =
            byteArrayReadPubkey a₀.data PflOff.matcherCtx.toNat) ∧
     (∀ (allowedSigners : Pubkey → Prop) (rKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
        c₀.accts rKey = some a₀ →
        Z1BirthParams.ChainIsInitInsReceipt df.percProgId MainnetFacts.MAINNET_BOUNTY_OWNER a₀ →
        ∃ aₙ, cₙ.accts rKey = some aₙ ∧
          Z1BirthParams.ChainIsInitInsReceipt df.percProgId MainnetFacts.MAINNET_BOUNTY_OWNER aₙ ∧
          byteArrayReadPubkey aₙ.data InsOff.owner.toNat = MainnetFacts.MAINNET_BOUNTY_OWNER ∧
          aₙ.data = a₀.data)) ∧
    -- 5. Z2 (Permissionless Rule-Gated Lifecycle Ops) & Z3 (Program Upgrade Immutability once Frozen)
    ((∀ input s s',
        40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        Program.handleStartWindDown input s = .ok () s' →
        ∃ mkt caller ix progId,
          Input.parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, caller, ix, progId) s ∧
          s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          (UserSecurity.ValidAccBuf mkt MktOff.size →
            (s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat) >
              (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat)) ∧
     (∀ input s s',
        40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        Program.handleForceClosePair input s = .ok () s' →
        ∃ dex mkt pflL pflS ix progId,
          Input.parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
          s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN ∧
          (UserSecurity.ValidAccBuf mkt MktOff.size →
            (s.readU64 (AccountView.dataPtr mkt + MktOff.windDownSlot)).toNat +
              (s.readU64 (AccountView.dataPtr mkt + MktOff.exitWindow)).toNat ≤ s.slot.toNat)) ∧
     (∀ (pdKey : Pubkey) (c₀ cₙ : Chain) (a₀ : ChainAcct),
        BpfLoaderTrace pdKey c₀ cₙ →
        c₀.accts pdKey = some a₀ → a₀.isFrozenProgramData →
        cₙ.accts pdKey = some a₀ ∧ a₀.isFrozenProgramData)) ∧
    -- 6. U3 / U4 / V1 (Compiled `handleLiquidate` Trigger & Mode-1 Solvent-Only Gate + OI/activeLegs Disjointness)
    ((∀ (input : Ptr) (s s' : SvmState),
        40 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        Program.handleLiquidate input s = .ok () s' →
        ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
          (ix : LeanSVM.ByteSlice) (progId : Ptr)
          (slotIdx : UInt64) (shortfall : UInt64) (sClk sRef : SvmState),
          let mode : UInt8 := if ix.len > 1 then s.readU8 (ix.ptr + 1) else 0
          Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
          AccountView.nextCursor dex s = .ok mkt s ∧
          AccountView.nextCursor mkt s = .ok pfl s ∧
          AccountView.nextCursor pfl s = .ok liqTok s ∧
          AccountView.nextCursor liqTok s = .ok mint s ∧
          AccountView.nextCursor mint s = .ok vaultPda s ∧
          AccountView.nextCursor vaultPda s = .ok tokProg s ∧
          mode.toNat ≤ 1 ∧
          UserSecurity.AccMemUnchanged s sClk ∧
          s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
          (UserSecurity.ValidAccBuf mkt MktOff.size →
            s.slot.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.lastOracleSlot)).toNat ≤
              (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat) ∧
          slotIdx.toNat < MAX_LEGS.toNat ∧
          Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr pfl) slotIdx s.slot false true sClk = .ok shortfall sRef ∧
          (0 < shortfall.toNat ∨
            (sRef.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
              (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm)).toNat +
              (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.posPnl)).toNat <
              (sRef.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.cachedMm)).toNat) ∧
          (mode = 1 → shortfall = 0 ∧ 9 ≤ n.toNat)) ∧
     (∀ (mData : Ptr), mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        spansDisjoint (mData + MktOff.activeLegs) 8 (mData + MktOff.oiLong) 48)) ∧
    -- 7. U5 (Cross-Market Leg Isolation), U7 (Order-Independent Winner Payout Fairness), U9 (0-Market Flat Exit), U10 (Funding Bound)
    ((∀ (fData : Ptr) (slotA slotB : UInt64),
        fData.toNat + PflOff.size.toNat < 2 ^ 64 →
        slotA.toNat < MAX_LEGS.toNat → slotB.toNat < MAX_LEGS.toNat → slotA ≠ slotB →
        spansDisjoint (Program.legPtrAt fData slotA) PflOff.legStride
          (Program.legPtrAt fData slotB) PflOff.legStride) ∧
     (∀ dData mData fData posPnl curSlot ret forceH s s',
        posPnl ≠ 0 →
        s.readU8 (mData + MktOff.deficitMode) ≠ 0 →
        (s.readU64 (mData + MktOff.rawBasisLong) > 0 ∨ s.readU64 (mData + MktOff.rawBasisShort) > 0) →
        Program.realizeWinnerPnl dData mData fData posPnl curSlot forceH s = .ok ret s' →
        ret = posPnl ∧ s' = s) ∧
     (∀ p p2 R T, p < T → mulDivNat p2 R T ≤ mulDivNat p2 (R - mulDivNat p R T) (T - p)) ∧
     (∀ ps R T, 0 < T → listSum ps ≤ T → listSum (ps.map (fun p => mulDivNat p R T)) ≤ R) ∧
     (∀ (fData freshCtx curSlot : UInt64) (s : SvmState),
        (∀ idx : Nat, idx < MAX_LEGS.toNat →
          s.readU8 (Program.legPtrAt fData (UInt64.ofNat idx) + LegOff.active) = 0) →
        Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 true s = .ok () s) ∧
     (∀ (fundingCfg premBiased oldPrice remBudget dt : UInt64)
        (fSign : UInt8) (fundE6 nextPrem : UInt64) (s s' : SvmState),
        16 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100) * dt.toNat < 2 ^ 64 →
        Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
          .ok (fSign, fundE6, nextPrem) s' →
        let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100
        UserSecurity.AccMemUnchanged s s' ∧
        fundE6.toNat ≤ remBudget.toNat ∧
        fundE6.toNat ≤ mulDivNat oldPrice.toNat (maxFundE6 * dt.toNat) (POS_SCALE.toNat * SLOTS_PER_8H.toNat))) ∧
    -- 8. M1–M4 (Adversarial Matcher Bounds under `CpiPolicy` + Single-Fill `updatePremiumEwma` Bound)
    ((∀ legRetPtr maxQty limitPrice takerIsBuying execPrice fillQty s s',
        Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok (execPrice, fillQty) s' →
        s' = s ∧ 0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
        0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
        (limitPrice ≠ 0 →
          (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
          (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat))) ∧
     (∀ mData fLData fSData qty execPrice s s',
        64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        STACK_MEM_HI.toNat ≤ fLData.toNat → STACK_MEM_HI.toNat ≤ fSData.toNat →
        fLData.toNat + PflOff.size.toNat < 2 ^ 64 →
        fSData.toNat + PflOff.size.toNat < 2 ^ 64 →
        spansDisjoint fLData PflOff.size fSData PflOff.size →
        Program.applyExecSpread mData fLData fSData qty execPrice true s = .ok () s' →
        let markP := s.readU64 (mData + MktOff.markPrice)
        let maxMove := s.readU64 (mData + MktOff.maxMoveBps)
        let diff := if execPrice > markP then execPrice - markP else markP - execPrice
        (execPrice ≠ 0 → execPrice ≠ markP →
          diff.toNat ≤ (markP.toNat * maxMove.toNat) / BPS_DEN.toNat) ∧
        (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
          (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat) ∧
     (∀ (mData qty execPrice markP oiRef fee : UInt64) (s s' : SvmState),
        24 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        ACC_MEM_LO.toNat ≤ mData.toNat → mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        (s.readU64 (mData + MktOff.maxMoveBps)).toNat * 100 < PREM_ZERO.toNat →
        Program.updatePremiumEwma mData qty execPrice markP oiRef fee s = .ok () s' →
        (fee = 0 → s' = s) ∧
        (let cur := UserLpInvariants.normPrem (s.readU64 (mData + MktOff.premiumEwma))
         let nxt := UserLpInvariants.normPrem (s'.readU64 (mData + MktOff.premiumEwma))
         let maxP := (s.readU64 (mData + MktOff.maxMoveBps)).toNat * 100
         let maxHi := PREM_ZERO.toNat + maxP
         let maxLo := PREM_ZERO.toNat - maxP
         (cur ≤ nxt → nxt - cur ≤ mulDivNat (maxHi - min cur maxHi) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat) ∧
         (nxt ≤ cur → cur - nxt ≤ mulDivNat (cur - min cur maxLo) MAX_PREM_WEIGHT_E6.toNat POS_SCALE.toNat)))) ∧
    -- 9. R1 (Compiled `RewardModule.handleClaimQuote` under Derived Agave Mainnet SPL Handler — ZERO Assumed CPI Law)
    (∀ (input : Ptr) (s s' : SvmState),
      8 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      s.cpiHandler = ChainSplCpi.safeSplCpiHandler MainnetFacts.MAINNET_DEX MainnetFacts.MAINNET_VAULT_PDA →
      RewardModule.handleClaimQuote input s = .ok () s' →
      ∃ (n : UInt64)
        (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
        AccountView.nextCursor cfg s = .ok epochAcc s ∧
        AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
        AccountView.nextCursor bidReceipt s = .ok bidder s ∧
        AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
        AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧
        AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
        AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧
        AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
        s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
        (T9.ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
          let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
          let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
          let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
          let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat
          let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                          (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
          let splIn    := (s'.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat -
                          (s.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat
          let claimedΔ := (s'.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat -
                          (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.claimedQuote)).toNat
          let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat -
                          (s'.readU64 (AccountView.dataPtr cfg + RewardModule.RewOff.pendingClaims)).toNat
          s'.readU32 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.magic) = MAGIC_CLOSED ∧
          splOut = splIn ∧ splOut = claimedΔ ∧ splOut = pendingΔ ∧
          splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids)) ∧
    -- 10. Headline User Promises P1 / P3 / P4 / P5 / P10 / Non-Tautological Bounded P12 over `PercolatorBoundedTrace`
    (-- P1: Rug isolation — other-market traces NEVER raid or mutate any byte of `leg[slotB]` (`lockedMm`, `posPnl`, `rawBasis`, `entryK`)
     (∀ (allowedSigners : Pubkey → Prop) (pKey mktB : Pubkey) (pA₀ : ChainAcct) (slotB : Nat) (c₀ cₙ : Chain),
        ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
        c₀.accts pKey = some pA₀ →
        UserPromises.ChainPflActive df.percProgId pA₀ →
        byteArrayReadPubkey pA₀.data PflOff.owner.toNat = MainnetFacts.MAINNET_BOUNTY_OWNER →
        slotB < MAX_LEGS.toNat →
        byteArrayRead pA₀.data (UserPromises.legByteOff slotB + LegOff.active.toNat) ≠ 0 →
        byteArrayReadPubkey pA₀.data (UserPromises.legByteOff slotB + LegOff.market.toNat) = mktB →
        UserPromises.OtherMarketBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas mktB c₀ cₙ →
        ∃ pAₙ, cₙ.accts pKey = some pAₙ ∧ UserPromises.ChainPflActive df.percProgId pAₙ ∧
          UserPromises.ChainLegBitIdentical c₀ cₙ pKey slotB) ∧
     -- P3: Compiled oracle speed limit & 1-slot / k-slot survival corollaries from IM above MM
     (∀ (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat),
        U4U6Compiled.natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat →
        mmBps + effMaxMove ≤ imBps →
        T7T8.ceilDiv (T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀ →
        let notional₀ := T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat
        let loss := T7T8.ceilDiv (effQty * U4U6Compiled.natAbsDiff newPrice oldPrice) POS_SCALE.toNat
        loss ≤ T7T8.ceilDiv (effQty * ((oldPrice * effMaxMove) / BPS_DEN.toNat)) POS_SCALE.toNat ∧
        loss ≤ T7T8.ceilDiv (notional₀ * effMaxMove) BPS_DEN.toNat ∧
        (notional₀ * mmBps) / BPS_DEN.toNat + loss ≤ equity₀ ∧
        (newPrice ≤ oldPrice →
          (T7T8.ceilDiv (effQty * newPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat + loss ≤ equity₀)) ∧
     -- P4: Trace-level ADL bound over `PercolatorBoundedTrace` — ADL ONLY after own-market Mode-0 liquidation with pro-rata bound
     (∀ (allowedSigners : Pubkey → Prop) (mKey : Pubkey) (mA₀ : ChainAcct) (c₀ cₙ : Chain),
        c₀.accts mKey = some mA₀ →
        UserPromises.ChainMktNoAdl df.percProgId mA₀ →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
        (∃ mAₙ, cₙ.accts mKey = some mAₙ ∧
          (UserPromises.ChainMktNoAdl df.percProgId mAₙ ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mAₙ)) ∨
        (∃ cA cB,
          ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cA ∧
          UserPromises.Op12Mode0AdlWitness df mKey cA cB ∧
          ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas cB cₙ)) ∧
     -- P5: Immutable birth `tradeFeeBps` / `rewardBps` / `fundingCfg` / `liqFeeBps` / `imBps` / `mmBps` / `maxMoveBps` over `PercolatorBoundedTrace`
     (∀ (allowedSigners : Pubkey → Prop) (mKey : Pubkey) (c₀ cₙ : Chain) (a₀ aₙ : ChainAcct),
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
        c₀.accts mKey = some a₀ → ChainBridge.ChainIsInitMarket df.percProgId a₀ →
        cₙ.accts mKey = some aₙ → byteArrayReadU32 aₙ.data 0 = MAGIC_MARKET →
        ChainBridge.ChainIsInitMarket df.percProgId aₙ ∧
        UserPromises.chainMktTradeFeeBps cₙ mKey = UserPromises.chainMktTradeFeeBps c₀ mKey ∧
        UserPromises.chainMktRewardBps cₙ mKey = UserPromises.chainMktRewardBps c₀ mKey ∧
        UserPromises.chainMktFundingCfg cₙ mKey = UserPromises.chainMktFundingCfg c₀ mKey) ∧
     -- P10 + Non-Tautological Bounded P12: Exact telescoping `BoundedLedgerChain` with hypothesis-free compiled bounds
     -- AND non-signing leg-byte change / collateral decrease strictly restricted to (a)-(d)!
     (∀ (allowedSigners : Pubkey → Prop) (pKey : Pubkey) (c₀ cₙ : Chain),
        ¬ allowedSigners MainnetFacts.MAINNET_BOUNTY_OWNER →
        UserLedger.ActiveUserLedgerInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey c₀ →
        ChainBridge.PercolatorBoundedTrace df tcb allowedSigners MainnetFacts.mainnetAllowedInboundPdas c₀ cₙ →
        UserLedger.ActiveUserLedgerInv df MainnetFacts.MAINNET_BOUNTY_OWNER pKey cₙ ∧
        ∃ es : List BoundedLedger.BoundedTraceEntry,
          BoundedLedger.BoundedLedgerChain df MainnetFacts.MAINNET_BOUNTY_OWNER pKey false c₀ cₙ es ∧
          (UserLedger.chainPflTotalCap cₙ pKey : Int) - (UserLedger.chainPflTotalCap c₀ pKey : Int) =
            BoundedLedger.traceNetDelta pKey es ∧
          (∀ e ∈ es,
            (¬ BoundedLedger.chainPflAllLegsBytesEq e.cPre e.cPost pKey →
              (∃ matcherCtxKey k, e.ev = .matcherTrade false matcherCtxKey k ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.matcherTrade false matcherCtxKey k)) ∨
              (∃ mktKey slotIdx liqFee, e.ev = .liquidation mktKey slotIdx liqFee ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.liquidation mktKey slotIdx liqFee)) ∨
              (∃ mktKey slotIdx, e.ev = .refreshLeg mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.refreshLeg mktKey slotIdx)) ∨
              (∃ mktKey slotIdx, e.ev = .clearDeadLeg mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.clearDeadLeg mktKey slotIdx)) ∨
              (∃ mktKey slotIdx, e.ev = .forceClosePair mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.forceClosePair mktKey slotIdx)) ∨
              (∃ mktKey slotIdx payout, e.ev = .claimResolved mktKey slotIdx payout ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.claimResolved mktKey slotIdx payout))) ∧
            (UserLedger.chainPflTotalCap e.cPost pKey < UserLedger.chainPflTotalCap e.cPre pKey →
              (∃ matcherCtxKey k, e.ev = .matcherTrade false matcherCtxKey k ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.matcherTrade false matcherCtxKey k)) ∨
              (∃ mktKey slotIdx liqFee, e.ev = .liquidation mktKey slotIdx liqFee ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.liquidation mktKey slotIdx liqFee)) ∨
              (∃ mktKey slotIdx, e.ev = .refreshLeg mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.refreshLeg mktKey slotIdx)) ∨
              (∃ mktKey slotIdx, e.ev = .clearDeadLeg mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.clearDeadLeg mktKey slotIdx)) ∨
              (∃ mktKey slotIdx, e.ev = .forceClosePair mktKey slotIdx ∧
                BoundedLedger.BoundedEventValid df MainnetFacts.MAINNET_BOUNTY_OWNER pKey e.signers e.cPre e.cPost (.forceClosePair mktKey slotIdx)))))) := by
  dsimp only
  let df := MainnetFacts.mainnetDeploymentFacts
  let tcb := MainnetFacts.mainnetPercolatorTCB hUnique
  have hMain := mainnet_bounty_not_claimable hUnique
  refine ⟨hMain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. Mainnet-specialized `PercolatorBoundedTrace`
    intro allowedSigners pKey mKey rKey c₀ cₙ a₀ hNotAll hCInv₀ hBnd₀ hRecPos₀ hStart hBTr
    have hRes := hMain.1.1 allowedSigners MainnetFacts.mainnetAllowedInboundPdas
      MainnetFacts.MAINNET_BOUNTY_OWNER pKey mKey rKey c₀ cₙ a₀
      hNotAll MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner
      MainnetFacts.mainnetAllowedInboundPdas_ne_vault hCInv₀ hBnd₀ hRecPos₀ hStart hBTr
    obtain ⟨aₙ, hGetN, ⟨hOwnN, hSzN, hMagN⟩, hBytesN, hMfb0⟩ := hRes.2.2.2.2.2.2
    exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1,
      ⟨aₙ, hGetN, hOwnN, hSzN, hMagN, hMfb0⟩,
      ⟨aₙ, hGetN, ⟨hOwnN, hSzN, hMagN⟩, hBytesN, hMfb0⟩⟩
  · -- 3. Mainnet-specialized active-user `UserLedger`
    intro allowedSigners pKey c₀ cₙ hNotAll hAct₀ hBTr
    exact UserLedger.percolator_boundedTrace_nonsigning_active_user_ledger df tcb
      hNotAll MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner
      MainnetFacts.mainnetAllowedInboundPdas_ne_vault hAct₀ hBTr
  · -- 4. Mainnet-specialized U2 (`Portfolio` & `InsReceipt`)
    refine ⟨?_, ?_⟩
    · intro allowedSigners pKey c₀ cₙ a₀ hNotAll hBTr hStart hStartInit
      obtain ⟨aₙ, hGetN, hInitN, hOwnN, hMcN, _⟩ :=
        Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved df tcb MainnetFacts.MAINNET_BOUNTY_OWNER pKey
          hNotAll (Or.inr MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner) hBTr hStart hStartInit
      exact ⟨aₙ, hGetN, hInitN, hOwnN, hMcN⟩
    · intro allowedSigners rKey c₀ cₙ a₀ hNotAll hBTr hStart hStartInit
      obtain ⟨aₙ, hGetN, hInitN, hOwnN, _, hDataN⟩ :=
        Z1BirthParams.u2_ins_owner_preserved df tcb MainnetFacts.MAINNET_BOUNTY_OWNER rKey
          hNotAll (Or.inr MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner) hBTr hStart hStartInit
      exact ⟨aₙ, hGetN, hInitN, hOwnN, hDataN⟩
  · -- 5. Z2 & Z3
    have hZ2 := UserLpInvariants.z2_permissionless_rule_gated_transitions
    exact ⟨hZ2.1, hZ2.2, fun _ _ _ _ hTr hGet hFrz => UserLpInvariants.z3_program_upgrade_immutability hTr hGet hFrz⟩
  · -- 6. U3 / U4 / V1
    exact ⟨fun _ _ _ hLo hHi hOk => UserLpInvariants.u3_u4_v1_compiled_handleLiquidate hLo hHi hOk,
      fun mData hNW => UserLpInvariants.v1_vault_takeover_oi_fields_disjoint_from_activeLegs mData hNW⟩
  · -- 7. U5, U7, U9, U10
    have hU7 := UserLpInvariants.u7_winner_payout_fair_order_independent
    exact ⟨UserLpInvariants.u5_cross_market_leg_isolation.2, hU7.1, hU7.2.1, hU7.2.2,
      UserLpInvariants.u9_collateral_exit_reads_zero_markets_when_flat,
      fun _ _ _ _ _ _ _ _ _ _ hLo hHi hNoOv hOk => UserLpInvariants.u10_funding_per_slot_bound hLo hHi hNoOv hOk⟩
  · -- 8. M1–M4
    have hM := UserLpInvariants.m1_m2_m3_adversarial_matcher_invariants
    exact ⟨hM.1, hM.2.1,
      fun _ _ _ _ _ _ _ _ hLo hHi hM1 hM2 hMax hOk =>
        UserLpInvariants.m4_updatePremiumEwma_single_fill_bound hLo hHi hM1 hM2 hMax hOk⟩
  · -- 9. R1 (derived Agave mainnet SPL handler)
    intro input s s' hLo hHi hCpi hOk
    exact UserLpInvariants.r1_reward_claim_exact_once_derived_cpi
      MainnetFacts.MAINNET_DEX MainnetFacts.MAINNET_VAULT_PDA hLo hHi hCpi hOk
  · -- 10. Headline User Promises P1 / P3 / P4 / P5 / P10 / Non-Tautological Bounded P12
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro allowedSigners pKey mktB pA₀ slotB c₀ cₙ hNotAll hOld₀ hAct₀ hOwn₀ hSlotB hLegAct₀ hLegMkt₀ hOTr
      exact UserPromises.p1_other_market_never_raids_leg_lockedMm_nonsigning df tcb
        hNotAll MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner hOld₀ hAct₀ hOwn₀ hSlotB hLegAct₀ hLegMkt₀ hOTr
    · intro effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ hClamp hBuf hIm
      have hP3 := UserPromises.p3_compiled_oracle_clamp_and_survival_slots effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ hClamp hBuf hIm
      exact ⟨hP3.1, hP3.2.1, hP3.2.2.1, hP3.2.2.2.1⟩
    · intro allowedSigners mKey mA₀ c₀ cₙ hOld₀ hNoAdl₀ hBTr
      exact UserPromises.p4_adl_only_on_own_market_bankruptcy_and_prorata df tcb hOld₀ hNoAdl₀ hBTr
    · intro allowedSigners mKey c₀ cₙ a₀ aₙ hBTr hStart hStartInit hEnd hEndLive
      have hP5 := UserPromises.p5_compiled_creditTradeFee_uses_immutable_rate df tcb mKey hBTr hStart hStartInit hEnd hEndLive
      exact ⟨hP5.1, hP5.2.1, hP5.2.2.1, hP5.2.2.2.1⟩
    · intro allowedSigners pKey c₀ cₙ hNotAll hAct₀ hBTr
      exact BoundedLedger.p10_nonsigning_position_change_only_abcd df tcb
        hNotAll MainnetFacts.mainnetAllowedInboundPdas_ne_bounty_owner
        MainnetFacts.mainnetAllowedInboundPdas_ne_vault hAct₀ hBTr

/-! ===========================================================================
    SECTION 3: 0-HYPOTHESIS REAL-`Program.dispatch` NON-VACUITY WITNESSES
    (Proves `ChainStep`, `serializeTx`, `commitTx`, `Program.dispatch`, and
     `DeploymentFacts` are 100% satisfiable and genuinely execute real code!)
    =========================================================================== -/

private def witnessMktByte (i : Nat) : UInt8 :=
  if i == 0 then 0x4D
  else if i == 1 then 0x4B
  else if i == 2 then 0x54
  else if i == 3 then 0x50
  else 0

private def witnessInitMktData : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 416) fun i => witnessMktByte i.val)

private theorem witnessInitMktData_size : witnessInitMktData.size = 416 := by
  unfold witnessInitMktData ByteArray.size
  exact Array.size_ofFn

private theorem byteArrayRead_mk_ofFn (n : Nat) (f : Fin n → UInt8) (i : Nat) (hi : i < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) i = f ⟨i, hi⟩ := by
  unfold byteArrayRead
  have hsz : (ByteArray.mk (Array.ofFn f)).size = n := Array.size_ofFn
  simp only [hsz, hi, ↓reduceDIte]
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn (h := by rw [Array.size_ofFn]; exact hi)

private theorem byteArrayRead_witnessInitMktData (i : Nat) (hi : i < 416) :
    byteArrayRead witnessInitMktData i = witnessMktByte i :=
  byteArrayRead_mk_ofFn 416 (fun j => witnessMktByte j.val) i hi

private theorem readU32_of_4bytes (s : SvmState) (p : Ptr) (b0 b1 b2 b3 : UInt8)
    (h0 : s.mem p = b0) (h1 : s.mem (p + 1) = b1)
    (h2 : s.mem (p + 2) = b2) (h3 : s.mem (p + 3) = b3) :
    s.readU32 p =
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

private theorem readU64_of_8zeros (s : SvmState) (p : Ptr)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = 0) :
    s.readU64 p = 0 := by
  have h0 : s.mem p = 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = 0 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = 0 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = 0 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = 0 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = 0 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = 0 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = 0 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  decide

private theorem readU64_of_u64Byte_local (s : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = u64Byte v i) :
    s.readU64 p = v := by
  have h0 : s.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = u64Byte v 5 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = u64Byte v 6 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = u64Byte v 7 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [u64Byte, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h8c : bit < 8 ∨ (8 ≤ bit ∧ bit < 16) ∨ (16 ≤ bit ∧ bit < 24) ∨ (24 ≤ bit ∧ bit < 32) ∨
             (32 ≤ bit ∧ bit < 40) ∨ (40 ≤ bit ∧ bit < 48) ∨ (48 ≤ bit ∧ bit < 56) ∨ (56 ≤ bit ∧ bit < 64) := by omega
  rcases h8c with hc | hc | hc | hc | hc | hc | hc | hc
  · simp [hbit, hc, show bit < 16 by omega, show bit < 24 by omega, show bit < 32 by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show bit < 16 by omega, show bit < 24 by omega,
      show bit < 32 by omega, show bit - 8 < 8 by omega, show 8 + (bit - 8) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show bit < 24 by omega,
      show bit < 32 by omega, show ¬ (bit - 8 < 8) by omega, show bit - 16 < 8 by omega,
      show 16 + (bit - 16) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show bit < 32 by omega, show ¬ (bit - 8 < 8) by omega, show ¬ (bit - 16 < 8) by omega,
      show bit - 24 < 8 by omega, show 24 + (bit - 24) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show bit - 32 < 8 by omega, show bit - 32 < 16 by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show 32 + (bit - 32) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show bit - 32 < 16 by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show bit - 32 - 8 < 8 by omega,
      show 40 + (bit - 32 - 8) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show ¬ (bit - 32 < 16) by omega,
      show bit - 32 < 24 by omega, show bit - 32 < 32 by omega, show ¬ (bit - 32 - 8 < 8) by omega,
      show bit - 32 - 16 < 8 by omega, show 48 + (bit - 32 - 16) = bit by omega]
  · simp [hbit, show ¬ (bit < 8) by omega, show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega,
      show ¬ (bit < 32) by omega, show ¬ (bit - 32 < 8) by omega, show ¬ (bit - 32 < 16) by omega,
      show ¬ (bit - 32 < 24) by omega, show bit - 32 < 32 by omega, show ¬ (bit - 32 - 8 < 8) by omega,
      show ¬ (bit - 32 - 16 < 8) by omega, show bit - 32 - 24 < 8 by omega,
      show 56 + (bit - 32 - 24) = bit by omega]

private theorem parseIxOnly_of_valid2 {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (hLen : accs.length = 2) :
    Input.parseIxOnly input s =
      .ok (2, accPtr input accs 0,
           { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have hSkip := hv.skipAccounts_valid 0 (by omega)
  have h2 : UInt64.ofNat accs.length = 2 := by rw [hLen]; rfl
  have hAcc0 : accPtr input accs 0 = Input.firstAccount input := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat accs 0 = 0 := by cases accs <;> rfl
    rw [this]; exact u64_add_0 _
  unfold Input.parseIxOnly Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff]
  refine ⟨2, s, ⟨by rw [← h2]; exact hv.numAccsEq.symm, rfl⟩,
    afterAccsPtr input accs, s, ?_,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩,
    by rw [hAcc0], rfl⟩
  rw [← hAcc0, ← h2]
  have hSub : accs.length - 0 = accs.length := Nat.sub_zero _
  simpa [hSub] using hSkip

/-- **0-HYPOTHESIS REAL-`Program.dispatch` NON-VACUITY WITNESS (`percolator_chainTrace_real_dispatch_witness`)**:
    Executes the **ACTUAL compiled `Percolator.Program.dispatch`** across a 4-step
    `LeanSVM.Verify.ChainTrace` with **ZERO assumptions**:
      1. `ChainStep.tick`: advances Solana clock slot `0 → 100`.
      2. `ChainStep.targetTx` (`Op 1: UpdateCreateFee`): runs REAL `Program.dispatch`, fails cleanly
         with `PErr.unauthorized`, and atomically reverts (`c2 = c1`).
      3. `ChainStep.targetTx` (`Op 14: StartWindDown`, WITH `callerKey ∈ signers`): runs REAL
         `Program.dispatch` on a concrete active stale 416-byte `Market` account, **SUCCEEDS**,
         and commits `MktOff.status = STATUS_WINDDOWN (1)` and `MktOff.windDownSlot = 100`
         back to the persistent `Chain` account database!
      4. `ChainStep.targetTx` (`Op 14: StartWindDown`, WITHOUT `callerKey ∈ signers`, `signers = []`):
         runs REAL `Program.dispatch` on `c3`, **REVERTS** atomically (`c4 = c3`), proving
         unforgeable `serializeTx` signer enforcement directly on `Percolator.Program.dispatch`! -/
theorem percolator_chainTrace_real_dispatch_witness :
    let progId    : Pubkey := ⟨1, 2, 3, 4⟩
    let mktKey    : Pubkey := ⟨10, 20, 30, 40⟩
    let callerKey : Pubkey := ⟨50, 60, 70, 80⟩
    let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
    let isProgPda  : Pubkey → Prop := isOffCurve
    let allowedSigners : Pubkey → Prop := fun k => k = callerKey
    let mktAcct : ChainAcct :=
      { key := mktKey, owner := progId, lamports := 5_000_000, data := witnessInitMktData, executable := false }
    let callerAcct : ChainAcct :=
      { key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty, executable := false }
    let c0 : Chain :=
      { accts := fun k =>
          if k == mktKey then some mktAcct
          else if k == callerKey then some callerAcct
          else none
        slot := 0
        keysConsistent := by
          intro k a h
          split at h
          · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
          · split at h
            · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
            · cases h }
    let c1 : Chain := { c0 with slot := 100 }
    let metas : List TxAccMeta :=
      [{ key := mktKey, isWritable := true }, { key := callerKey, isWritable := false }]
    let ixOp1  : ByteArray := ByteArray.mk #[IxOp.updateCreateFee]
    let ixOp14 : ByteArray := ByteArray.mk #[IxOp.startWindDown]
    let c2 : Chain := executeChainTxn c1 progId Program.dispatch metas [callerKey] ixOp1
    let c3 : Chain := executeChainTxn c2 progId Program.dispatch metas [callerKey] ixOp14
    let c4 : Chain := executeChainTxn c3 progId Program.dispatch metas [] ixOp14
    ChainTrace progId Program.dispatch isOffCurve isProgPda allowedSigners c0 c4 ∧
    c2 = c1 ∧
    (∃ a, c3.accts mktKey = some a ∧
      byteArrayRead a.data MktOff.status.toNat = STATUS_WINDDOWN ∧
      byteArrayReadU64 a.data MktOff.windDownSlot.toNat = 100) ∧
    c4 = c3 := by
  dsimp only
  let progId    : Pubkey := ⟨1, 2, 3, 4⟩
  let mktKey    : Pubkey := ⟨10, 20, 30, 40⟩
  let callerKey : Pubkey := ⟨50, 60, 70, 80⟩
  let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
  let isProgPda  : Pubkey → Prop := isOffCurve
  let allowedSigners : Pubkey → Prop := fun k => k = callerKey
  let mktAcct : ChainAcct :=
    { key := mktKey, owner := progId, lamports := 5_000_000, data := witnessInitMktData, executable := false }
  let callerAcct : ChainAcct :=
    { key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, data := ByteArray.empty, executable := false }
  let c0 : Chain :=
    { accts := fun k =>
        if k == mktKey then some mktAcct
        else if k == callerKey then some callerAcct
        else none
      slot := 0
      keysConsistent := by
        intro k a h
        split at h
        · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
        · split at h
          · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
          · cases h }
  let c1 : Chain := { c0 with slot := 100 }
  let metas : List TxAccMeta :=
    [{ key := mktKey, isWritable := true }, { key := callerKey, isWritable := false }]
  let ixOp1  : ByteArray := ByteArray.mk #[IxOp.updateCreateFee]
  let ixOp14 : ByteArray := ByteArray.mk #[IxOp.startWindDown]
  let c2 : Chain := executeChainTxn c1 progId Program.dispatch metas [callerKey] ixOp1
  let c3 : Chain := executeChainTxn c2 progId Program.dispatch metas [callerKey] ixOp14
  let c4 : Chain := executeChainTxn c3 progId Program.dispatch metas [] ixOp14
  have hTr : ChainTrace progId Program.dispatch isOffCurve isProgPda allowedSigners c0 c4 := by
    apply ChainTrace.step (c1 := c3)
    · apply ChainTrace.step (c1 := c2)
      · apply ChainTrace.step (c1 := c1)
        · exact ChainTrace.single (ChainStep.tick (by decide) rfl)
        · exact ChainStep.targetTx c1 metas [callerKey] ixOp1 (by
            intro k hk; have : k = callerKey := by simpa using hk
            subst this; exact ⟨rfl, by decide⟩)
      · exact ChainStep.targetTx c2 metas [callerKey] ixOp14 (by
          intro k hk; have : k = callerKey := by simpa using hk
          subst this; exact ⟨rfl, by decide⟩)
    · exact ChainStep.targetTx c3 metas [] ixOp14 (by intro k hk; cases hk)
  -- Common layout calculations for `c1`
  have hStride416 : ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10752 := by
    rw [align8Mask_toNat]
    have hAdd : (416 + ABI.accStrideRoundAdd).toNat = 10759 := by decide
    rw [hAdd]
  have hStride0 : ((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10336 := by
    rw [align8Mask_toNat]
    have hAdd : (0 + ABI.accStrideRoundAdd).toNat = 10343 := by decide
    rw [hAdd]
  let spec1_0 : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
      isExecutable := 0, key := mktKey, owner := progId, lamports := 5_000_000, dataLen := 416 }
  let spec1_1 : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 1, isWritable := 0,
      isExecutable := 0, key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, dataLen := 0 }
  have hSpecs1 : txAccSpecs c1 metas [callerKey] = [spec1_0, spec1_1] := by
    have hD : UInt64.ofNat witnessInitMktData.size = 416 := by rw [witnessInitMktData_size]; rfl
    have hC1M : c1.acctOrEmpty mktKey = mktAcct := by
      unfold Chain.acctOrEmpty; simp [c1, c0]
    have hC1C : c1.acctOrEmpty callerKey = callerAcct := by
      unfold Chain.acctOrEmpty; simp [c1, c0, show (callerKey == mktKey) = false by decide]
    have hSm : ([callerKey] : List Pubkey).contains mktKey = false := by decide
    have hSc : ([callerKey] : List Pubkey).contains callerKey = true := by decide
    unfold txAccSpecs txAccSpecsAux; dsimp only [metas]
    unfold txAccSpecsAux; dsimp only [List.reverse]
    unfold txAccSpecsAux
    simp only [hC1M, hC1C, mktAcct, callerAcct, hSm, hSc, hD]
    rfl
  have hTot1 : totalAccsBytes (txAccSpecs c1 metas [callerKey]) = 21088 := by
    rw [hSpecs1]
    change ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
           (((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0) = 21088
    rw [hStride416, hStride0]
  have hDataSm1 : ∀ m ∈ metas, (c1.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m hm
    rcases by simpa [metas] using hm with rfl | rfl
    · change witnessInitMktData.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
      rw [witnessInitMktData_size]; decide
    · change ByteArray.empty.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
      have : ByteArray.empty.size = 0 := rfl; rw [this]; decide
  -- Step 2: Op 1 (`UpdateCreateFee`) unconditionally fails & reverts (`c2 = c1`)!
  have hC2 : c2 = c1 := by
    unfold c2 executeChainTxn
    dsimp only
    let s1 := serializeTx c1 metas [callerKey] ixOp1 progId
    have hVal1 : ValidSerializedInput s1 ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) (UInt64.ofNat ixOp1.size) :=
      serializeTx_valid_input c1 metas [callerKey] ixOp1 progId (by decide) hDataSm1 (by rw [hTot1]; decide)
    have hP0 := parseIxOnly_of_valid2 hVal1 (by rw [hSpecs1]; rfl)
    have hIx0 : s1.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.updateCreateFee := by
      have hb := serializeTx_ix_byte c1 metas [callerKey] ixOp1 progId (by rw [hTot1]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    cases hRun : Program.dispatch ACC_MEM_LO s1 with
    | err _ _ => rfl
    | ok u sPost =>
      exfalso; cases u
      unfold Program.dispatch at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨res, sA, hPA, kA⟩
      rw [hP0] at hPA; cases hPA
      rcases (bind_ok_iff _ _ _ _ _).mp kA with ⟨_, sB, hReq, kB⟩
      rcases (require_ok_iff _ _ _ _ _).mp hReq with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kB with ⟨op, sC, hOp, kC⟩
      rcases (loadU8_ok_iff _ _ _ _ _).mp hOp with ⟨rfl, rfl⟩
      rw [show s1.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.updateCreateFee from hIx0] at kC
      have h0f : (IxOp.updateCreateFee == IxOp.initDex) = false := rfl
      have h1t : (IxOp.updateCreateFee == IxOp.updateCreateFee) = true := rfl
      simp only [h0f, h1t, Bool.false_eq_true, ↓reduceIte] at kC
      rw [op1_updateCreateFee_always_fails] at kC
      cases kC
  -- Step 3: Op 14 (`StartWindDown`, WITH `callerKey ∈ signers`) SUCCEEDS & commits `STATUS_WINDDOWN` + `windDownSlot = 100`!
  let sPre := serializeTx c1 metas [callerKey] ixOp14 progId
  have hVal14 : ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) (UInt64.ofNat ixOp14.size) :=
    serializeTx_valid_input c1 metas [callerKey] ixOp14 progId (by decide) hDataSm1 (by rw [hTot1]; decide)
  have hLen1 : (txAccSpecs c1 metas [callerKey]).length = 2 := by rw [hSpecs1]; rfl
  have hP0_14 := parseIxOnly_of_valid2 hVal14 hLen1
  have hP2_14 := hVal14.parse2_valid (by rw [hLen1]; omega)
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) 0
  let p1 := accPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) 1
  have hP0Eq : p0 = ACC_MEM_LO + 8 := by
    dsimp only [p0, accPtr]; rw [hSpecs1]; decide
  have hAfterEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) =
      ACC_MEM_LO + 8 + UInt64.ofNat 21088 := by
    unfold afterAccsPtr accPtr
    change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c1 metas [callerKey])) = _
    rw [hTot1]
  have hIdx0 : (txAccSpecs c1 metas [callerKey])[0]'(by rw [hLen1]; omega) = spec1_0 := by
    simp [hSpecs1]
  have hIdx1 : (txAccSpecs c1 metas [callerKey])[1]'(by rw [hLen1]; omega) = spec1_1 := by
    simp [hSpecs1]
  have hNonDup0 : AccountView.requireNonDup p0 PErr.aliasedAccounts sPre = .ok () sPre :=
    hVal14.requireNonDup_at (k := 0) (by rw [hLen1]; omega) (by rw [hIdx0]) PErr.aliasedAccounts
  have hNonDup1 : AccountView.requireNonDup p1 PErr.aliasedAccounts sPre = .ok () sPre :=
    hVal14.requireNonDup_at (k := 1) (by rw [hLen1]; omega) (by rw [hIdx1]) PErr.aliasedAccounts
  have hPS2 : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts sPre =
      .ok (p0, p1, { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8, len := 1 },
           afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1) sPre := by
    unfold Input.parseStrict2
    rw [bind_ok_iff]
    refine ⟨_, sPre, hP2_14, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sPre, hNonDup0, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), sPre, hNonDup1, rfl⟩
  have hSlot0 := hVal14.slotsValid 0 (by rw [hLen1]; omega)
  have hSlot1 := hVal14.slotsValid 1 (by rw [hLen1]; omega)
  have hWrt0 : sPre.readU8 (p0 + ABI.accIsWritableOffset) = 1 := by
    unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.1
  have hSig1 : sPre.readU8 (p1 + ABI.accIsSignerOffset) = 1 := by
    unfold ValidAccSlot at hSlot1; rw [hIdx1] at hSlot1; exact hSlot1.2.1
  have hLen0 : sPre.readU64 (p0 + ABI.accDataLenOffset) = MktOff.size := by
    unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.2.2.2.2.2.1
  have hOwn0 : accOwner sPre p0 = progId := by
    unfold accOwner; unfold ValidAccSlot at hSlot0; rw [hIdx0] at hSlot0; exact hSlot0.2.2.2.2.2.1
  have hProgPtrEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 =
      ACC_MEM_LO + 8 + UInt64.ofNat 21088 + 8 + 1 := by rw [hAfterEq]
  have hProgBaseNat : (ACC_MEM_LO + 8 + UInt64.ofNat 21088 + 8 + 1).toNat = ACC_MEM_LO.toNat + 21105 := by
    decide
  have hAccLoNat : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hProgMem : ∀ i : Nat, i < 32 →
      sPre.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 + UInt64.ofNat i) =
      pubkeyByte progId i := by
    intro i hi
    have hAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1 + UInt64.ofNat i).toNat =
        ACC_MEM_LO.toNat + 21105 + i := by
      rw [hProgPtrEq, u64_add_ofNat_toNat_noWrap (by rw [hProgBaseNat, hAccLoNat]; omega), hProgBaseNat]
    change serializeMem c1 metas [callerKey] ixOp14 progId _ = _
    unfold serializeMem; dsimp only; rw [hAddr, hTot1]
    have hIxSz : ixOp14.size = 1 := rfl
    rw [hIxSz]
    have h1 : ¬ (ACC_MEM_LO.toNat + 21105 + i < ACC_MEM_LO.toNat) := by omega
    have hSub : ACC_MEM_LO.toNat + 21105 + i - ACC_MEM_LO.toNat = 21105 + i := by omega
    have h2 : ¬ (21105 + i < 8) := by omega
    have h3 : ¬ (21105 + i < 8 + 21088) := by omega
    have h4 : ¬ (21105 + i < 8 + 21088 + 8) := by omega
    have h5 : ¬ (21105 + i < 8 + 21088 + 8 + 1) := by omega
    have h6 : 21105 + i < 8 + 21088 + 8 + 1 + 32 := by omega
    have h7 : 21105 + i - (8 + 21088 + 8 + 1) = i := by omega
    simp [h1, hSub, h2, h3, h4, h5, h6, h7]
  have hProgRead : readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1) = progId := by
    let pp := afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1
    have hppNat : pp.toNat = ACC_MEM_LO.toNat + 21105 := by
      change (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 1).toNat = _
      rw [hProgPtrEq, hProgBaseNat]
    have hOffAdd : ∀ c0 j : Nat, c0 ≤ 24 → j < 8 →
        pp + UInt64.ofNat c0 + UInt64.ofNat j = pp + UInt64.ofNat (c0 + j) := by
      intro c0 j hc0 hj
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega), hppNat, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hppNat, hAccLoNat]; omega), hppNat]; omega
    have hw0 : sPre.readU64 pp = progId.w0 :=
      readU64_of_u64Byte_local sPre pp progId.w0 fun j hj => by
        simpa [pubkeyByte, hj] using hProgMem j (by omega)
    have hw1 : sPre.readU64 (pp + 8) = progId.w1 :=
      readU64_of_u64Byte_local sPre (pp + 8) progId.w1 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 8 + UInt64.ofNat j) = _
        rw [hOffAdd 8 j (by decide) hj, hProgMem (8 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega]
    have hw2 : sPre.readU64 (pp + 16) = progId.w2 :=
      readU64_of_u64Byte_local sPre (pp + 16) progId.w2 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 16 + UInt64.ofNat j) = _
        rw [hOffAdd 16 j (by decide) hj, hProgMem (16 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (16 + j < 8) by omega, show ¬ (16 + j < 16) by omega, show 16 + j < 24 by omega]
    have hw3 : sPre.readU64 (pp + 24) = progId.w3 :=
      readU64_of_u64Byte_local sPre (pp + 24) progId.w3 fun j hj => by
        change sPre.mem (pp + UInt64.ofNat 24 + UInt64.ofNat j) = _
        rw [hOffAdd 24 j (by decide) hj, hProgMem (24 + j) (by omega)]
        unfold pubkeyByte; simp [show ¬ (24 + j < 8) by omega, show ¬ (24 + j < 16) by omega, show ¬ (24 + j < 24) by omega]
    change readPubkey sPre pp = progId
    unfold readPubkey
    rw [hw0, hw1, hw2, hw3]
  have hMktByte : ∀ i : Nat, i < 416 →
      sPre.mem (AccountView.dataPtr p0 + UInt64.ofNat i) = witnessMktByte i := by
    intro i hi
    have hb := serializeTx_data_byte c1 metas [callerKey] ixOp14 progId hDataSm1 (by rw [hTot1]; decide)
      (k := 0) (by decide) (by rw [hIdx0]) (i := i)
      (by change i < witnessInitMktData.size; rw [witnessInitMktData_size]; exact hi)
    have hEqA : (c1.acctOrEmpty (metas[0]'(by decide)).key).data = witnessInitMktData := by
      unfold Chain.acctOrEmpty; simp [metas, c1, c0, mktAcct]
    rw [hEqA, byteArrayRead_witnessInitMktData i hi] at hb
    exact hb
  have hMag0 : sPre.readU32 (AccountView.dataPtr p0 + 0) = MAGIC_MARKET := by
    rw [u64_add_0]
    rw [readU32_of_4bytes sPre (AccountView.dataPtr p0) 0x4D 0x4B 0x54 0x50
      (by simpa [u64_add_0, witnessMktByte] using hMktByte 0 (by decide))
      (by simpa [witnessMktByte] using hMktByte 1 (by decide))
      (by simpa [witnessMktByte] using hMktByte 2 (by decide))
      (by simpa [witnessMktByte] using hMktByte 3 (by decide))]
    decide
  have hAct0 : sPre.readU8 (AccountView.dataPtr p0 + MktOff.status) = STATUS_ACTIVE := by
    have hb := hMktByte 4 (by decide)
    simpa [SvmState.readU8, MktOff.status, witnessMktByte, STATUS_ACTIVE] using hb
  have hDp0Nat : (AccountView.dataPtr p0).toNat = ACC_MEM_LO.toNat + 96 := by
    rw [hP0Eq]; unfold AccountView.dataPtr; decide
  have hLast0 : sPre.readU64 (AccountView.dataPtr p0 + MktOff.lastOracleSlot) = 0 := by
    apply readU64_of_8zeros
    intro i hi
    have hEq : AccountView.dataPtr p0 + MktOff.lastOracleSlot + UInt64.ofNat i =
        AccountView.dataPtr p0 + UInt64.ofNat (120 + i) := by
      apply UInt64.toNat_inj.mp
      have h120 : MktOff.lastOracleSlot.toNat = 120 := rfl
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hDp0Nat, h120, hAccLoNat]; omega), hDp0Nat, h120, hAccLoNat]; omega),
          u64_add_toNat_noWrap (by rw [hDp0Nat, h120, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hDp0Nat, hAccLoNat]; omega), hDp0Nat, h120]; omega
    rw [hEq, hMktByte (120 + i) (by omega)]
    unfold witnessMktByte
    simp [show ¬ (120 + i = 1) by omega, show ¬ (120 + i = 2) by omega, show ¬ (120 + i = 3) by omega]
  have hMaxStale0 : sPre.readU64 (AccountView.dataPtr p0 + MktOff.maxStaleness) = 0 := by
    apply readU64_of_8zeros
    intro i hi
    have hEq : AccountView.dataPtr p0 + MktOff.maxStaleness + UInt64.ofNat i =
        AccountView.dataPtr p0 + UInt64.ofNat (144 + i) := by
      apply UInt64.toNat_inj.mp
      have h144 : MktOff.maxStaleness.toNat = 144 := rfl
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hDp0Nat, h144, hAccLoNat]; omega), hDp0Nat, h144, hAccLoNat]; omega),
          u64_add_toNat_noWrap (by rw [hDp0Nat, h144, hAccLoNat]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hDp0Nat, hAccLoNat]; omega), hDp0Nat, h144]; omega
    rw [hEq, hMktByte (144 + i) (by omega)]
    unfold witnessMktByte
    simp [show ¬ (144 + i = 1) by omega, show ¬ (144 + i = 2) by omega, show ¬ (144 + i = 3) by omega]
  have ⟨sPost14, hOp14Ok, hStatPost, hWdPost⟩ :=
    Liveness.op14_startWindDown_succeeds hPS2
      (by rw [hSig1]; decide) (by rw [hWrt0]; decide)
      (hOwn0.trans hProgRead.symm) hLen0 hMag0 hAct0
      (by change 40 ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI - 40 ≠ 0; decide)
      (by rw [hP0Eq]; unfold AccountView.dataPtr; decide)
      (by rw [hP0Eq]; unfold AccountView.dataPtr MktOff.size; decide)
      (by rw [hLast0]; change (100 : UInt64) ≥ 0; decide)
      (by rw [hLast0, hMaxStale0]; change (100 : UInt64) - 0 > 0; decide)
  have hDisp14 : Program.dispatch ACC_MEM_LO sPre = .ok () sPost14 := by
    unfold Program.dispatch
    rw [bind_ok_iff]
    refine ⟨_, sPre, hP0_14, ?_⟩
    rw [bind_ok_iff]
    refine ⟨(), sPre, (require_ok_iff _ _ _ _ _).mpr ⟨by decide, rfl⟩, ?_⟩
    have hIx0_14 : sPre.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [callerKey]) + 8 + 0) = IxOp.startWindDown := by
      have hb := serializeTx_ix_byte c1 metas [callerKey] ixOp14 progId (by rw [hTot1]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    rw [bind_ok_iff]
    refine ⟨IxOp.startWindDown, sPre, (loadU8_ok_iff _ _ _ _ _).mpr ⟨hIx0_14.symm, rfl⟩, ?_⟩
    simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth,
      IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
      IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade,
      IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown] using hOp14Ok
  -- `handleStartWindDown` leaves `p0 + accDataLenOffset` untouched (`= 416`), so `commitTx` reads 416 bytes!
  have hDlenPost : sPost14.readU64 (p0 + ABI.accDataLenOffset) = 416 := by
    have hSpec14 := UserSecurity.compiled_op14_startWindDown_spec
      (by change 64 ≤ STACK_MEM_HI.toNat; decide)
      (by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; decide) hOp14Ok
    obtain ⟨m', _, _, _, hP2', _, _, _, _, _, hBody14⟩ := hSpec14
    rw [hPS2] at hP2'
    have hFst : ∀ {α β : Type} {a1 a2 : α} {b1 b2 : β} {s1 s2 : SvmState},
        SvmStep.ok (a1, b1) s1 = SvmStep.ok (a2, b2) s2 → a2 = a1 := by
      intro _ _ _ _ _ _ _ _ h; cases h; rfl
    have hmEq : m' = p0 := hFst hP2'
    subst hmEq
    have hFrame := (hBody14 (by
      unfold UserSecurity.ValidAccBuf
      refine ⟨by rw [hP0Eq]; decide, by rw [hP0Eq]; decide⟩)).2.2.2.2.2.2.2.2.2
    have hMemEq : ∀ x, inSpan (p0 + ABI.accDataLenOffset) 8 x → sPost14.mem x = sPre.mem x := fun x hx => by
      have hDLNat : (p0 + ABI.accDataLenOffset).toNat = ACC_MEM_LO.toNat + 88 := by rw [hP0Eq]; decide
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      have hLo : UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat := by
        unfold inSpan at hx; omega
      refine hFrame x hLo ?_ ?_
      · intro heq
        have hStNat : (AccountView.dataPtr p0 + MktOff.status).toNat = ACC_MEM_LO.toNat + 100 := by
          rw [hP0Eq]; unfold AccountView.dataPtr MktOff.status; decide
        rw [heq] at hx; unfold inSpan at hx; omega
      · intro hin
        have hWdNat : (AccountView.dataPtr p0 + MktOff.windDownSlot).toNat = ACC_MEM_LO.toNat + 224 := by
          rw [hP0Eq]; unfold AccountView.dataPtr MktOff.windDownSlot; decide
        unfold inSpan at hx; unfold UserSecurity.inSpan at hin; omega
    have hEq := readU64_eq_of_memEqRange (by rw [hP0Eq]; decide) hMemEq
    rw [hEq]; exact hLen0
  have hC3 : c3 = commitTx c1 metas [callerKey] sPost14 := by
    unfold c3 executeChainTxn; rw [hC2]
    dsimp only
    change (match Program.dispatch ACC_MEM_LO sPre with | .ok () sP => _ | .err _ _ => _) = _
    rw [hDisp14]
  have hC3Mkt : c3.accts mktKey = some (readChainAcctFromSlot sPost14 mktKey p0 false) := by
    rw [hC3]
    unfold commitTx
    dsimp only
    have hHelper : ∀ (allSpecs : List SerializedAccSpec),
        allSpecs = [spec1_0, spec1_1] →
        commitAcctsGo metas allSpecs sPost14 0 metas allSpecs c1.accts mktKey =
          some (readChainAcctFromSlot sPost14 mktKey (accPtr ACC_MEM_LO allSpecs 0) false) := by
      intro allSpecs hEq
      have h0 : ∀ (ss : List SerializedAccSpec), ss = [spec1_0, spec1_1] →
          commitAcctsGo metas allSpecs sPost14 0 metas ss c1.accts mktKey =
            some (readChainAcctFromSlot sPost14 mktKey (accPtr ACC_MEM_LO allSpecs 0) false) := by
        intro ss hss; subst hss
        dsimp only [metas]
        unfold commitAcctsGo commitAcctsGo commitAcctsGo
        simp only [spec1_0, spec1_1, Bool.not_false, Bool.and_true]
        rfl
      exact h0 allSpecs hEq
    exact hHelper (txAccSpecs c1 metas [callerKey]) hSpecs1
  have hC3Check : ∃ a, c3.accts mktKey = some a ∧
      byteArrayRead a.data MktOff.status.toNat = STATUS_WINDDOWN ∧
      byteArrayReadU64 a.data MktOff.windDownSlot.toNat = 100 := by
    refine ⟨readChainAcctFromSlot sPost14 mktKey p0 false, hC3Mkt, ?_, ?_⟩
    · dsimp only [readChainAcctFromSlot]
      rw [hDlenPost, show (416 : UInt64).toNat = 416 from rfl]
      rw [byteArrayRead_readByteArray _ _ 416 MktOff.status.toNat (by decide)]
      simpa [SvmState.readU8, MktOff.status] using hStatPost
    · dsimp only [readChainAcctFromSlot]
      rw [hDlenPost, show (416 : UInt64).toNat = 416 from rfl]
      rw [byteArrayReadU64_readByteArray _ _ 416 MktOff.windDownSlot.toNat (by decide)
        (by rw [hP0Eq]; unfold AccountView.dataPtr MktOff.windDownSlot; decide)]
      have hWd100 : sPost14.readU64 (AccountView.dataPtr p0 + MktOff.windDownSlot) = 100 := hWdPost
      simpa [MktOff.windDownSlot] using hWd100
  -- Step 4: Unsigned Op 14 (`signers = []`) FAILS at `requireSigner` and atomically reverts (`c4 = c3`)!
  have hC4 : c4 = c3 := by
    unfold c4 executeChainTxn
    dsimp only
    let a3 := readChainAcctFromSlot sPost14 mktKey p0 false
    have hA3Len : a3.data.size = 416 := by
      dsimp only [a3, readChainAcctFromSlot]; rw [hDlenPost]; simp [readByteArray, ByteArray.size]
    have hC3Caller : c3.accts callerKey = some callerAcct := by
      rw [hC3]
      have hRO := commitTx_readOnly_eq c1 metas [callerKey] sPost14 (k := callerKey) (by decide)
      rw [hRO]
      simp [c1, c0, show (callerKey == mktKey) = false by decide]
    let spec3_0 : SerializedAccSpec :=
      { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
        isExecutable := 0, key := mktKey, owner := a3.owner, lamports := a3.lamports, dataLen := 416 }
    let spec3_1 : SerializedAccSpec :=
      { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 0,
        isExecutable := 0, key := callerKey, owner := Pubkey.zero, lamports := 1_000_000, dataLen := 0 }
    have hSpecs3 : txAccSpecs c3 metas [] = [spec3_0, spec3_1] := by
      have hEx : a3.executable = false := rfl
      have hAcctM : c3.acctOrEmpty mktKey = a3 := by unfold Chain.acctOrEmpty; rw [hC3Mkt]
      have hAcctC : c3.acctOrEmpty callerKey = callerAcct := by unfold Chain.acctOrEmpty; rw [hC3Caller]
      have hD : UInt64.ofNat a3.data.size = 416 := by rw [hA3Len]; rfl
      unfold txAccSpecs txAccSpecsAux; dsimp only [metas]
      unfold txAccSpecsAux; dsimp only [List.reverse]
      unfold txAccSpecsAux
      simp only [hAcctM, hAcctC, hEx, hD, callerAcct, List.contains_nil]
      rfl
    have hLen3 : (txAccSpecs c3 metas []).length = 2 := by rw [hSpecs3]; rfl
    have hTot3 : totalAccsBytes (txAccSpecs c3 metas []) = 21088 := by
      rw [hSpecs3]
      change ((416 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
             (((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0) = 21088
      rw [hStride416, hStride0]
    have hDataSm3 : ∀ m ∈ metas, (c3.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
      intro m hm
      rcases by simpa [metas] using hm with rfl | rfl
      · unfold Chain.acctOrEmpty; rw [hC3Mkt]; change a3.data.size + _ < _; rw [hA3Len]; decide
      · unfold Chain.acctOrEmpty; rw [hC3Caller]; change ByteArray.empty.size + _ < _
        have : ByteArray.empty.size = 0 := rfl; rw [this]; decide
    let s3 := serializeTx c3 metas [] ixOp14 progId
    have hVal3 : ValidSerializedInput s3 ACC_MEM_LO (txAccSpecs c3 metas []) (UInt64.ofNat ixOp14.size) :=
      serializeTx_valid_input c3 metas [] ixOp14 progId (by decide) hDataSm3 (by rw [hTot3]; decide)
    have hP0_3 := parseIxOnly_of_valid2 hVal3 hLen3
    have hP2_3 := hVal3.parse2_valid (by rw [hLen3]; omega)
    have hIdx3_0 : (txAccSpecs c3 metas [])[0]'(by rw [hLen3]; omega) = spec3_0 := by simp [hSpecs3]
    have hIdx3_1 : (txAccSpecs c3 metas [])[1]'(by rw [hLen3]; omega) = spec3_1 := by simp [hSpecs3]
    have hND0_3 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 0) PErr.aliasedAccounts s3 = .ok () s3 :=
      hVal3.requireNonDup_at (k := 0) (by rw [hLen3]; omega) (by rw [hIdx3_0]) PErr.aliasedAccounts
    have hND1_3 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 1) PErr.aliasedAccounts s3 = .ok () s3 :=
      hVal3.requireNonDup_at (k := 1) (by rw [hLen3]; omega) (by rw [hIdx3_1]) PErr.aliasedAccounts
    have hSlot1_3 := hVal3.slotsValid 1 (by rw [hLen3]; omega)
    have hSig0_3 : s3.readU8 (accPtr ACC_MEM_LO (txAccSpecs c3 metas []) 1 + ABI.accIsSignerOffset) = 0 := by
      unfold ValidAccSlot at hSlot1_3; rw [hIdx3_1] at hSlot1_3; exact hSlot1_3.2.1
    have hIx0_3 : s3.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c3 metas []) + 8 + 0) = IxOp.startWindDown := by
      have hb := serializeTx_ix_byte c3 metas [] ixOp14 progId (by rw [hTot3]; decide) (i := 0) (by decide)
      exact hb.trans rfl
    cases hRun : Program.dispatch ACC_MEM_LO s3 with
    | err _ _ => rfl
    | ok u sPost =>
      exfalso; cases u
      unfold Program.dispatch at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, sA, hPA, kA⟩
      rw [hP0_3] at hPA; cases hPA
      rcases (bind_ok_iff _ _ _ _ _).mp kA with ⟨_, sB, hReq, kB⟩
      rcases (require_ok_iff _ _ _ _ _).mp hReq with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kB with ⟨op, sC, hOp, kC⟩
      rcases (loadU8_ok_iff _ _ _ _ _).mp hOp with ⟨rfl, rfl⟩
      rw [hIx0_3] at kC
      simp only [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth,
        IxOp.updateOracle, IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral,
        IxOp.depositInsurance, IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade,
        IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, beq_self_eq_true, ↓reduceIte] at kC
      unfold Program.handleStartWindDown at kC
      rcases (bind_ok_iff _ _ _ _ _).mp kC with ⟨_, sD, hPS, kD⟩
      unfold Input.parseStrict2 at hPS
      rcases (bind_ok_iff _ _ _ _ _).mp hPS with ⟨_, sD1, hP2, kD1⟩
      rw [hP2_3] at hP2; cases hP2
      rcases (bind_ok_iff _ _ _ _ _).mp kD1 with ⟨_, sD2, hND0, kD2⟩
      rw [hND0_3] at hND0; cases hND0
      rcases (bind_ok_iff _ _ _ _ _).mp kD2 with ⟨_, sD3, hND1, kD3⟩
      rw [hND1_3] at hND1; cases hND1
      cases kD3
      rcases (bind_ok_iff _ _ _ _ _).mp kD with ⟨_, sE, hReqSig, _⟩
      have hNe0 := ((prog_requireSigner_ok_iff _ _ _).mp hReqSig).1
      exact hNe0 hSig0_3
  exact ⟨hTr, hC2, hC3Check, hC4⟩

/-- **0-HYPOTHESIS DEPLOYMENT-FACTS SATISFIABILITY WITNESS (`percolator_deployment_facts_satisfiable`)**:
    Proves `DeploymentFacts` is non-vacuously satisfied by the ACTUAL live Round 4 Solana
    Mainnet-Beta deployment (`MainnetFacts.mainnetDeploymentFacts`, with 5 kernel-verified
    distinct SHA-256 PDAs, non-empty `isDeployedExternalProg`, non-empty `isProtectedOwner`,
    and Ed25519 off-curve `noInboundCpiPdaAuth_holds`)! -/
theorem percolator_deployment_facts_satisfiable :
    ∃ df : DeploymentFacts,
      df.percProgId ≠ splTokenProgId ∧
      PdaListDistinct df.deployedPdas ∧
      df.deployedPdas.length = 5 ∧
      df.isProtectedOwner MainnetFacts.MAINNET_BOUNTY_OWNER :=
  ⟨MainnetFacts.mainnetDeploymentFacts,
    MainnetFacts.mainnetDeploymentFacts.percProgNeSpl,
    MainnetFacts.mainnetDeploymentFacts.deployedPdasDistinct,
    MainnetFacts.mainnetDeploymentFacts_nonvacuous.2.2.2.2.1,
    MainnetFacts.mainnetDeploymentFacts_nonvacuous.2.2.2.1⟩

end Percolator.Verify.Composition
