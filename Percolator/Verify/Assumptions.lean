/-
  Percolator.Verify.Assumptions
  Single auditable TCB & Deployment-Facts table for the `Percolator.Verify` formal verification suite
  (`/tmp/perc.md` §§A–C, `lean-svm-verification` skill).

  Every hypothesis outside pure Lean 4 kernel logic (`[propext, Classical.choice, Quot.sound]`)
  appears explicitly here with a one-line justification:
    1. **Cryptographic assumption**: strictly finite / fixed-target second-preimage uniqueness
       for the concrete deployed vault PDA (NEVER global `PdaInjective`, which is provably false
       by pigeonhole!), plus off-curve PDA separation (`vaultPdaOffCurve`).
    2. **Runtime semantics** (already modeled & proved in `LeanSVM.Verify`): Agave sBPF v1 input layout
       (`ValidSerializedInput`), atomic revert (`executeTxn`), CPI isolation
       (`sysInvokeSignedC_preserves_foreign_account_data`), canonical SPL Token v1 & System Program
       (`defaultCpiHandler_*_{ok,succeeds}`), and multi-tx world ownership/PDA non-debit (`WorldStep`).
    3. **Named Deployment Facts** (`DeploymentFacts`): checked against live mainnet state by script,
       NEVER assumed silently!
    4. **Declarative Struct-Field Layouts (`FieldSpan` / `StructLayout`)** for `Dex`, `Market`,
       `Portfolio`, `Leg`, and `InsReceipt`, verified pairwise disjoint in 1 line by `decide`.
    5. **Clean `Percolator.Program` Bridges to `LeanSVM.Verify.{Pure,Specs,Footprint}`** so every
       theorem in `T1`–`T9` uses `PureM`, `WritesWithin`, `ReadsWithin`, `Std.Do`/`mvcgen`, and
       `FieldSpan` with ZERO `maxHeartbeats` bumps and ZERO `bv_decide`.
-/
import LeanSVM.Verify
import Percolator.Layout
import Percolator.Program

namespace Percolator.Verify

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Std.Do

/-! ===========================================================================
    SECTION 1: SINGLE AUDITABLE TCB & NAMED DEPLOYMENT FACTS
    =========================================================================== -/

/-- **Cryptographic & Runtime TCB (`PercolatorTCB`)**:
    Strictly satisfiable, non-vacuous trust assumptions (ZERO global `PdaInjective`, which is
    provably false by pigeonhole on infinite `List UInt8` → `2^256` outputs and refuted in
    `LeanSVM.Verify.not_global_pda_injective`!):
    1. **Bounded fixed-target PDA second-preimage uniqueness** (`vaultPdaBoundedUnique`): uses
       `LeanSVM.Verify.PdaTargetSeedUnique` restricted to Solana's actual PDA seed limit
       (`seeds.length ≤ 512`) for the ONE concrete deployed `vaultPdaKey`.
    2. **Off-curve PDA separation** (`isOffCurve`, `vaultPdaIsOffCurve`): uses
       `LeanSVM.Verify.IsOffCurvePda` / `UserSignersOnCurve` (`offCurve_not_in_signers` requires
       ZERO cryptographic hash assumptions!).
    Every other runtime rule (account ownership, non-decreasing lamport credits, unforgeable
    per-tx `serializeTx` signers, CPI isolation via `sysInvokeSignedC_preserves_foreign_account_data`,
    canonical SPL Token v1 & System Program via `defaultCpiHandler_*`, derived PDA vault non-debit
    via `externalTx_pda_vault_non_debit`, input-buffer disjointness, atomic tx revert) is PROVED
    directly in `LeanSVM.Verify`! -/
structure PercolatorTCB (percProgId dexKey vaultPdaKey : Pubkey) (vaultBump : UInt8) where
  /-- Exact concrete PDA derivation equality for the deployed vault authority PDA. -/
  vaultPdaDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes percProgId) =
      pubkeyToBytes vaultPdaKey
  /-- Bounded fixed-target second-preimage uniqueness (`seeds.length ≤ 512`, Solana's actual
      ≤16 seeds × ≤32 bytes limit) for ONE concrete deployed `vaultPdaKey` target — NEVER
      global SHA-256 injectivity! -/
  vaultPdaBoundedUnique :
    PdaTargetSeedUnique vaultPdaKey (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump)
      (pubkeyToBytes percProgId)
  /-- Ed25519 off-curve predicate separating valid Solana PDAs from on-curve user signers. -/
  isOffCurve : IsOffCurvePda
  /-- The deployed `vaultPdaKey` is off the Ed25519 curve and therefore can NEVER appear in any
      valid on-curve transaction signer list (`offCurve_not_in_signers`). -/
  vaultPdaIsOffCurve : isOffCurve vaultPdaKey

/-- Derived 3-seed vault PDA uniqueness from `PercolatorTCB.vaultPdaBoundedUnique` via
    `LeanSVM.Verify.pda3_target_seed_unique` (37-byte seed list `≤ 512`). -/
theorem PercolatorTCB.vaultPdaTargetSeedUnique {percProgId dexKey vaultPdaKey : Pubkey}
    {vaultBump : UInt8} (tcb : PercolatorTCB percProgId dexKey vaultPdaKey vaultBump)
    (otherKey : Pubkey) (otherBump : UInt8)
    (hEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes percProgId) =
           pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes percProgId)) :
    otherKey = dexKey ∧ otherBump = vaultBump := by
  have hDer : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes percProgId) =
      pubkeyToBytes vaultPdaKey := hEq.trans tcb.vaultPdaDerived
  have ⟨_, hKey, hBump⟩ := pda3_target_seed_unique tcb.vaultPdaBoundedUnique hDer
  exact ⟨hKey, hBump⟩

/-- **Named Mainnet Deployment Facts (`DeploymentFacts`)**:
    Every deployment-specific fact is an EXPLICIT hypothesis checked against live on-chain
    mainnet accounts by script — NEVER hidden silently inside a proof! -/
structure DeploymentFacts where
  /-- Program ID of the deployed `percolator.so` binary (`!= splTokenProgId`). -/
  percProgId       : Pubkey
  percProgNeSpl    : percProgId ≠ splTokenProgId
  /-- Program ID of the deployed `oracle_adapter.so` binary (Op 3/4 unconditionally fail). -/
  oracleAdapterId  : Pubkey
  /-- Program ID of the deployed `oracle_amm_matcher.so` binary (Op 1/3 unconditionally fail). -/
  ammMatcherId     : Pubkey
  /-- Program ID of the deployed `percolator_vault.so` binary (zero-admin LP vault). -/
  vaultProgId      : Pubkey
  /-- Program ID of the deployed `reward_module.so` binary (sealed-bid fee auction). -/
  rewardModProgId  : Pubkey
  /-- Single trusted upgrade authority key (`A3Mu…`), explicitly OUTSIDE every theorem. -/
  upgradeAuthority : Pubkey
  /-- Deployed DEX account pubkey, SPL vault token account pubkey, and vault PDA authority. -/
  dexKey           : Pubkey
  vaultTokKey      : Pubkey
  vaultPdaKey      : Pubkey
  /-- Quote mint is classic SPL Token v1 USDC (`Tokenkeg...`, zero Token-2022 hooks/fees). -/
  quoteMintKey     : Pubkey
  /-- Immutable fee vault pinned at `InitDex`. -/
  feeVaultKey      : Pubkey
  /-- Finite list of deployed `(seeds, progId)` PDA derivations checked pairwise distinct
      by computation (`LeanSVM.Verify.PdaListDistinct`) — ZERO global `PdaInjective`! -/
  deployedPdas         : List (List UInt8 × List UInt8)
  deployedPdasDistinct : PdaListDistinct deployedPdas
  /-- Deployed external programs (matcher, reward module, vault, oracle adapter). -/
  isDeployedExternalProg : Pubkey → Prop
  /-- Protected on-chain user owner keys (Prizes 1–3). -/
  isProtectedOwner       : Pubkey → Prop
  /-- **Proof obligation (NOT a bare `Prop` data field!)**: no deployed external program can
      derive a valid Agave PDA (within Solana's ≤ 512-byte seed limit AND off the Ed25519 curve,
      `ConcreteIsOffCurvePda pk`) matching any protected owner key, ruling out inbound-CPI PDA
      signing authority over protected user records. -/
  noInboundCpiPdaAuth_holds :
    ∀ (extProg ownerKey pk : Pubkey) (seeds : List UInt8),
      isDeployedExternalProg extProg →
      isProtectedOwner ownerKey →
      seeds.length ≤ 512 →
      pdaDerive seeds (pubkeyToBytes extProg) = pubkeyToBytes pk →
      ConcreteIsOffCurvePda pk →
      pk ≠ ownerKey
  /-- Deployed `oracle_amm_matcher.so` ELF SHA-256 hex digest (verified on mainnet at `16c2140`). -/
  ammMatcherElfSha256  : String
  /-- **Proof obligation**: deployed `oracle_amm_matcher.so` matches the certified `217e27a`
      Issue #14 Finding 1 fail-closed build (`a1e48a5b...`). -/
  ammMatcherMatchesFix :
    ammMatcherElfSha256 = "a1e48a5bdc92563d36bd7312f4adabe5620b3341a70a3f753299fb6924a4c2f3"
  /-- Per-market birth-immutable `maxFrontBps` (`0` = insurance fronting disabled -> strict
      insurance monotonicity for Prizes 1 & 2; `> 0` = bounded by `T4.fronting_bounded`). -/
  maxFrontBps      : UInt64 → UInt16
  /-- On-chain upper bound on `maxFrontBps` across all deployed markets (`0` ⇒ fronting disabled). -/
  maxFrontBpsBound : UInt16
  /-- **Proof obligation**: every deployed market's `maxFrontBps` respects `maxFrontBpsBound`. -/
  maxFrontBps_le   : ∀ mid : UInt64, (maxFrontBps mid).toNat ≤ maxFrontBpsBound.toNat
  /-- On-chain deployed Pyth-V2 / AMM / core fee parameters (S3 any-taker staleness & T10). -/
  pythMaxFeedAgeSecs : Nat
  ammBaseSpreadBps   : Nat
  coreTradeFeeBps    : Nat
  ammBaseSpread_ge5  : 5 ≤ ammBaseSpreadBps
  coreTradeFee_ge2   : 2 ≤ coreTradeFeeBps
  /-- Named prize account pubkeys (Prizes 1–5 of `percolator-cli` bounty). -/
  prize1BtcInsKey  : Pubkey
  prize2EthInsKey  : Pubkey
  prize3LooseKey   : Pubkey
  prize4CrossKey   : Pubkey
  prize5AmmKey     : Pubkey

/-- **Bounty-5 Zero-Admin Deployment Theorem (Proved, NOT Assumed!)**:
    In the deployed `Percolator.Program`, admin opcodes `Op 1 (UpdateCreateFee)` and
    `Op 3 (UpdateMarketAuth)` unconditionally fail for EVERY input and EVERY state —
    zero admin key surface! -/
theorem op1_updateCreateFee_always_fails (input : Ptr) (s : SvmState) :
    Program.handleUpdateCreateFee input s = .err PErr.unauthorized s := rfl

theorem op3_updateMarketAuth_always_fails (input : Ptr) (s : SvmState) :
    Program.handleUpdateMarketAuth input s = .err PErr.unauthorized s := rfl

/-! ===========================================================================
    SECTION 2: DECLARATIVE STRUCT-FIELD LAYOUTS (`FieldSpan` / `StructLayout`)
    (One `by decide` per struct eliminates all manual intra-struct offset proofs!)
    =========================================================================== -/

/-- Exact pairwise-disjoint `FieldSpan` layout of `Dex` (`DexOff`, 208 bytes). -/
def dexFieldLayout : List FieldSpan :=
  [ ⟨DexOff.magic,           4⟩,
    ⟨DexOff.version,         1⟩,
    ⟨DexOff.vaultBump,       1⟩,
    ⟨DexOff.decimals,        1⟩,
    ⟨DexOff.allowFreeze,     1⟩,
    ⟨DexOff.unused32B,      32⟩,
    ⟨DexOff.quoteMint,      32⟩,
    ⟨DexOff.vaultPda,       32⟩,
    ⟨DexOff.feeVault,       32⟩,
    ⟨DexOff.nextMarketId,    8⟩,
    ⟨DexOff.nextPortfolioId, 8⟩,
    ⟨DexOff.createFee,       8⟩,
    ⟨DexOff.vaultBalance,    8⟩,
    ⟨DexOff.totalCapital,    8⟩,
    ⟨DexOff.totalInsurance,  8⟩,
    ⟨DexOff.totalResidual,   8⟩,
    ⟨DexOff.totalSurplus,    8⟩,
    ⟨DexOff.totalRewards,    8⟩ ]

theorem dexFieldLayout_disjoint : StructLayout.pairwiseDisjoint dexFieldLayout = true := by
  decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `Market` (`MktOff`, 416 bytes). -/
def mktFieldLayout : List FieldSpan :=
  [ ⟨MktOff.magic,           4⟩,
    ⟨MktOff.status,          1⟩,
    ⟨MktOff.deficitMode,     1⟩,
    ⟨MktOff.maxFrontBps,     2⟩,
    ⟨MktOff.marketId,        8⟩,
    ⟨MktOff.dex,            32⟩,
    ⟨MktOff.oracleAuth,     32⟩,
    ⟨MktOff.unused32B,      32⟩,
    ⟨MktOff.markPrice,       8⟩,
    ⟨MktOff.lastOracleSlot,  8⟩,
    ⟨MktOff.windDownSlot,    8⟩,
    ⟨MktOff.exitWindow,      8⟩,
    ⟨MktOff.maxStaleness,    8⟩,
    ⟨MktOff.lastRampSlot,    8⟩,
    ⟨MktOff.imBps,           8⟩,
    ⟨MktOff.mmBps,           8⟩,
    ⟨MktOff.liqFeeBps,       8⟩,
    ⟨MktOff.tradeFeeBps,     8⟩,
    ⟨MktOff.maxMoveBps,      8⟩,
    ⟨MktOff.maxInsDrawBps,   8⟩,
    ⟨MktOff.maxOi,           8⟩,
    ⟨MktOff.realizedPool,    8⟩,
    ⟨MktOff.insurance,       8⟩,
    ⟨MktOff.insFronted,      8⟩,
    ⟨MktOff.totalPosPnl,     8⟩,
    ⟨MktOff.totalInsShares,  8⟩,
    ⟨MktOff.oiLong,          8⟩,
    ⟨MktOff.oiShort,         8⟩,
    ⟨MktOff.rawBasisLong,    8⟩,
    ⟨MktOff.rawBasisShort,   8⟩,
    ⟨MktOff.adlLong,         8⟩,
    ⟨MktOff.adlShort,        8⟩,
    ⟨MktOff.kLong,           8⟩,
    ⟨MktOff.kShort,          8⟩,
    ⟨MktOff.resolvedNum,     8⟩,
    ⟨MktOff.resolvedDen,     8⟩,
    ⟨MktOff.activeLegs,      8⟩,
    ⟨MktOff.minMm,           8⟩,
    ⟨MktOff.rewardBps,       8⟩,
    ⟨MktOff.rewardAccrued,   8⟩,
    ⟨MktOff.rewardRecipient,32⟩,
    ⟨MktOff.fundingCfg,      8⟩,
    ⟨MktOff.premiumEwma,     8⟩ ]

theorem mktFieldLayout_disjoint : StructLayout.pairwiseDisjoint mktFieldLayout = true := by
  decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `Portfolio` header (`PflOff`, 144 bytes). -/
def pflHdrFieldLayout : List FieldSpan :=
  [ ⟨PflOff.magic,          4⟩,
    ⟨PflOff.legCount,       1⟩,
    ⟨PflOff.portfolioId,    8⟩,
    ⟨PflOff.totalLockedMm,  8⟩,
    ⟨PflOff.dex,           32⟩,
    ⟨PflOff.owner,         32⟩,
    ⟨PflOff.capital,        8⟩,
    ⟨PflOff.totalMm,        8⟩,
    ⟨PflOff.totalIm,        8⟩,
    ⟨PflOff.matcherCtx,    32⟩ ]

theorem pflHdrFieldLayout_disjoint : StructLayout.pairwiseDisjoint pflHdrFieldLayout = true := by
  decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `Leg` (`LegOff`, 104 bytes). -/
def legFieldLayout : List FieldSpan :=
  [ ⟨LegOff.active,          1⟩,
    ⟨LegOff.side,            1⟩,
    ⟨LegOff.bankruptMark,    1⟩,
    ⟨LegOff.postOracle,      1⟩,
    ⟨LegOff.marketId,        8⟩,
    ⟨LegOff.market,         32⟩,
    ⟨LegOff.rawBasis,        8⟩,
    ⟨LegOff.entryK,          8⟩,
    ⟨LegOff.posPnl,          8⟩,
    ⟨LegOff.cachedMm,        8⟩,
    ⟨LegOff.cachedIm,        8⟩,
    ⟨LegOff.lastRefreshSlot, 8⟩,
    ⟨LegOff.lockedMm,        8⟩ ]

theorem legFieldLayout_disjoint : StructLayout.pairwiseDisjoint legFieldLayout = true := by
  decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `InsReceipt` (`InsOff`, 88 bytes). -/
def insFieldLayout : List FieldSpan :=
  [ ⟨InsOff.magic,             4⟩,
    ⟨InsOff.lastDepositBucket, 4⟩,
    ⟨InsOff.marketId,          8⟩,
    ⟨InsOff.owner,            32⟩,
    ⟨InsOff.market,           32⟩,
    ⟨InsOff.shares,            8⟩ ]

theorem insFieldLayout_disjoint : StructLayout.pairwiseDisjoint insFieldLayout = true := by
  decide

/-! ===========================================================================
    SECTION 3: `Percolator.Program` PRIMITIVE BRIDGES TO `LeanSVM.Verify`
    (Connects `Program`'s local wrappers directly to `LeanSVM.Verify.{Pure,Specs,Footprint}`!)
    =========================================================================== -/

theorem prog_addU64At_ok_iff (base off delta : UInt64) (s s' : SvmState) :
    Program.addU64At base off delta s = .ok () s' ↔
      (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧
      s' = s.writeU64 (base + off) (s.readU64 (base + off) + delta) := by
  unfold Program.addU64At
  rw [bind_ok_iff]
  simp only [loadU64_ok_iff, bind_ok_iff, checkedAdd64_ok_iff, storeU64_ok_iff]
  constructor
  · rintro ⟨cur, s1, ⟨rfl, rfl⟩, r, s2, ⟨hno, rfl, _, rfl⟩, rfl⟩
    exact ⟨hno, rfl⟩
  · rintro ⟨hno, rfl⟩
    exact ⟨s.readU64 (base + off), s, ⟨rfl, rfl⟩, s.readU64 (base + off) + delta, s,
      ⟨hno, rfl, u64_add_toNat_noWrap hno, rfl⟩, rfl⟩

theorem prog_subU64At_ok_iff (base off delta : UInt64) (s s' : SvmState) :
    Program.subU64At base off delta s = .ok () s' ↔
      delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
      s' = s.writeU64 (base + off) (s.readU64 (base + off) - delta) := by
  unfold Program.subU64At
  rw [bind_ok_iff]
  simp only [loadU64_ok_iff, bind_ok_iff, checkedSub64_ok_iff, storeU64_ok_iff]
  constructor
  · rintro ⟨cur, s1, ⟨rfl, rfl⟩, r, s2, ⟨hle, rfl, _, rfl⟩, rfl⟩
    exact ⟨hle, rfl⟩
  · rintro ⟨hle, rfl⟩
    exact ⟨s.readU64 (base + off), s, ⟨rfl, rfl⟩, s.readU64 (base + off) - delta, s,
      ⟨hle, rfl, u64_sub_toNat_noWrap hle, rfl⟩, rfl⟩

theorem prog_requireNonDup_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireNonDup acc s = .ok () s' ↔
      s.readU8 acc = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup
  rw [bind_ok_iff]
  simp only [rawLoadU8_ok_iff, require_ok_iff, beq_iff_eq]
  constructor
  · rintro ⟨v, s1, ⟨rfl, rfl⟩, hreq, rfl⟩
    exact ⟨hreq, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩

theorem prog_requireSigner_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireSigner acc s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s' = s := by
  unfold Program.requireSigner AccountView.isSigner
  rw [bind_ok_iff]
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨b, s1, ⟨v, s0, ⟨rfl, rfl⟩, rfl, rfl⟩, hreq, rfl⟩
    exact ⟨bne_iff_ne.mp hreq, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr hne, rfl⟩

theorem prog_requireWritable_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireWritable acc s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s := by
  unfold Program.requireWritable AccountView.isWritable
  rw [bind_ok_iff]
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨b, s1, ⟨v, s0, ⟨rfl, rfl⟩, rfl, rfl⟩, hreq, rfl⟩
    exact ⟨bne_iff_ne.mp hreq, rfl⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr hne, rfl⟩

theorem prog_requireKeyEq_ok_iff (a b err : UInt64) (s s' : SvmState) :
    Program.requireKeyEq a b err s = .ok () s' ↔
      readPubkey s a = readPubkey s b ∧ s' = s := by
  unfold Program.requireKeyEq
  rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨eq, s1, ⟨rfl, rfl⟩, h, rfl⟩
    exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

theorem prog_requireKeyNe_ok_iff (a b err : UInt64) (s s' : SvmState) :
    Program.requireKeyNe a b err s = .ok () s' ↔
      readPubkey s a ≠ readPubkey s b ∧ s' = s := by
  unfold Program.requireKeyNe
  rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨eq, s1, ⟨rfl, rfl⟩, h, rfl⟩
    exact ⟨decide_eq_false_iff_not.mp h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_false_iff_not.mpr h, rfl⟩

theorem prog_checkOwnedMagic_ok_iff (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32)
    (s s' : SvmState) :
    Program.checkOwnedMagic acc progId exactLen magic s = .ok () s' ↔
      accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc + 0) = magic ∧
      s' = s := by
  unfold Program.checkOwnedMagic AccountView.dataLen
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, _, h1, k1⟩
    rw [prog_requireKeyEq_ok_iff] at h1; rcases h1 with ⟨hOwn, rfl⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq] at k1
    rcases k1 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩
    exact ⟨hOwn, hLen, hMag, rfl⟩
  · rintro ⟨hOwn, hLen, hMag, rfl⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hOwn, rfl⟩, ?_⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq]
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩

theorem prog_checkTokenProg_ok_iff (tokProg : AccountView) (s s' : SvmState) :
    Program.checkTokenProg tokProg s = .ok () s' ↔
      accKey s tokProg = splTokenProgId ∧ s' = s := by
  unfold Program.checkTokenProg accKey readPubkey splTokenProgId
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨heq0, rfl⟩,
            _, _, ⟨rfl, rfl⟩, _, _, ⟨heq1, rfl⟩,
            _, _, ⟨rfl, rfl⟩, _, _, ⟨heq2, rfl⟩,
            _, _, ⟨rfl, rfl⟩, heq3, rfl⟩
    rw [u64_add_0] at heq0
    refine ⟨?_, rfl⟩
    have e0 : SPL_TOK_W0 = CPI.TOKEN_PROG_W0 := rfl
    have e1 : SPL_TOK_W1 = CPI.TOKEN_PROG_W1 := rfl
    have e2 : SPL_TOK_W2 = CPI.TOKEN_PROG_W2 := rfl
    have e3 : SPL_TOK_W3 = CPI.TOKEN_PROG_W3 := rfl
    rw [heq0, heq1, heq2, heq3, e0, e1, e2, e3]
  · rintro ⟨hEq, rfl⟩
    injection hEq with h0 h1 h2 h3
    have e0 : CPI.TOKEN_PROG_W0 = SPL_TOK_W0 := rfl
    have e1 : CPI.TOKEN_PROG_W1 = SPL_TOK_W1 := rfl
    have e2 : CPI.TOKEN_PROG_W2 = SPL_TOK_W2 := rfl
    have e3 : CPI.TOKEN_PROG_W3 = SPL_TOK_W3 := rfl
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [u64_add_0, h0, e0], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h1, e1], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h2, e2], rfl⟩,
      _, _, ⟨rfl, rfl⟩, by rw [h3, e3], rfl⟩

theorem prog_checkDexVaultAndMint_ok_iff (dexData : Ptr) (mint vaultPda tokProg : AccountView)
    (s s' : SvmState) :
    Program.checkDexVaultAndMint dexData mint vaultPda tokProg s = .ok () s' ↔
      s.readU8 tokProg = ABI.nonDupMarker ∧
      s.readU8 mint = ABI.nonDupMarker ∧
      s.readU8 vaultPda = ABI.nonDupMarker ∧
      accKey s tokProg = splTokenProgId ∧
      accKey s mint = readPubkey s (dexData + DexOff.quoteMint) ∧
      accKey s vaultPda = readPubkey s (dexData + DexOff.vaultPda) ∧
      s' = s := by
  unfold Program.checkDexVaultAndMint
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rw [rawLoadU8_ok_iff] at h1; rcases h1 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k1; rcases k1 with ⟨_, _, h2, k2⟩
    rw [require_ok_iff] at h2; rcases h2 with ⟨hnd0, rfl⟩
    rw [bind_ok_iff] at k2; rcases k2 with ⟨_, _, h3, k3⟩
    rw [rawLoadU8_ok_iff] at h3; rcases h3 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k3; rcases k3 with ⟨_, _, h4, k4⟩
    rw [require_ok_iff] at h4; rcases h4 with ⟨hnd1, rfl⟩
    rw [bind_ok_iff] at k4; rcases k4 with ⟨_, _, h5, k5⟩
    rw [rawLoadU8_ok_iff] at h5; rcases h5 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k5; rcases k5 with ⟨_, _, h6, k6⟩
    rw [require_ok_iff] at h6; rcases h6 with ⟨hnd2, rfl⟩
    rw [bind_ok_iff] at k6; rcases k6 with ⟨_, _, h7, k7⟩
    rw [prog_checkTokenProg_ok_iff] at h7; rcases h7 with ⟨hT, rfl⟩
    rw [bind_ok_iff] at k7; rcases k7 with ⟨_, _, h8, k8⟩
    rw [prog_requireKeyEq_ok_iff] at h8; rcases h8 with ⟨hM, rfl⟩
    rw [prog_requireKeyEq_ok_iff] at k8; rcases k8 with ⟨hV, rfl⟩
    exact ⟨beq_iff_eq.mp hnd0, beq_iff_eq.mp hnd1, beq_iff_eq.mp hnd2, hT, hM, hV, rfl⟩
  · rintro ⟨hnd0, hnd1, hnd2, hT, hM, hV, rfl⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr hnd0, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr hnd1, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr hnd2, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_checkTokenProg_ok_iff _ _ _).mpr ⟨hT, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hM, rfl⟩, ?_⟩
    exact (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hV, rfl⟩

theorem prog_pubkeyIsZero_ok_iff (p : Ptr) (r : Bool) (s s' : SvmState) :
    Program.pubkeyIsZero p s = .ok r s' ↔
      r = decide (readPubkey s p = Pubkey.zero) ∧ s' = s := by
  unfold Program.pubkeyIsZero
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    have hMem := memIsZero32_iff_readPubkey s' p
    unfold memIsZero32 memReadU64 at hMem
    rw [u64_add_0]
    cases hb : ((s'.readU64 p ||| s'.readU64 (p + 8) ||| s'.readU64 (p + 16) ||| s'.readU64 (p + 24)) == 0)
    · symm; exact decide_eq_false (fun hEq => by
        have := hMem.mpr hEq
        change ((s'.readU64 p ||| s'.readU64 (p + 8) ||| s'.readU64 (p + 16) ||| s'.readU64 (p + 24)) == 0) = true at this
        rw [hb] at this; cases this)
    · symm; exact decide_eq_true (hMem.mp hb)
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ?_, rfl⟩
    have hMem := memIsZero32_iff_readPubkey s' p
    unfold memIsZero32 memReadU64 at hMem
    rw [u64_add_0]
    cases hb : ((s'.readU64 p ||| s'.readU64 (p + 8) ||| s'.readU64 (p + 16) ||| s'.readU64 (p + 24)) == 0)
    · exact decide_eq_false (fun hEq => by
        have := hMem.mpr hEq
        change ((s'.readU64 p ||| s'.readU64 (p + 8) ||| s'.readU64 (p + 16) ||| s'.readU64 (p + 24)) == 0) = true at this
        rw [hb] at this; cases this)
    · exact decide_eq_true (hMem.mp hb)

/-- Exact `WritesWithin` instances for `Program.addU64At` / `Program.subU64At` (reusable in T1–T9!). -/
theorem writesWithin_prog_addU64At (base off delta : UInt64) (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (base + off) 8) (Program.addU64At base off delta) := by
  intro s _ s' hok x hx
  rcases (prog_addU64At_ok_iff base off delta s s').mp hok with ⟨_, rfl⟩
  exact mem_writeU64_outside_span s (base + off) x _ hNW hx

theorem writesWithin_prog_subU64At (base off delta : UInt64) (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (base + off) 8) (Program.subU64At base off delta) := by
  intro s _ s' hok x hx
  rcases (prog_subU64At_ok_iff base off delta s s').mp hok with ⟨_, rfl⟩
  exact mem_writeU64_outside_span s (base + off) x _ hNW hx

/-- `PureM` instances for `Program`'s read-only guards. -/
theorem pureM_prog_requireNonDup (acc : AccountView) : PureM (Program.requireNonDup acc) :=
  fun s _ s' h => ((prog_requireNonDup_ok_iff acc s s').mp h).2

theorem pureM_prog_requireSigner (acc : AccountView) : PureM (Program.requireSigner acc) :=
  fun s _ s' h => ((prog_requireSigner_ok_iff acc s s').mp h).2

theorem pureM_prog_requireWritable (acc : AccountView) : PureM (Program.requireWritable acc) :=
  fun s _ s' h => ((prog_requireWritable_ok_iff acc s s').mp h).2

theorem pureM_prog_requireKeyEq (a b err : UInt64) : PureM (Program.requireKeyEq a b err) :=
  fun s _ s' h => ((prog_requireKeyEq_ok_iff a b err s s').mp h).2

theorem pureM_prog_requireKeyNe (a b err : UInt64) : PureM (Program.requireKeyNe a b err) :=
  fun s _ s' h => ((prog_requireKeyNe_ok_iff a b err s s').mp h).2

theorem pureM_prog_checkOwnedMagic (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32) :
    PureM (Program.checkOwnedMagic acc progId exactLen magic) :=
  fun s _ s' h => ((prog_checkOwnedMagic_ok_iff acc progId exactLen magic s s').mp h).2.2.2

theorem pureM_prog_checkTokenProg (tokProg : AccountView) : PureM (Program.checkTokenProg tokProg) :=
  fun s _ s' h => ((prog_checkTokenProg_ok_iff tokProg s s').mp h).2

theorem pureM_prog_checkDexVaultAndMint (d : Ptr) (m v t : AccountView) :
    PureM (Program.checkDexVaultAndMint d m v t) :=
  fun s _ s' h => ((prog_checkDexVaultAndMint_ok_iff d m v t s s').mp h).2.2.2.2.2.2

theorem pureM_prog_pubkeyIsZero (p : Ptr) : PureM (Program.pubkeyIsZero p) :=
  fun s _ s' h => ((prog_pubkeyIsZero_ok_iff p _ s s').mp h).2

/-- Exact `Std.Do` `@[spec]` Hoare triples for `Program`'s local guard & accounting wrappers! -/
@[spec] theorem prog_requireSigner_spec (acc : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      Program.requireSigner acc
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s = s0⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireSigner acc s with
  | ok u s' => exact (prog_requireSigner_ok_iff acc s s').mp h
  | err e s' => trivial

@[spec] theorem prog_requireWritable_spec (acc : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      Program.requireWritable acc
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s = s0⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireWritable acc s with
  | ok u s' => exact (prog_requireWritable_ok_iff acc s s').mp h
  | err e s' => trivial

@[spec] theorem prog_requireKeyEq_spec (a b err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      Program.requireKeyEq a b err
    ⦃post⟨fun _ s => ⌜readPubkey s0 a = readPubkey s0 b ∧ s = s0⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireKeyEq a b err s with
  | ok u s' => exact (prog_requireKeyEq_ok_iff a b err s s').mp h
  | err e s' => trivial

@[spec] theorem prog_checkOwnedMagic_spec (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      Program.checkOwnedMagic acc progId exactLen magic
    ⦃post⟨fun _ s => ⌜accOwner s0 acc = readPubkey s0 progId ∧
                      s0.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
                      s0.readU32 (AccountView.dataPtr acc + 0) = magic ∧ s = s0⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.checkOwnedMagic acc progId exactLen magic s with
  | ok u s' => exact (prog_checkOwnedMagic_ok_iff acc progId exactLen magic s s').mp h
  | err e s' => trivial

@[spec] theorem prog_checkDexVaultAndMint_spec (d : Ptr) (m v t : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      Program.checkDexVaultAndMint d m v t
    ⦃post⟨fun _ s => ⌜s0.readU8 t = ABI.nonDupMarker ∧
                      s0.readU8 m = ABI.nonDupMarker ∧
                      s0.readU8 v = ABI.nonDupMarker ∧
                      accKey s0 t = splTokenProgId ∧
                      accKey s0 m = readPubkey s0 (d + DexOff.quoteMint) ∧
                      accKey s0 v = readPubkey s0 (d + DexOff.vaultPda) ∧ s = s0⌝,
          fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.checkDexVaultAndMint d m v t s with
  | ok u s' => exact (prog_checkDexVaultAndMint_ok_iff d m v t s s').mp h
  | err e s' => trivial

theorem prog_getClockSlot_ok_iff_leanSVM (slotOut : UInt64) (s s' : SvmState) :
    Program.getClockSlot s = .ok slotOut s' ↔ LeanSVM.getClockSlot s = .ok slotOut s' := by
  unfold Program.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, require_ok_iff, u64_add_0]

theorem prog_getClockSlot_ok_spec (slotOut : UInt64) (s s' : SvmState)
    (hSp : 40 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (h : Program.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧
    s'.stackSp = s.stackSp - 40 ∧
    ∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x :=
  getClockSlot_ok_spec slotOut s s' hSp hSpNe ((prog_getClockSlot_ok_iff_leanSVM slotOut s s').mp h)

theorem prog_getClockSlot_stack_frame (slotOut : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0)
    (h : Program.getClockSlot s = .ok slotOut s') :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have ⟨_, _, hmem⟩ := prog_getClockSlot_ok_spec slotOut s s' hSpLo hSpNe h
  intro x hx
  apply hmem x
  unfold inSpan
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  omega

end Percolator.Verify
