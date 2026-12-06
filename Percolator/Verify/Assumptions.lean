/-
  Percolator.Verify.Assumptions
  Single auditable TCB, compact v2 `DeploymentFacts`, `FieldSpan`/`StructLayout` disjointness
  tables, dead-opcode rejection theorem, and `Percolator.Program` → `LeanSVM.Verify` bridges.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings.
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
    SECTION 1: SINGLE AUDITABLE TCB & NAMED v2 DEPLOYMENT FACTS
    =========================================================================== -/

/-- **Cryptographic & Runtime TCB (`PercolatorTCB`)**:
    Strictly satisfiable, non-vacuous trust assumptions (ZERO false global `PdaInjective`,
    refuted in `LeanSVM.Verify.not_global_pda_injective`):
    1. Exact concrete vault PDA derivation (`vaultPdaDerived`, discharged by `decide` via
       `LeanSVM.Verify.CryptoPda.createProgramAddress_isValidPda` in `MainnetFacts`).
    2. Bounded (`seeds.length ≤ 512`) fixed-target second-preimage uniqueness for ONE concrete
       deployed `vaultPdaKey` (`PdaTargetSeedUnique`).
    3. Ed25519 off-curve separation (`isOffCurve`, instantiated to `ConcreteIsOffCurvePda` in
       `MainnetFacts`, proved by `decide`). -/
structure PercolatorTCB (percProgId dexKey vaultPdaKey : Pubkey) (vaultBump : UInt8) where
  vaultPdaDerived :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes percProgId) =
      pubkeyToBytes vaultPdaKey
  vaultPdaBoundedUnique :
    PdaTargetSeedUnique vaultPdaKey (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump)
      (pubkeyToBytes percProgId)
  isOffCurve : IsOffCurvePda
  vaultPdaIsOffCurve : isOffCurve vaultPdaKey

/-- Derived 3-seed vault PDA uniqueness from `PercolatorTCB.vaultPdaBoundedUnique` (37 B ≤ 512 B). -/
theorem PercolatorTCB.vaultPdaTargetSeedUnique {percProgId dexKey vaultPdaKey : Pubkey}
    {vaultBump : UInt8} (tcb : PercolatorTCB percProgId dexKey vaultPdaKey vaultBump)
    (otherKey : Pubkey) (otherBump : UInt8)
    (hEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes percProgId) =
           pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes percProgId)) :
    otherKey = dexKey ∧ otherBump = vaultBump := by
  have ⟨_, hKey, hBump⟩ := pda3_target_seed_unique tcb.vaultPdaBoundedUnique (hEq.trans tcb.vaultPdaDerived)
  exact ⟨hKey, hBump⟩

/-- W1 `Ed25519CryptoAssumptions` helper: the off-curve vault PDA can never sign any message. -/
theorem PercolatorTCB.ed25519_vaultPda_no_sig {percProgId dexKey vaultPdaKey : Pubkey}
    {vaultBump : UInt8} (tcb : PercolatorTCB percProgId dexKey vaultPdaKey vaultBump)
    {verifySig : Ed25519Verifier} {allowedSigners : Pubkey → Prop}
    (hEd : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners)
    (msgBytes sig : ByteArray) :
    ¬ verifySig vaultPdaKey msgBytes sig :=
  hEd.offCurve_no_sig vaultPdaKey msgBytes sig tcb.vaultPdaIsOffCurve

/-- W1 `MessageLayer` helper: the off-curve vault PDA never appears in `msgSigners` of any
    Agave-sanitized transaction (`SanitizedTx`). -/
theorem PercolatorTCB.vaultPda_not_in_sanitized_signers {percProgId dexKey vaultPdaKey : Pubkey}
    {vaultBump : UInt8} (tcb : PercolatorTCB percProgId dexKey vaultPdaKey vaultBump)
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hEd : Ed25519CryptoAssumptions verifySig tcb.isOffCurve allowedSigners) :
    vaultPdaKey ∉ msgSigners msg := fun hMem =>
  (sanitizedTx_signers_authorized_and_onCurve hSan hEd vaultPdaKey hMem).2 tcb.vaultPdaIsOffCurve

/-- Certified v2 `oracle_amm_matcher.so` ELF SHA-256 hex digest (fail-closed Op 1/3 deleted). -/
def CERTIFIED_AMM_MATCHER_V2_ELF_SHA256 : String :=
  "98f73507a0fae358eb8676c8d4784cbcacdf2b34ebcec516df69b50e32a3cf77"

/-- **Named v2 Mainnet Deployment Facts (`DeploymentFacts`)**:
    Every deployment-specific fact is an EXPLICIT hypothesis checked against live cluster state —
    cleaned for v2 compact ABI (`DexOff.size = 128`, `MktOff.size = 368`; deleted `feeVaultKey`
    and `maxFrontBps`/`maxFrontBpsBound`). -/
structure DeploymentFacts where
  percProgId             : Pubkey
  percProgNeSpl          : percProgId ≠ splTokenProgId
  oracleAdapterId        : Pubkey
  ammMatcherId           : Pubkey
  vaultProgId            : Pubkey
  rewardModProgId        : Pubkey
  upgradeAuthority       : Pubkey
  dexKey                 : Pubkey
  vaultTokKey            : Pubkey
  vaultPdaKey            : Pubkey
  quoteMintKey           : Pubkey
  deployedPdas           : List (List UInt8 × List UInt8)
  deployedPdasDistinct   : PdaListDistinct deployedPdas
  isDeployedExternalProg : Pubkey → Prop
  isProtectedOwner       : Pubkey → Prop
  noInboundCpiPdaAuth_holds :
    ∀ (extProg ownerKey pk : Pubkey) (seeds : List UInt8),
      isDeployedExternalProg extProg →
      isProtectedOwner ownerKey →
      seeds.length ≤ 512 →
      pdaDerive seeds (pubkeyToBytes extProg) = pubkeyToBytes pk →
      ConcreteIsOffCurvePda pk →
      pk ≠ ownerKey
  ammMatcherElfSha256    : String
  ammMatcherMatchesFix   : ammMatcherElfSha256 = CERTIFIED_AMM_MATCHER_V2_ELF_SHA256
  pythMaxFeedAgeSecs     : Nat
  ammBaseSpreadBps       : Nat
  coreTradeFeeBps        : Nat
  ammBaseSpread_ge5      : 5 ≤ ammBaseSpreadBps
  coreTradeFee_ge2       : 2 ≤ coreTradeFeeBps
  prize1BtcInsKey        : Pubkey
  prize2EthInsKey        : Pubkey
  prize3LooseKey         : Pubkey
  prize4CrossKey         : Pubkey
  prize5AmmKey           : Pubkey

/-! ===========================================================================
    SECTION 2: v2 ZERO-ADMIN / DEAD-OPCODE REJECTION THEOREM (PROVED!)
    =========================================================================== -/

/-- Deleted / unassigned instruction opcodes in `percolator-lean` v2:
    `1` (`updateCreateFee`), `3` (`updateMarketAuth`), `20` (`sweepSurplus`), and `op ≥ 24`. -/
def isDeadOp (op : UInt8) : Prop :=
  op = 1 ∨ op = 3 ∨ op = 20 ∨ 24 ≤ op.toNat

private theorem deadOp_beq_false (op c : UInt8) (hDead : isDeadOp op)
    (hc : c ≠ 1 ∧ c ≠ 3 ∧ c ≠ 20 ∧ c.toNat < 24) : (op == c) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  rcases hDead with rfl | rfl | rfl | hge
  · exact hc.1 rfl
  · exact hc.2.1 rfl
  · exact hc.2.2.1 rfl
  · exact Nat.not_lt.mpr hge hc.2.2.2

private theorem solanaM_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (hm : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1; unfold SolanaM.bind; rw [hm]

/-- **v2 Zero-Admin / Dead-Opcode Rejection (`dispatch_dead_ops_always_fail`)**:
    In `Percolator.Program.dispatch`, deleted ops `1`, `3`, `20` and any `op ≥ 24`
    unconditionally fail with `PErr.invalidInstruction (123)` on EVERY state! -/
theorem dispatch_dead_ops_always_fail (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Program.dispatch input s = .err PErr.invalidInstruction s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold Program.dispatch
  rw [solanaM_bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [solanaM_bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by
    unfold loadU8; rw [u64_add_0]; rfl
  rw [solanaM_bind_ok hLd]
  repeat (rw [deadOp_beq_false _ _ hDead (by decide)]; simp only [Bool.false_eq_true, ↓reduceIte])
  rfl

/-- Corollary: `Program.dispatch` can never return `.ok () s'` on any dead opcode (`1`, `3`,
    `20`, or `op ≥ 24`), regardless of `ix.len`. -/
theorem dispatch_dead_ops_never_ok (input : Ptr) (s s1 s' : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hDead : isDeadOp (s.readU8 ix.ptr)) :
    Program.dispatch input s ≠ .ok () s' := by
  by_cases hLen : 1 ≤ ix.len.toNat
  · rw [dispatch_dead_ops_always_fail input s s1 n acc0 ix progId hParse hLen hDead]
    intro h; cases h
  · have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
    subst hs1; intro hOk; unfold Program.dispatch at hOk
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hP, k1⟩
    rw [hParse] at hP; cases hP
    rw [bind_ok_iff] at k1; rcases k1 with ⟨_, _, hReq, _⟩
    rw [require_ok_iff] at hReq
    exact hLen (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq.1))

/-! ===========================================================================
    SECTION 3: DECLARATIVE v2 STRUCT-FIELD LAYOUTS (`FieldSpan` / `StructLayout`)
    =========================================================================== -/

/-- Exact pairwise-disjoint `FieldSpan` layout of compact v2 `Dex` (`DexOff`, 128 bytes). -/
def dexFieldLayout : List FieldSpan :=
  [ ⟨DexOff.magic, 4⟩, ⟨DexOff.version, 1⟩, ⟨DexOff.vaultBump, 1⟩, ⟨DexOff.decimals, 1⟩,
    ⟨DexOff.allowFreeze, 1⟩, ⟨DexOff.quoteMint, 32⟩, ⟨DexOff.vaultPda, 32⟩,
    ⟨DexOff.nextMarketId, 8⟩, ⟨DexOff.nextPortfolioId, 8⟩, ⟨DexOff.vaultBalance, 8⟩,
    ⟨DexOff.totalCapital, 8⟩, ⟨DexOff.totalInsurance, 8⟩, ⟨DexOff.totalResidual, 8⟩,
    ⟨DexOff.totalRewards, 8⟩ ]

theorem dexFieldLayout_disjoint : StructLayout.pairwiseDisjoint dexFieldLayout = true := by decide

/-- Exact pairwise-disjoint `FieldSpan` layout of compact v2 `Market` (`MktOff`, 368 bytes). -/
def mktFieldLayout : List FieldSpan :=
  [ ⟨MktOff.magic, 4⟩, ⟨MktOff.status, 1⟩, ⟨MktOff.deficitMode, 1⟩, ⟨MktOff.maxFrontBps, 2⟩,
    ⟨MktOff.marketId, 8⟩,
    ⟨MktOff.dex, 32⟩, ⟨MktOff.oracleAuth, 32⟩, ⟨MktOff.markPrice, 8⟩, ⟨MktOff.lastOracleSlot, 8⟩,
    ⟨MktOff.windDownSlot, 8⟩, ⟨MktOff.exitWindow, 8⟩, ⟨MktOff.maxStaleness, 8⟩,
    ⟨MktOff.lastRampSlot, 8⟩, ⟨MktOff.imBps, 8⟩, ⟨MktOff.mmBps, 8⟩, ⟨MktOff.liqFeeBps, 8⟩,
    ⟨MktOff.tradeFeeBps, 8⟩, ⟨MktOff.maxMoveBps, 8⟩, ⟨MktOff.maxOi, 8⟩, ⟨MktOff.realizedPool, 8⟩,
    ⟨MktOff.insurance, 8⟩, ⟨MktOff.totalPosPnl, 8⟩, ⟨MktOff.totalInsShares, 8⟩,
    ⟨MktOff.oiLong, 8⟩, ⟨MktOff.oiShort, 8⟩, ⟨MktOff.rawBasisLong, 8⟩, ⟨MktOff.rawBasisShort, 8⟩,
    ⟨MktOff.adlLong, 8⟩, ⟨MktOff.adlShort, 8⟩, ⟨MktOff.kLong, 8⟩, ⟨MktOff.kShort, 8⟩,
    ⟨MktOff.resolvedNum, 8⟩, ⟨MktOff.resolvedDen, 8⟩, ⟨MktOff.activeLegs, 8⟩, ⟨MktOff.minMm, 8⟩,
    ⟨MktOff.rewardAccrued, 8⟩, ⟨MktOff.rewardRecipient, 32⟩,
    ⟨MktOff.fundingCfg, 8⟩, ⟨MktOff.premiumEwma, 8⟩, ⟨MktOff.insFronted, 8⟩ ]

theorem mktFieldLayout_disjoint : StructLayout.pairwiseDisjoint mktFieldLayout = true := by decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `Portfolio` header (`PflOff`, 144 bytes). -/
def pflHdrFieldLayout : List FieldSpan :=
  [ ⟨PflOff.magic, 4⟩, ⟨PflOff.legCount, 1⟩, ⟨PflOff.portfolioId, 8⟩, ⟨PflOff.totalLockedMm, 8⟩,
    ⟨PflOff.dex, 32⟩, ⟨PflOff.owner, 32⟩, ⟨PflOff.capital, 8⟩, ⟨PflOff.totalMm, 8⟩,
    ⟨PflOff.totalIm, 8⟩, ⟨PflOff.matcherCtx, 32⟩ ]

theorem pflHdrFieldLayout_disjoint : StructLayout.pairwiseDisjoint pflHdrFieldLayout = true := by decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `Leg` (`LegOff`, 104 bytes). -/
def legFieldLayout : List FieldSpan :=
  [ ⟨LegOff.active, 1⟩, ⟨LegOff.side, 1⟩, ⟨LegOff.bankruptMark, 1⟩, ⟨LegOff.postOracle, 1⟩,
    ⟨LegOff.marketId, 8⟩, ⟨LegOff.market, 32⟩, ⟨LegOff.rawBasis, 8⟩, ⟨LegOff.entryK, 8⟩,
    ⟨LegOff.posPnl, 8⟩, ⟨LegOff.cachedMm, 8⟩, ⟨LegOff.cachedIm, 8⟩, ⟨LegOff.lastRefreshSlot, 8⟩,
    ⟨LegOff.lockedMm, 8⟩ ]

theorem legFieldLayout_disjoint : StructLayout.pairwiseDisjoint legFieldLayout = true := by decide

/-- Exact pairwise-disjoint `FieldSpan` layout of `InsReceipt` (`InsOff`, 88 bytes). -/
def insFieldLayout : List FieldSpan :=
  [ ⟨InsOff.magic, 4⟩, ⟨InsOff.lastDepositBucket, 4⟩, ⟨InsOff.marketId, 8⟩,
    ⟨InsOff.owner, 32⟩, ⟨InsOff.market, 32⟩, ⟨InsOff.shares, 8⟩ ]

theorem insFieldLayout_disjoint : StructLayout.pairwiseDisjoint insFieldLayout = true := by decide

/-! ===========================================================================
    SECTION 4: `Percolator.Program` PRIMITIVE BRIDGES TO `LeanSVM.Verify`
    =========================================================================== -/

theorem prog_addU64At_ok_iff (base off delta : UInt64) (s s' : SvmState) :
    Program.addU64At base off delta s = .ok () s' ↔
      (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧
      s' = s.writeU64 (base + off) (s.readU64 (base + off) + delta) := by
  unfold Program.addU64At; rw [bind_ok_iff]
  simp only [loadU64_ok_iff, bind_ok_iff, checkedAdd64_ok_iff, storeU64_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hno, rfl, _, rfl⟩, rfl⟩; exact ⟨hno, rfl⟩
  · rintro ⟨hno, rfl⟩
    exact ⟨_, s, ⟨rfl, rfl⟩, _, s, ⟨hno, rfl, u64_add_toNat_noWrap hno, rfl⟩, rfl⟩

theorem prog_subU64At_ok_iff (base off delta : UInt64) (s s' : SvmState) :
    Program.subU64At base off delta s = .ok () s' ↔
      delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
      s' = s.writeU64 (base + off) (s.readU64 (base + off) - delta) := by
  unfold Program.subU64At; rw [bind_ok_iff]
  simp only [loadU64_ok_iff, bind_ok_iff, checkedSub64_ok_iff, storeU64_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hle, rfl, _, rfl⟩, rfl⟩; exact ⟨hle, rfl⟩
  · rintro ⟨hle, rfl⟩
    exact ⟨_, s, ⟨rfl, rfl⟩, _, s, ⟨hle, rfl, u64_sub_toNat_noWrap hle, rfl⟩, rfl⟩

theorem prog_requireNonDup_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireNonDup acc s = .ok () s' ↔
      s.readU8 acc = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup; rw [bind_ok_iff]
  simp only [rawLoadU8_ok_iff, require_ok_iff, beq_iff_eq]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩

theorem prog_requireSigner_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireSigner acc s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s' = s := by
  unfold Program.requireSigner AccountView.isSigner; rw [bind_ok_iff]
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, h, rfl⟩; exact ⟨bne_iff_ne.mp h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr h, rfl⟩

theorem prog_requireWritable_ok_iff (acc : AccountView) (s s' : SvmState) :
    Program.requireWritable acc s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s := by
  unfold Program.requireWritable AccountView.isWritable; rw [bind_ok_iff]
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, h, rfl⟩; exact ⟨bne_iff_ne.mp h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, bne_iff_ne.mpr h, rfl⟩

theorem prog_requireKeyEq_ok_iff (a b err : UInt64) (s s' : SvmState) :
    Program.requireKeyEq a b err s = .ok () s' ↔
      readPubkey s a = readPubkey s b ∧ s' = s := by
  unfold Program.requireKeyEq; rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨of_decide_eq_true h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h, rfl⟩

theorem prog_requireKeyNe_ok_iff (a b err : UInt64) (s s' : SvmState) :
    Program.requireKeyNe a b err s = .ok () s' ↔
      readPubkey s a ≠ readPubkey s b ∧ s' = s := by
  unfold Program.requireKeyNe; rw [bind_ok_iff]
  simp only [pubkeyEq_ok_iff, require_ok_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨decide_eq_false_iff_not.mp h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_false_iff_not.mpr h, rfl⟩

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
  have e0 : SPL_TOK_W0 = CPI.TOKEN_PROG_W0 := rfl
  have e1 : SPL_TOK_W1 = CPI.TOKEN_PROG_W1 := rfl
  have e2 : SPL_TOK_W2 = CPI.TOKEN_PROG_W2 := rfl
  have e3 : SPL_TOK_W3 = CPI.TOKEN_PROG_W3 := rfl
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨h0, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨h1, rfl⟩,
            _, _, ⟨rfl, rfl⟩, _, _, ⟨h2, rfl⟩, _, _, ⟨rfl, rfl⟩, h3, rfl⟩
    rw [u64_add_0] at h0; rw [h0, h1, h2, h3, e0, e1, e2, e3]; exact ⟨rfl, rfl⟩
  · rintro ⟨hEq, rfl⟩
    injection hEq with h0 h1 h2 h3
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [u64_add_0, h0, e0], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h1, e1], rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨by rw [h2, e2], rfl⟩,
      _, _, ⟨rfl, rfl⟩, by rw [h3, e3], rfl⟩

theorem prog_checkDexVaultAndMint_ok_iff (dexData : Ptr) (mint vaultPda tokProg : AccountView)
    (s s' : SvmState) :
    Program.checkDexVaultAndMint dexData mint vaultPda tokProg s = .ok () s' ↔
      s.readU8 tokProg = ABI.nonDupMarker ∧ s.readU8 mint = ABI.nonDupMarker ∧
      s.readU8 vaultPda = ABI.nonDupMarker ∧ accKey s tokProg = splTokenProgId ∧
      accKey s mint = readPubkey s (dexData + DexOff.quoteMint) ∧
      accKey s vaultPda = readPubkey s (dexData + DexOff.vaultPda) ∧ s' = s := by
  unfold Program.checkDexVaultAndMint
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩; rw [rawLoadU8_ok_iff] at h1; rcases h1 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k1; rcases k1 with ⟨_, _, h2, k2⟩; rw [require_ok_iff] at h2; rcases h2 with ⟨h0, rfl⟩
    rw [bind_ok_iff] at k2; rcases k2 with ⟨_, _, h3, k3⟩; rw [rawLoadU8_ok_iff] at h3; rcases h3 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k3; rcases k3 with ⟨_, _, h4, k4⟩; rw [require_ok_iff] at h4; rcases h4 with ⟨h1', rfl⟩
    rw [bind_ok_iff] at k4; rcases k4 with ⟨_, _, h5, k5⟩; rw [rawLoadU8_ok_iff] at h5; rcases h5 with ⟨rfl, rfl⟩
    rw [bind_ok_iff] at k5; rcases k5 with ⟨_, _, h6, k6⟩; rw [require_ok_iff] at h6; rcases h6 with ⟨h2', rfl⟩
    rw [bind_ok_iff] at k6; rcases k6 with ⟨_, _, h7, k7⟩; rw [prog_checkTokenProg_ok_iff] at h7; rcases h7 with ⟨hT, rfl⟩
    rw [bind_ok_iff] at k7; rcases k7 with ⟨_, _, h8, k8⟩; rw [prog_requireKeyEq_ok_iff] at h8; rcases h8 with ⟨hM, rfl⟩
    rw [prog_requireKeyEq_ok_iff] at k8; rcases k8 with ⟨hV, rfl⟩
    exact ⟨beq_iff_eq.mp h0, beq_iff_eq.mp h1', beq_iff_eq.mp h2', hT, hM, hV, rfl⟩
  · rintro ⟨h0, h1', h2', hT, hM, hV, rfl⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr h0, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr h1', rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨_, _, (rawLoadU8_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr h2', rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_checkTokenProg_ok_iff _ _ _).mpr ⟨hT, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hM, rfl⟩, ?_⟩
    exact (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hV, rfl⟩

theorem prog_pubkeyIsZero_ok_iff (p : Ptr) (r : Bool) (s s' : SvmState) :
    Program.pubkeyIsZero p s = .ok r s' ↔
      r = decide (readPubkey s p = Pubkey.zero) ∧ s' = s := by
  unfold Program.pubkeyIsZero
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff]
  have hBool : ∀ st : SvmState,
      ((st.readU64 (p + 0) ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) =
      decide (readPubkey st p = Pubkey.zero) := by
    intro st; have hMem := memIsZero32_iff_readPubkey st p
    unfold memIsZero32 memReadU64 at hMem; rw [u64_add_0]
    cases hb : ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0)
    · symm; exact decide_eq_false fun hEq => by
        have := hMem.mpr hEq
        change ((st.readU64 p ||| st.readU64 (p + 8) ||| st.readU64 (p + 16) ||| st.readU64 (p + 24)) == 0) = true at this
        rw [hb] at this; cases this
    · symm; exact decide_eq_true (hMem.mp hb)
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hBool s', rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, (hBool s').symm, rfl⟩

/-- `WritesWithin` footprints for `Program.addU64At` / `Program.subU64At`. -/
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

/-- Exact `Std.Do` `@[spec]` Hoare triples for `Program`'s local guard wrappers. -/
@[spec] theorem prog_requireSigner_spec (acc : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ Program.requireSigner acc
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s = s0⌝, fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireSigner acc s with
  | ok _ s' => exact (prog_requireSigner_ok_iff acc s s').mp h
  | err _ _ => trivial

@[spec] theorem prog_requireWritable_spec (acc : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ Program.requireWritable acc
    ⦃post⟨fun _ s => ⌜s0.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s = s0⌝, fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireWritable acc s with
  | ok _ s' => exact (prog_requireWritable_ok_iff acc s s').mp h
  | err _ _ => trivial

@[spec] theorem prog_requireKeyEq_spec (a b err : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ Program.requireKeyEq a b err
    ⦃post⟨fun _ s => ⌜readPubkey s0 a = readPubkey s0 b ∧ s = s0⌝, fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.requireKeyEq a b err s with
  | ok _ s' => exact (prog_requireKeyEq_ok_iff a b err s s').mp h
  | err _ _ => trivial

@[spec] theorem prog_checkOwnedMagic_spec (acc : AccountView) (progId exactLen : UInt64)
    (magic : UInt32) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ Program.checkOwnedMagic acc progId exactLen magic
    ⦃post⟨fun _ s => ⌜accOwner s0 acc = readPubkey s0 progId ∧
                      s0.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
                      s0.readU32 (AccountView.dataPtr acc + 0) = magic ∧ s = s0⌝, fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.checkOwnedMagic acc progId exactLen magic s with
  | ok _ s' => exact (prog_checkOwnedMagic_ok_iff acc progId exactLen magic s s').mp h
  | err _ _ => trivial

@[spec] theorem prog_checkDexVaultAndMint_spec (d : Ptr) (m v t : AccountView) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄ Program.checkDexVaultAndMint d m v t
    ⦃post⟨fun _ s => ⌜s0.readU8 t = ABI.nonDupMarker ∧ s0.readU8 m = ABI.nonDupMarker ∧
                      s0.readU8 v = ABI.nonDupMarker ∧ accKey s0 t = splTokenProgId ∧
                      accKey s0 m = readPubkey s0 (d + DexOff.quoteMint) ∧
                      accKey s0 v = readPubkey s0 (d + DexOff.vaultPda) ∧ s = s0⌝, fun _ _ => ⌜True⌝⟩⦄ := by
  rw [triple_iff]; intro s hs; subst hs
  cases h : Program.checkDexVaultAndMint d m v t s with
  | ok _ s' => exact (prog_checkDexVaultAndMint_ok_iff d m v t s s').mp h
  | err _ _ => trivial

theorem prog_getClockSlot_ok_iff_leanSVM (slotOut : UInt64) (s s' : SvmState) :
    Program.getClockSlot s = .ok slotOut s' ↔ LeanSVM.getClockSlot s = .ok slotOut s' := by
  unfold Program.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, require_ok_iff, u64_add_0]

theorem prog_getClockSlot_ok_spec (slotOut : UInt64) (s s' : SvmState)
    (hSp : 40 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (h : Program.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    ∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x :=
  getClockSlot_ok_spec slotOut s s' hSp hSpNe ((prog_getClockSlot_ok_iff_leanSVM slotOut s s').mp h)

theorem prog_getClockSlot_stack_frame (slotOut : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0) (h : Program.getClockSlot s = .ok slotOut s') :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have ⟨_, _, hmem⟩ := prog_getClockSlot_ok_spec slotOut s s' hSpLo hSpNe h
  intro x hx; apply hmem x; unfold inSpan
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  omega

end Percolator.Verify
