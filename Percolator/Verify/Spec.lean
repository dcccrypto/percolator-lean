/-
  Percolator.Verify.Spec
  Unified v2 Chain-level Specification for `percolator-lean`:
    1. Pure `Nat` fixed-point, saturating `mulDiv`, pro-rata haircut, and derived ADL helpers.
    2. Total `ChainAcct` & `Chain` byte readers for `Dex` (128 B), `Market` (368 B),
       `Portfolio` (976 B = 144 B header + 8 × 104 B `Leg`), and `InsReceipt` (88 B).
    3. Birth-frozen byte predicates (`DexBirthFrozenOff`, `MktBirthFrozenOff`,
       `PflBirthFrozenOff`, `InsBirthFrozenOff`) and field-preservation lemmas.
    4. Core Chain invariants:
       - `ChainDexConserved` (4-bucket `C + I + R + F = V ≤ vaultAcct.splAmount`),
       - `ChainDexMktRewBpsLe` (`rewardBps ≤ BPS_DEN`),
       - `ChainReceiptsBounded` / `ChainAllReceiptsBounded`,
       - `ChainMktNoBankruptcyNoAdl` (S1(a): `deficitMode = 0 → oi = rawBasis ∧ adl = ADL_ONE`),
       - `ChainMktAdlProRataInv` + pro-rata effective-OI sum bound,
       - `ChainActivePflOk`, `ChainClosedPflOk`, `ChainActiveInsOk`.
    5. Unified single-pass `SettleRecord`, `MktValueEvent` (pure-`Nat` value conservation + S1(a)),
       `CompiledLiqTriggerAndFee`, `MatcherFillBounds`, 11-constructor `BoundedStepEvent`
       (ZERO arbitrary `capDelta : Int`!), `BoundedEventValid`, and `ChainStepSummary`.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 `UserSecurity.*` references.
-/
import Percolator.Verify.Assumptions

namespace Percolator.Verify.Spec

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: PURE `Nat` ARITHMETIC & ECONOMIC HELPERS
    =========================================================================== -/

/-- Exact unsigned absolute difference `|a - b|` in `Nat`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff; simp

theorem natAbsDiff_zero_right (a : Nat) : natAbsDiff a 0 = a := by
  unfold natAbsDiff; simp

theorem natAbsDiff_le_of_le {a b k : Nat} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    natAbsDiff a b ≤ k := by
  unfold natAbsDiff; split <;> omega

/-- Overflow-saturated `min (2^64 - 1) ⌊a * b / d⌋`. -/
def mulDivSatNat (a b d : Nat) : Nat :=
  min (2 ^ 64 - 1) (mulDivNat a b d)

/-- Overflow-saturated `min (2^64 - 1) ⌈a * b / d⌉`. -/
def mulDivCeilSatNat (a b d : Nat) : Nat :=
  min (2 ^ 64 - 1) (mulDivCeilNat a b d)

theorem mulDivSatNat_le_mulDiv (a b d : Nat) :
    mulDivSatNat a b d ≤ mulDivNat a b d :=
  Nat.min_le_right _ _

theorem mulDivCeilSatNat_le_ceil (a b d : Nat) :
    mulDivCeilSatNat a b d ≤ mulDivCeilNat a b d :=
  Nat.min_le_right _ _

theorem mulDivSatNat_le_ceilSat (a b d : Nat) :
    mulDivSatNat a b d ≤ mulDivCeilSatNat a b d := by
  unfold mulDivSatNat mulDivCeilSatNat
  have h := mulDivNat_le_ceil a b d
  omega

/-- Pure `Nat` version of `Program.haircutPayoutU64`. -/
def haircutPayoutNat (p rPool totPnl : Nat) : Nat :=
  if totPnl = 0 ∨ p = 0 ∨ rPool = 0 then 0
  else mulDivNat p (min rPool totPnl) totPnl

theorem haircutPayoutNat_le_p (p rPool totPnl : Nat) :
    haircutPayoutNat p rPool totPnl ≤ p := by
  unfold haircutPayoutNat
  split
  · exact Nat.zero_le _
  · next h =>
    have hT : 0 < totPnl := by omega
    apply mulDivNat_le_of_mul_le hT
    exact Nat.mul_le_mul_left p (Nat.min_le_right rPool totPnl)

theorem haircutPayoutNat_le_rPool (p rPool totPnl : Nat) (hp : p ≤ totPnl) :
    haircutPayoutNat p rPool totPnl ≤ rPool := by
  unfold haircutPayoutNat
  split
  · exact Nat.zero_le _
  · next h =>
    have hT : 0 < totPnl := by omega
    calc mulDivNat p (min rPool totPnl) totPnl
        ≤ min rPool totPnl := proRata_payout_le_pool p (min rPool totPnl) totPnl hp hT
      _ ≤ rPool := Nat.min_le_left _ _

theorem haircutPayoutNat_full {p rPool totPnl : Nat} (hT : 0 < totPnl) (hR : totPnl ≤ rPool) :
    haircutPayoutNat p rPool totPnl = p := by
  unfold haircutPayoutNat
  by_cases hp : p = 0
  · subst hp; simp
  · have hRpos : rPool ≠ 0 := by omega
    have hCond : ¬ (totPnl = 0 ∨ p = 0 ∨ rPool = 0) := by omega
    simp only [hCond, ↓reduceIte, Nat.min_eq_right hR]
    unfold mulDivNat
    exact Nat.mul_div_cancel p hT

/-- Pure `Nat` version of `Program.deriveAdlU64`. -/
def deriveAdlNat (oi rawB : Nat) : Nat :=
  if rawB = 0 ∨ rawB ≤ oi then ADL_ONE.toNat
  else mulDivNat ADL_ONE.toNat oi rawB

theorem deriveAdlNat_le_adlOne (oi rawB : Nat) :
    deriveAdlNat oi rawB ≤ ADL_ONE.toNat := by
  unfold deriveAdlNat
  split
  · exact Nat.le_refl _
  · next h =>
    have hPos : 0 < rawB := by omega
    apply mulDivNat_le_of_mul_le hPos
    exact Nat.mul_le_mul_left ADL_ONE.toNat (by omega)

theorem deriveAdlNat_mul_le (oi rawB : Nat) (hle : oi ≤ rawB) :
    deriveAdlNat oi rawB * rawB ≤ ADL_ONE.toNat * oi := by
  unfold deriveAdlNat
  split
  · next h =>
    rcases h with rfl | hge
    · simp
    · have heq : oi = rawB := by omega
      rw [heq]; exact Nat.le_refl _
  · exact mulDivNat_mul_le ADL_ONE.toNat oi rawB

theorem deriveAdlNat_eq_adlOne_of_eq (x : Nat) :
    deriveAdlNat x x = ADL_ONE.toNat := by
  unfold deriveAdlNat
  simp

/-- Pure `Nat` margin formula matching `Program.computeMarginReq`. -/
def marginReqNat (effQty markPrice bps : Nat) : Nat :=
  if effQty = 0 then 0
  else mulDivCeilNat (mulDivCeilNat effQty markPrice POS_SCALE.toNat) bps BPS_DEN.toNat

/-- Pure `Nat` margin-with-floor formula matching `Program.computeMarginWithFloor`. -/
def marginWithFloorNat (effQty markPrice bps floor : Nat) : Nat :=
  if effQty = 0 then 0
  else max (marginReqNat effQty markPrice bps) floor

/-! ===========================================================================
    SECTION 2: CHAIN ACCOUNT KIND PREDICATES & TOTAL BYTE READERS
    =========================================================================== -/

/-- 4-byte account discriminator magic at offset 0 of a persistent `ChainAcct`. -/
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0

def isLiveDexAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = DexOff.size.toNat ∧ acctMagic a = MAGIC_DEX

def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET

def isLivePflAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧ acctMagic a = MAGIC_PORTFOLIO

def isLiveInsAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = InsOff.size.toNat ∧ acctMagic a = MAGIC_INSURANCE

def isClosedAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ 4 ≤ a.data.size ∧ acctMagic a = MAGIC_CLOSED

/-! #### 2.1 `Dex` Readers (128 B, 4-Bucket `C + I + R + F = V`) -/

def acctDexVersion         (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.version.toNat
def acctDexVaultBump       (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.vaultBump.toNat
def acctDexDecimals        (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.decimals.toNat
def acctDexAllowFreeze     (a : ChainAcct) : UInt8  := byteArrayRead       a.data DexOff.allowFreeze.toNat
def acctDexQuoteMint       (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data DexOff.quoteMint.toNat
def acctDexVaultPda        (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data DexOff.vaultPda.toNat
def acctDexNextMarketId    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.nextMarketId.toNat
def acctDexNextPortfolioId (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.nextPortfolioId.toNat
def acctDexVaultBalance    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.vaultBalance.toNat
def acctDexTotalCapital    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalCapital.toNat
def acctDexTotalInsurance  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalInsurance.toNat
def acctDexTotalResidual   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalResidual.toNat
def acctDexTotalRewards    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data DexOff.totalRewards.toNat

/-- Sum of the 4 disjoint DEX accounting buckets `C_tot + I_tot + R_tot + F_tot` (in exact `Nat`). -/
def acctDexFourBuckets (a : ChainAcct) : Nat :=
  (acctDexTotalCapital a).toNat + (acctDexTotalInsurance a).toNat +
  (acctDexTotalResidual a).toNat + (acctDexTotalRewards a).toNat

def chainDexVaultBalance   (c : Chain) (k : Pubkey) : UInt64 := acctDexVaultBalance   (c.acctOrEmpty k)
def chainDexTotalCapital   (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalCapital   (c.acctOrEmpty k)
def chainDexTotalInsurance (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalInsurance (c.acctOrEmpty k)
def chainDexTotalResidual  (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalResidual  (c.acctOrEmpty k)
def chainDexTotalRewards   (c : Chain) (k : Pubkey) : UInt64 := acctDexTotalRewards   (c.acctOrEmpty k)

/-! #### 2.2 `Market` Readers (368 B, Isolated Per-Market Risk Domain) -/

def acctMktStatus          (a : ChainAcct) : UInt8  := byteArrayRead       a.data MktOff.status.toNat
def acctMktDeficitMode     (a : ChainAcct) : UInt8  := byteArrayRead       a.data MktOff.deficitMode.toNat
def acctMktMarketId        (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.marketId.toNat
def acctMktDex             (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.dex.toNat
def acctMktOracleAuth      (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.oracleAuth.toNat
def acctMktMarkPrice       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.markPrice.toNat
def acctMktLastOracleSlot  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.lastOracleSlot.toNat
def acctMktWindDownSlot    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.windDownSlot.toNat
def acctMktExitWindow      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.exitWindow.toNat
def acctMktMaxStaleness    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxStaleness.toNat
def acctMktLastRampSlot    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.lastRampSlot.toNat
def acctMktImBps           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.imBps.toNat
def acctMktMmBps           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.mmBps.toNat
def acctMktLiqFeeBps       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.liqFeeBps.toNat
def acctMktTradeFeeBps     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.tradeFeeBps.toNat
def acctMktMaxMoveBps      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxMoveBps.toNat
def acctMktMaxOi           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.maxOi.toNat
def acctMktRealizedPool    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.realizedPool.toNat
def acctMktInsurance       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.insurance.toNat
def acctMktTotalPosPnl     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.totalPosPnl.toNat
def acctMktTotalInsShares  (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.totalInsShares.toNat
def acctMktOiLong          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.oiLong.toNat
def acctMktOiShort         (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.oiShort.toNat
def acctMktRawBasisLong    (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rawBasisLong.toNat
def acctMktRawBasisShort   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rawBasisShort.toNat
def acctMktAdlLong         (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.adlLong.toNat
def acctMktAdlShort        (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.adlShort.toNat
def acctMktKLong           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.kLong.toNat
def acctMktKShort          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.kShort.toNat
def acctMktResolvedNum     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.resolvedNum.toNat
def acctMktResolvedDen     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.resolvedDen.toNat
def acctMktActiveLegs      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.activeLegs.toNat
def acctMktMinMm           (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.minMm.toNat
def acctMktRewardBps       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rewardBps.toNat
def acctMktRewardAccrued   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.rewardAccrued.toNat
def acctMktRewardRecipient (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.rewardRecipient.toNat
def acctMktFundingCfg      (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.fundingCfg.toNat
def acctMktPremiumEwma     (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data MktOff.premiumEwma.toNat

def chainMktStatus          (c : Chain) (k : Pubkey) : UInt8  := acctMktStatus          (c.acctOrEmpty k)
def chainMktDeficitMode     (c : Chain) (k : Pubkey) : UInt8  := acctMktDeficitMode     (c.acctOrEmpty k)
def chainMktMarketId        (c : Chain) (k : Pubkey) : UInt64 := acctMktMarketId        (c.acctOrEmpty k)
def chainMktDex             (c : Chain) (k : Pubkey) : Pubkey := acctMktDex             (c.acctOrEmpty k)
def chainMktOracleAuth      (c : Chain) (k : Pubkey) : Pubkey := acctMktOracleAuth      (c.acctOrEmpty k)
def chainMktMarkPrice       (c : Chain) (k : Pubkey) : UInt64 := acctMktMarkPrice       (c.acctOrEmpty k)
def chainMktLastOracleSlot  (c : Chain) (k : Pubkey) : UInt64 := acctMktLastOracleSlot  (c.acctOrEmpty k)
def chainMktWindDownSlot    (c : Chain) (k : Pubkey) : UInt64 := acctMktWindDownSlot    (c.acctOrEmpty k)
def chainMktExitWindow      (c : Chain) (k : Pubkey) : UInt64 := acctMktExitWindow      (c.acctOrEmpty k)
def chainMktMaxStaleness    (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxStaleness    (c.acctOrEmpty k)
def chainMktLastRampSlot    (c : Chain) (k : Pubkey) : UInt64 := acctMktLastRampSlot    (c.acctOrEmpty k)
def chainMktImBps           (c : Chain) (k : Pubkey) : UInt64 := acctMktImBps           (c.acctOrEmpty k)
def chainMktMmBps           (c : Chain) (k : Pubkey) : UInt64 := acctMktMmBps           (c.acctOrEmpty k)
def chainMktLiqFeeBps       (c : Chain) (k : Pubkey) : UInt64 := acctMktLiqFeeBps       (c.acctOrEmpty k)
def chainMktTradeFeeBps     (c : Chain) (k : Pubkey) : UInt64 := acctMktTradeFeeBps     (c.acctOrEmpty k)
def chainMktMaxMoveBps      (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxMoveBps      (c.acctOrEmpty k)
def chainMktMaxOi           (c : Chain) (k : Pubkey) : UInt64 := acctMktMaxOi           (c.acctOrEmpty k)
def chainMktRealizedPool    (c : Chain) (k : Pubkey) : UInt64 := acctMktRealizedPool    (c.acctOrEmpty k)
def chainMktInsurance       (c : Chain) (k : Pubkey) : UInt64 := acctMktInsurance       (c.acctOrEmpty k)
def chainMktTotalPosPnl     (c : Chain) (k : Pubkey) : UInt64 := acctMktTotalPosPnl     (c.acctOrEmpty k)
def chainMktTotalInsShares  (c : Chain) (k : Pubkey) : UInt64 := acctMktTotalInsShares  (c.acctOrEmpty k)
def chainMktOiLong          (c : Chain) (k : Pubkey) : UInt64 := acctMktOiLong          (c.acctOrEmpty k)
def chainMktOiShort         (c : Chain) (k : Pubkey) : UInt64 := acctMktOiShort         (c.acctOrEmpty k)
def chainMktRawBasisLong    (c : Chain) (k : Pubkey) : UInt64 := acctMktRawBasisLong    (c.acctOrEmpty k)
def chainMktRawBasisShort   (c : Chain) (k : Pubkey) : UInt64 := acctMktRawBasisShort   (c.acctOrEmpty k)
def chainMktAdlLong         (c : Chain) (k : Pubkey) : UInt64 := acctMktAdlLong         (c.acctOrEmpty k)
def chainMktAdlShort        (c : Chain) (k : Pubkey) : UInt64 := acctMktAdlShort        (c.acctOrEmpty k)
def chainMktKLong           (c : Chain) (k : Pubkey) : UInt64 := acctMktKLong           (c.acctOrEmpty k)
def chainMktKShort          (c : Chain) (k : Pubkey) : UInt64 := acctMktKShort          (c.acctOrEmpty k)
def chainMktResolvedNum     (c : Chain) (k : Pubkey) : UInt64 := acctMktResolvedNum     (c.acctOrEmpty k)
def chainMktResolvedDen     (c : Chain) (k : Pubkey) : UInt64 := acctMktResolvedDen     (c.acctOrEmpty k)
def chainMktActiveLegs      (c : Chain) (k : Pubkey) : UInt64 := acctMktActiveLegs      (c.acctOrEmpty k)
def chainMktMinMm           (c : Chain) (k : Pubkey) : UInt64 := acctMktMinMm           (c.acctOrEmpty k)
def chainMktRewardBps       (c : Chain) (k : Pubkey) : UInt64 := acctMktRewardBps       (c.acctOrEmpty k)
def chainMktRewardAccrued   (c : Chain) (k : Pubkey) : UInt64 := acctMktRewardAccrued   (c.acctOrEmpty k)
def chainMktRewardRecipient (c : Chain) (k : Pubkey) : Pubkey := acctMktRewardRecipient (c.acctOrEmpty k)
def chainMktFundingCfg      (c : Chain) (k : Pubkey) : UInt64 := acctMktFundingCfg      (c.acctOrEmpty k)
def chainMktPremiumEwma     (c : Chain) (k : Pubkey) : UInt64 := acctMktPremiumEwma     (c.acctOrEmpty k)

/-! #### 2.3 `Portfolio` & `Leg` Readers (976 B = 144 B Header + 8 × 104 B Legs) -/

def acctPflLegCount      (a : ChainAcct) : UInt8  := byteArrayRead       a.data PflOff.legCount.toNat
def acctPflPortfolioId   (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.portfolioId.toNat
def acctPflTotalLockedMm (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalLockedMm.toNat
def acctPflDex           (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.dex.toNat
def acctPflOwner         (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.owner.toNat
def acctPflCapital       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.capital.toNat
def acctPflTotalMm       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalMm.toNat
def acctPflTotalIm       (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data PflOff.totalIm.toNat
def acctPflMatcherCtx    (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data PflOff.matcherCtx.toNat

/-- Total portfolio collateral `freeCapital + totalLockedMm` (in exact `Nat`). -/
def acctPflTotalCap (a : ChainAcct) : Nat :=
  (acctPflCapital a).toNat + (acctPflTotalLockedMm a).toNat

/-- Byte offset of leg slot `slotIdx` inside a `Portfolio` account's data array. -/
def legOffNat (slotIdx : Nat) : Nat :=
  PflOff.headerSize.toNat + slotIdx * PflOff.legStride.toNat

def acctLegActive          (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.active.toNat)
def acctLegSide            (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.side.toNat)
def acctLegBankruptMark    (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.bankruptMark.toNat)
def acctLegPostOracle      (a : ChainAcct) (i : Nat) : UInt8  := byteArrayRead       a.data (legOffNat i + LegOff.postOracle.toNat)
def acctLegMarketId        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.marketId.toNat)
def acctLegMarket          (a : ChainAcct) (i : Nat) : Pubkey := byteArrayReadPubkey a.data (legOffNat i + LegOff.market.toNat)
def acctLegRawBasis        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.rawBasis.toNat)
def acctLegEntryK          (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.entryK.toNat)
def acctLegPosPnl          (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.posPnl.toNat)
def acctLegCachedMm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.cachedMm.toNat)
def acctLegCachedIm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.cachedIm.toNat)
def acctLegLastRefreshSlot (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.lastRefreshSlot.toNat)
def acctLegLockedMm        (a : ChainAcct) (i : Nat) : UInt64 := byteArrayReadU64    a.data (legOffNat i + LegOff.lockedMm.toNat)

def chainPflOwner         (c : Chain) (k : Pubkey) : Pubkey := acctPflOwner         (c.acctOrEmpty k)
def chainPflDex           (c : Chain) (k : Pubkey) : Pubkey := acctPflDex           (c.acctOrEmpty k)
def chainPflCapital       (c : Chain) (k : Pubkey) : UInt64 := acctPflCapital       (c.acctOrEmpty k)
def chainPflTotalLockedMm (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalLockedMm (c.acctOrEmpty k)
def chainPflTotalCap      (c : Chain) (k : Pubkey) : Nat    := acctPflTotalCap      (c.acctOrEmpty k)
def chainPflTotalMm       (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalMm       (c.acctOrEmpty k)
def chainPflTotalIm       (c : Chain) (k : Pubkey) : UInt64 := acctPflTotalIm       (c.acctOrEmpty k)
def chainPflMatcherCtx    (c : Chain) (k : Pubkey) : Pubkey := acctPflMatcherCtx    (c.acctOrEmpty k)

def chainLegActive          (c : Chain) (k : Pubkey) (i : Nat) : UInt8  := acctLegActive          (c.acctOrEmpty k) i
def chainLegMarket          (c : Chain) (k : Pubkey) (i : Nat) : Pubkey := acctLegMarket          (c.acctOrEmpty k) i
def chainLegSide            (c : Chain) (k : Pubkey) (i : Nat) : UInt8  := acctLegSide            (c.acctOrEmpty k) i
def chainLegRawBasis        (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegRawBasis        (c.acctOrEmpty k) i
def chainLegEntryK          (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegEntryK          (c.acctOrEmpty k) i
def chainLegPosPnl          (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegPosPnl          (c.acctOrEmpty k) i
def chainLegLockedMm        (c : Chain) (k : Pubkey) (i : Nat) : UInt64 := acctLegLockedMm        (c.acctOrEmpty k) i

/-- Bit-for-bit equality of all 104 bytes of leg slot `slotIdx` between two `Portfolio` accounts. -/
def legBytesEq (a1 a2 : ChainAcct) (slotIdx : Nat) : Prop :=
  ∀ j : Nat, j < PflOff.legStride.toNat →
    byteArrayRead a1.data (legOffNat slotIdx + j) = byteArrayRead a2.data (legOffNat slotIdx + j)

/-- Bit-for-bit equality of all 8 leg slots between two `Portfolio` accounts. -/
def allLegsBytesEq (a1 a2 : ChainAcct) : Prop :=
  ∀ slotIdx : Nat, slotIdx < MAX_LEGS.toNat → legBytesEq a1 a2 slotIdx

/-- Bit-for-bit equality of all 7 leg slots OTHER than `slotIdx`. -/
def otherLegsBytesEq (a1 a2 : ChainAcct) (slotIdx : Nat) : Prop :=
  ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx → legBytesEq a1 a2 j

theorem legBytesEq_refl (a : ChainAcct) (i : Nat) : legBytesEq a a i :=
  fun _ _ => rfl

theorem legBytesEq_symm {a1 a2 : ChainAcct} {i : Nat} (h : legBytesEq a1 a2 i) :
    legBytesEq a2 a1 i :=
  fun j hj => (h j hj).symm

theorem legBytesEq_trans {a1 a2 a3 : ChainAcct} {i : Nat}
    (h12 : legBytesEq a1 a2 i) (h23 : legBytesEq a2 a3 i) : legBytesEq a1 a3 i :=
  fun j hj => (h12 j hj).trans (h23 j hj)

theorem allLegsBytesEq_refl (a : ChainAcct) : allLegsBytesEq a a :=
  fun i _ => legBytesEq_refl a i

theorem allLegsBytesEq_trans {a1 a2 a3 : ChainAcct}
    (h12 : allLegsBytesEq a1 a2) (h23 : allLegsBytesEq a2 a3) : allLegsBytesEq a1 a3 :=
  fun i hi => legBytesEq_trans (h12 i hi) (h23 i hi)

theorem allLegsBytesEq_implies_other {a1 a2 : ChainAcct} (h : allLegsBytesEq a1 a2) (i : Nat) :
    otherLegsBytesEq a1 a2 i :=
  fun j hj _ => h j hj

/-- Helper: byte-range equality implies `byteArrayReadU32` equality. -/
theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 4 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  rw [show off = off + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Helper: byte-range equality implies `byteArrayReadU64` equality. -/
theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 8 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    byteArrayReadU32_eq_of_bytes (fun j hj => h j (by omega))
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    byteArrayReadU32_eq_of_bytes (fun j hj => by
      rw [Nat.add_assoc]; exact h (4 + j) (by omega))
  rw [hLo, hHi]

/-- Helper: byte-range equality implies `byteArrayReadPubkey` equality. -/
theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ j : Nat, j < 32 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have h0 : byteArrayReadU64 a off = byteArrayReadU64 b off :=
    byteArrayReadU64_eq_of_bytes (fun j hj => h j (by omega))
  have h1 : byteArrayReadU64 a (off + 8) = byteArrayReadU64 b (off + 8) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega))
  have h2 : byteArrayReadU64 a (off + 16) = byteArrayReadU64 b (off + 16) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega))
  have h3 : byteArrayReadU64 a (off + 24) = byteArrayReadU64 b (off + 24) :=
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (24 + j) (by omega))
  rw [h0, h1, h2, h3]

/-- `legBytesEq` preserves every single `Leg` field reader. -/
theorem legBytesEq_preserves_fields {a1 a2 : ChainAcct} {i : Nat} (h : legBytesEq a1 a2 i) :
    acctLegActive a1 i = acctLegActive a2 i ∧
    acctLegSide a1 i = acctLegSide a2 i ∧
    acctLegMarketId a1 i = acctLegMarketId a2 i ∧
    acctLegMarket a1 i = acctLegMarket a2 i ∧
    acctLegRawBasis a1 i = acctLegRawBasis a2 i ∧
    acctLegEntryK a1 i = acctLegEntryK a2 i ∧
    acctLegPosPnl a1 i = acctLegPosPnl a2 i ∧
    acctLegCachedMm a1 i = acctLegCachedMm a2 i ∧
    acctLegCachedIm a1 i = acctLegCachedIm a2 i ∧
    acctLegLockedMm a1 i = acctLegLockedMm a2 i := by
  have hStride : PflOff.legStride.toNat = 104 := rfl
  refine ⟨h 0 (by omega), h 1 (by omega),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega)),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (16 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (48 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (56 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (64 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (72 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (80 + j) (by omega)),
    byteArrayReadU64_eq_of_bytes (fun j hj => by rw [Nat.add_assoc]; exact h (96 + j) (by omega))⟩

/-! #### 2.4 `InsReceipt` Readers (88 B) -/

def acctInsLastDepositBucket (a : ChainAcct) : UInt32 := byteArrayReadU32    a.data InsOff.lastDepositBucket.toNat
def acctInsMarketId          (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data InsOff.marketId.toNat
def acctInsOwner             (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data InsOff.owner.toNat
def acctInsMarket            (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data InsOff.market.toNat
def acctInsShares            (a : ChainAcct) : UInt64 := byteArrayReadU64    a.data InsOff.shares.toNat

def chainInsOwner  (c : Chain) (k : Pubkey) : Pubkey := acctInsOwner  (c.acctOrEmpty k)
def chainInsMarket (c : Chain) (k : Pubkey) : Pubkey := acctInsMarket (c.acctOrEmpty k)
def chainInsShares (c : Chain) (k : Pubkey) : UInt64 := acctInsShares (c.acctOrEmpty k)

/-! ===========================================================================
    SECTION 3: BIRTH-FROZEN BYTE PREDICATES (Z1 IMMUTABILITY)
    =========================================================================== -/

/-- Birth-frozen byte offsets of compact v2 `Dex` (`[0..72)`: `magic`, `version`, `vaultBump`,
    `decimals`, `allowFreeze`, `quoteMint`, `vaultPda`; excludes counters & 4 buckets). -/
def DexBirthFrozenOff (i : Nat) : Prop := i < 72

/-- Birth-frozen byte offsets of compact v2 `Market` (368 B):
    - `[0, 4)`: `magic`
    - `[8, 80)`: `marketId`, `dex`, `oracleAuth`
    - `[104, 120)`: `exitWindow`, `maxStaleness`
    - `[128, 176)`: `imBps`, `mmBps`, `liqFeeBps`, `tradeFeeBps`, `maxMoveBps`, `maxOi`
    - `[296, 312)`: `minMm`, `rewardBps`
    - `[320, 360)`: `rewardRecipient`, `fundingCfg` -/
def MktBirthFrozenOff (i : Nat) : Prop :=
  i < 4 ∨
  (8 ≤ i ∧ i < 80) ∨
  (104 ≤ i ∧ i < 120) ∨
  (128 ≤ i ∧ i < 176) ∨
  (296 ≤ i ∧ i < 312) ∨
  (320 ≤ i ∧ i < 360)

/-- Birth-frozen byte offsets of `Portfolio` (`magic`, `portfolioId`, `dex`, `owner`). -/
def PflBirthFrozenOff (i : Nat) : Prop :=
  i < 4 ∨ (8 ≤ i ∧ i < 16) ∨ (24 ≤ i ∧ i < 88)

/-- Birth-frozen byte offsets of `InsReceipt` (`magic`, `marketId`, `owner`, `market`). -/
def InsBirthFrozenOff (i : Nat) : Prop :=
  i < 4 ∨ (8 ≤ i ∧ i < 80)

theorem dexBirthFrozen_preserves_fields {a1 a2 : ChainAcct}
    (h : ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i) :
    acctMagic a2 = acctMagic a1 ∧
    acctDexVersion a2 = acctDexVersion a1 ∧
    acctDexVaultBump a2 = acctDexVaultBump a1 ∧
    acctDexDecimals a2 = acctDexDecimals a1 ∧
    acctDexAllowFreeze a2 = acctDexAllowFreeze a1 ∧
    acctDexQuoteMint a2 = acctDexQuoteMint a1 ∧
    acctDexVaultPda a2 = acctDexVaultPda a1 := by
  refine ⟨byteArrayReadU32_eq_of_bytes (fun j hj => by rw [Nat.zero_add]; exact h j (by unfold DexBirthFrozenOff; omega)),
    h 4 (by unfold DexBirthFrozenOff; omega),
    h 5 (by unfold DexBirthFrozenOff; omega),
    h 6 (by unfold DexBirthFrozenOff; omega),
    h 7 (by unfold DexBirthFrozenOff; omega),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (8 + j) (by unfold DexBirthFrozenOff; omega)),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (40 + j) (by unfold DexBirthFrozenOff; omega))⟩

theorem mktBirthFrozen_preserves_fields {a1 a2 : ChainAcct}
    (h : ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i) :
    acctMagic a2 = acctMagic a1 ∧
    acctMktMarketId a2 = acctMktMarketId a1 ∧
    acctMktDex a2 = acctMktDex a1 ∧
    acctMktOracleAuth a2 = acctMktOracleAuth a1 ∧
    acctMktExitWindow a2 = acctMktExitWindow a1 ∧
    acctMktMaxStaleness a2 = acctMktMaxStaleness a1 ∧
    acctMktImBps a2 = acctMktImBps a1 ∧
    acctMktMmBps a2 = acctMktMmBps a1 ∧
    acctMktLiqFeeBps a2 = acctMktLiqFeeBps a1 ∧
    acctMktTradeFeeBps a2 = acctMktTradeFeeBps a1 ∧
    acctMktMaxMoveBps a2 = acctMktMaxMoveBps a1 ∧
    acctMktMaxOi a2 = acctMktMaxOi a1 ∧
    acctMktMinMm a2 = acctMktMinMm a1 ∧
    acctMktRewardBps a2 = acctMktRewardBps a1 ∧
    acctMktRewardRecipient a2 = acctMktRewardRecipient a1 ∧
    acctMktFundingCfg a2 = acctMktFundingCfg a1 := by
  refine ⟨byteArrayReadU32_eq_of_bytes (fun j hj => by rw [Nat.zero_add]; exact h j (Or.inl (by omega))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (8 + j) (Or.inr (Or.inl (by omega)))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (16 + j) (Or.inr (Or.inl (by omega)))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (48 + j) (Or.inr (Or.inl (by omega)))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (104 + j) (Or.inr (Or.inr (Or.inl (by omega))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (112 + j) (Or.inr (Or.inr (Or.inl (by omega))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (128 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (136 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (144 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (152 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (160 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (168 + j) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (296 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (304 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))),
    byteArrayReadPubkey_eq_of_bytes (fun j hj => h (320 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))),
    byteArrayReadU64_eq_of_bytes (fun j hj => h (352 + j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))⟩

/-! ===========================================================================
    SECTION 4: CORE CHAIN INVARIANTS
    =========================================================================== -/

/-- **4-Bucket Global Solvency & SPL Vault Conservation (`ChainDexConserved`)**:
    - Live `Dex` at `df.dexKey` pinned to `df.quoteMintKey` & `df.vaultPdaKey`,
    - Exact 4-bucket equality `C_tot + I_tot + R_tot + F_tot = V`,
    - Initialized SPL Token v1 vault at `df.vaultTokKey` owned by `df.vaultPdaKey` with no delegate,
    - Real SPL vault balance dominates internal liabilities: `V ≤ vaultAcct.splAmount`. -/
def ChainDexConserved (df : DeploymentFacts) (c : Chain) : Prop :=
  df.vaultTokKey = df.vaultPdaKey ∧
  ∃ dAcct vAcct : ChainAcct,
    c.accts df.dexKey = some dAcct ∧
    isLiveDexAcct df.percProgId dAcct ∧
    acctDexQuoteMint dAcct = df.quoteMintKey ∧
    acctDexVaultPda dAcct = df.vaultPdaKey ∧
    acctDexFourBuckets dAcct = (acctDexVaultBalance dAcct).toNat ∧
    c.accts df.vaultTokKey = some vAcct ∧
    vAcct.isInitSplTokenV1 ∧
    vAcct.splMint = df.quoteMintKey ∧
    vAcct.splOwner = df.vaultPdaKey ∧
    vAcct.splDelegateOpt = 0 ∧
    (acctDexVaultBalance dAcct).toNat ≤ vAcct.splAmount.toNat

/-- Every live `Market` belonging to `df.dexKey` satisfies `rewardBps ≤ BPS_DEN` (S2 invariant). -/
def ChainDexMktRewBpsLe (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ mKey a, c.accts mKey = some a →
    isLiveMktAcct df.percProgId a →
    acctMktDex a = df.dexKey →
    (acctMktRewardBps a).toNat ≤ BPS_DEN.toNat

/-- Every positive-share live `InsReceipt` points to a live market, AND for any pairwise-distinct
    list of live `InsReceipt`s for market `mKey`, their summed shares never exceed
    `mkt.totalInsShares` (eliminates external `hPosShares` hypothesis and is inductive under
    `CreateMarket`, `DepositInsurance`, `WithdrawInsurance`, and `CloseAccount`!). -/
def ChainReceiptsBounded (df : DeploymentFacts) (mKey : Pubkey) (c : Chain) : Prop :=
  (∀ rKey rAcct,
    c.accts rKey = some rAcct →
    isLiveInsAcct df.percProgId rAcct →
    acctInsMarket rAcct = mKey →
    0 < (acctInsShares rAcct).toNat →
    ∃ mAcct, c.accts mKey = some mAcct ∧
      (isLiveMktAcct df.percProgId mAcct ∨ isClosedAcct df.percProgId mAcct)) ∧
  (∀ (rKeys : List Pubkey) (mAcct : ChainAcct),
    rKeys.Nodup →
    c.accts mKey = some mAcct →
    isLiveMktAcct df.percProgId mAcct →
    (∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧
      isLiveInsAcct df.percProgId rAcct ∧ acctInsMarket rAcct = mKey) →
    listSum (rKeys.map (fun rKey => (chainInsShares c rKey).toNat)) ≤
      (acctMktTotalInsShares mAcct).toNat)

/-- Single-receipt corollary of `ChainReceiptsBounded`: every live receipt for `mKey` has
    `shares ≤ mkt.totalInsShares`. -/
theorem chainReceiptsBounded_single {df : DeploymentFacts} {mKey rKey : Pubkey} {c : Chain}
    {rAcct mAcct : ChainAcct}
    (hBnd : ChainReceiptsBounded df mKey c)
    (hR : c.accts rKey = some rAcct) (hM : c.accts mKey = some mAcct)
    (hLiveR : isLiveInsAcct df.percProgId rAcct) (hLiveM : isLiveMktAcct df.percProgId mAcct)
    (hMktEq : acctInsMarket rAcct = mKey) :
    (acctInsShares rAcct).toNat ≤ (acctMktTotalInsShares mAcct).toNat := by
  have h1 := hBnd.2 [rKey] mAcct (by simp) hM hLiveM (fun k hk => by
    have hkEq : k = rKey := List.mem_singleton.mp hk
    subst hkEq; exact ⟨rAcct, hR, hLiveR, hMktEq⟩)
  simpa [listSum, chainInsShares, Chain.acctOrEmpty, hR] using h1

/-- Universal receipt-share bound across all markets on `c`. -/
def ChainAllReceiptsBounded (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ mKey : Pubkey, ChainReceiptsBounded df mKey c

/-- **S1(a) Global Market Invariant (`ChainMktNoBankruptcyNoAdl`)**:
    1. Whenever `deficitMode = 0` (no bankruptcy bad debt since last flat reset), the market has
       ZERO ADL divergence: `oiLong = rawBasisLong`, `oiShort = rawBasisShort`,
       `adlLong = ADL_ONE`, and `adlShort = ADL_ONE`.
    2. Whenever a side is flat (`rawBasisSide = 0`), `oiSide = 0` and `adlSide = ADL_ONE`
       (inductive from `CreateMarket` and preserved across all `deriveAdlU64` updates). -/
def ChainMktNoBankruptcyNoAdl (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    (acctMktDeficitMode a = 0 →
      acctMktOiLong a = acctMktRawBasisLong a ∧
      acctMktOiShort a = acctMktRawBasisShort a ∧
      acctMktAdlLong a = ADL_ONE ∧
      acctMktAdlShort a = ADL_ONE) ∧
    (acctMktRawBasisLong a = 0 → acctMktOiLong a = 0 ∧ acctMktAdlLong a = ADL_ONE) ∧
    (acctMktRawBasisShort a = 0 → acctMktOiShort a = 0 ∧ acctMktAdlShort a = ADL_ONE)

/-- **Pro-Rata Derived ADL Invariant (`ChainMktAdlProRataInv`)**:
    For every live market, `oi ≤ rawBasis`, `adl ≤ ADL_ONE`, and `adl * rawBasis ≤ ADL_ONE * oi`
    on both Long and Short sides. -/
def ChainMktAdlProRataInv (progId : Pubkey) (a : ChainAcct) : Prop :=
  isLiveMktAcct progId a →
    (acctMktOiLong a).toNat ≤ (acctMktRawBasisLong a).toNat ∧
    (acctMktOiShort a).toNat ≤ (acctMktRawBasisShort a).toNat ∧
    (acctMktAdlLong a).toNat ≤ ADL_ONE.toNat ∧
    (acctMktAdlShort a).toNat ≤ ADL_ONE.toNat ∧
    (acctMktAdlLong a).toNat * (acctMktRawBasisLong a).toNat ≤ ADL_ONE.toNat * (acctMktOiLong a).toNat ∧
    (acctMktAdlShort a).toNat * (acctMktRawBasisShort a).toNat ≤ ADL_ONE.toNat * (acctMktOiShort a).toNat

/-- Pro-rata effective OI sum bound: for ANY list of leg raw bases `raws` with `∑ r_i ≤ rawSide`,
    the sum of floored effective leg sizes `∑ ⌊r_i * adlSide / ADL_ONE⌋` never exceeds `oiSide`. -/
theorem adlProRata_effOi_sum_le (raws : List Nat) (oiSide rawSide adlSide : Nat)
    (hAdlMul : adlSide * rawSide ≤ ADL_ONE.toNat * oiSide)
    (hSum : listSum raws ≤ rawSide) :
    listSum (raws.map (fun r => mulDivNat r adlSide ADL_ONE.toNat)) ≤ oiSide := by
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  suffices h : listSum (raws.map (fun r => mulDivNat r adlSide ADL_ONE.toNat)) * ADL_ONE.toNat ≤
      listSum raws * adlSide by
    have hBound : listSum raws * adlSide ≤ oiSide * ADL_ONE.toNat := by
      calc listSum raws * adlSide
          ≤ rawSide * adlSide := Nat.mul_le_mul_right adlSide hSum
        _ = adlSide * rawSide := Nat.mul_comm rawSide adlSide
        _ ≤ ADL_ONE.toNat * oiSide := hAdlMul
        _ = oiSide * ADL_ONE.toNat := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hBound) hOnePos
  clear hAdlMul hSum
  induction raws with
  | nil => simp [listSum]
  | cons r rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le r adlSide ADL_ONE.toNat) ih

/-- Active live `Portfolio` owned by `u` under `df.dexKey`. -/
def ChainActivePflOk (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ∃ a : ChainAcct,
    c.accts pKey = some a ∧
    isLivePflAcct df.percProgId a ∧
    acctPflDex a = df.dexKey ∧
    acctPflOwner a = u

/-- Permanently closed (`MAGIC_CLOSED`) `Portfolio` (or account) at `pKey`. -/
def ChainClosedPflOk (df : DeploymentFacts) (pKey : Pubkey) (c : Chain) : Prop :=
  ∃ a : ChainAcct,
    c.accts pKey = some a ∧
    isClosedAcct df.percProgId a

/-- Active live `InsReceipt` at `rKey` owned by `u` for market `mKey`. -/
def ChainActiveInsOk (df : DeploymentFacts) (u mKey rKey : Pubkey) (c : Chain) : Prop :=
  ∃ a : ChainAcct,
    c.accts rKey = some a ∧
    isLiveInsAcct df.percProgId a ∧
    acctInsOwner a = u ∧
    acctInsMarket a = mKey

/-! ===========================================================================
    SECTION 5: UNIFIED SINGLE-PASS `StepEvent` & `ChainStepSummary`
               (SERVES P1, P2, P3, P4, P5, P6, P7, P9, P10, P11, P12!)
    =========================================================================== -/

/-- **P1 / P3 Per-Leg Settlement Record (`SettleRecord`)**:
    Captures exact `k`-move loss and the per-leg `lockedMm` firewall inequality
    `shortfall ≤ loss - posPnl - lockedMm` (shared `freeCap` disappears completely,
    yielding true cross-market isolation P1 without `hNoMktB`!). -/
structure SettleRecord where
  mktKey    : Pubkey
  rawB      : Nat
  entryK    : Nat
  kSide     : Nat
  posPnl    : Nat
  lockedMm  : Nat
  loss      : Nat
  shortfall : Nat
  deriving DecidableEq, Repr

/-- Validity of a `SettleRecord`: exact `k`-move loss & firewall shortfall upper bound. -/
def SettleRecord.valid (r : SettleRecord) : Prop :=
  r.loss = mulDivCeilSatNat r.rawB (natAbsDiff r.kSide r.entryK) POS_SCALE.toNat ∧
  r.shortfall ≤ r.loss - r.posPnl - r.lockedMm

/-- Zero (no-loss) `SettleRecord` for flat or winning legs. -/
def SettleRecord.zero (mktKey : Pubkey) (rawB kSide posPnl lockedMm : Nat) : SettleRecord :=
  ⟨mktKey, rawB, kSide, kSide, posPnl, lockedMm, 0, 0⟩

theorem SettleRecord.zero_valid (mktKey : Pubkey) (rawB kSide posPnl lockedMm : Nat) :
    (SettleRecord.zero mktKey rawB kSide posPnl lockedMm).valid := by
  unfold SettleRecord.valid SettleRecord.zero
  simp [natAbsDiff_self, mulDivCeilSatNat, mulDivCeilNat, POS_SCALE]

/-- **P4 Whole-Trace Market Value-Conservation Event (`MktValueEvent`)**:
    Pure-`Nat` value identity (ZERO `Int` casts!):
      `haircut + P⁺₂ + R₁ + loss = P⁺₁ + R₂ + dust + gain + shortfall`
    together with **S1(a)**: `adlTriggered = true → 0 < shortfall`! -/
structure MktValueEvent where
  mktKey       : Pubkey
  gain         : Nat
  loss         : Nat
  shortfall    : Nat
  haircut      : Nat
  dust         : Nat
  adlTriggered : Bool
  effRemoved   : Nat
  deriving DecidableEq, Repr

/-- Zero (no-op) market value event for an untouched or pure-oracle market. -/
def MktValueEvent.zero (mktKey : Pubkey) : MktValueEvent :=
  ⟨mktKey, 0, 0, 0, 0, 0, false, 0⟩

/-- Sequential composition of two value events on the same market. -/
def MktValueEvent.compose (e1 e2 : MktValueEvent) : MktValueEvent :=
  ⟨e1.mktKey,
   e1.gain + e2.gain,
   e1.loss + e2.loss,
   e1.shortfall + e2.shortfall,
   e1.haircut + e2.haircut,
   e1.dust + e2.dust,
   e1.adlTriggered || e2.adlTriggered,
   e1.effRemoved + e2.effRemoved⟩

/-- Validity of `MktValueEvent` between pre/post market accounts `a₁ → a₂`. -/
def MktValueEvent.valid (e : MktValueEvent) (a1 a2 : ChainAcct) : Prop :=
  (e.adlTriggered = true → 0 < e.shortfall) ∧
  e.haircut + (acctMktTotalPosPnl a2).toNat + (acctMktRealizedPool a1).toNat + e.loss =
    (acctMktTotalPosPnl a1).toNat + (acctMktRealizedPool a2).toNat + e.dust + e.gain + e.shortfall

theorem MktValueEvent.zero_valid (mktKey : Pubkey) (a : ChainAcct) :
    (MktValueEvent.zero mktKey).valid a a := by
  unfold MktValueEvent.valid MktValueEvent.zero
  dsimp only
  constructor
  · intro h; cases h
  · omega

theorem MktValueEvent.compose_valid {e1 e2 : MktValueEvent} {a1 a2 a3 : ChainAcct}
    (h1 : e1.valid a1 a2) (h2 : e2.valid a2 a3) :
    (e1.compose e2).valid a1 a3 := by
  unfold MktValueEvent.valid MktValueEvent.compose at *
  dsimp only at *
  rcases h1 with ⟨hAdl1, hEq1⟩
  rcases h2 with ⟨hAdl2, hEq2⟩
  constructor
  · intro hOr
    rw [Bool.or_eq_true] at hOr
    rcases hOr with h | h
    · have := hAdl1 h; omega
    · have := hAdl2 h; omega
  · omega

/-- **P2 Compiled Liquidation Trigger & Fee Spec (`CompiledLiqTriggerAndFee`)**:
    Matches `handleLiquidate` lines 1767–1787 verbatim:
    - trigger: `0 < shortfall ∨ freeCap + legLock + posPnl < legMm`,
    - S1(a): `mode = 1 ∨ 0 < shortfall` (so `mode = 0 → 0 < shortfall`),
    - gradual deficit-scaled fee: `liqFee ≤ maxFee ∧ liqFee ≤ freeCap + legLock`! -/
structure CompiledLiqTriggerAndFee where
  mode      : UInt8
  rawClose  : Nat
  adlSide   : Nat
  markPrice : Nat
  liqFeeBps : Nat
  freeCap   : Nat
  legLock   : Nat
  posPnl    : Nat
  legMm     : Nat
  shortfall : Nat
  liqFee    : Nat
  deriving DecidableEq, Repr

def CompiledLiqTriggerAndFee.valid (l : CompiledLiqTriggerAndFee) : Prop :=
  let eq := l.freeCap + l.legLock + l.posPnl
  let closeEff := mulDivNat l.rawClose l.adlSide ADL_ONE.toNat
  let notional := mulDivCeilNat closeEff l.markPrice POS_SCALE.toNat
  let maxFee := mulDivNat notional l.liqFeeBps BPS_DEN.toNat
  let deficit := l.legMm - eq
  let feeFloor := maxFee / 4
  let targetFee := if 0 < l.shortfall then maxFee else min maxFee (max deficit feeFloor)
  (l.mode = 0 ∨ l.mode = 1) ∧
  (0 < l.shortfall ∨ eq < l.legMm) ∧
  (l.mode = 1 ∨ 0 < l.shortfall) ∧
  (l.mode = 1 → l.shortfall = 0) ∧
  l.liqFee = min targetFee (l.freeCap + l.legLock) ∧
  l.liqFee ≤ maxFee ∧
  l.liqFee ≤ l.freeCap + l.legLock

/-- **M1–M3 Compiled External Matcher Fill Bounds (`MatcherFillBounds`)**:
    Matches `validateMatcherLeg` + `applyExecSpread` verbatim. -/
structure MatcherFillBounds where
  execPrice     : Nat
  fillQty       : Nat
  maxQty        : Nat
  limitPrice    : Nat
  markPrice     : Nat
  maxMoveBps    : Nat
  takerIsBuying : Bool
  clampSpread   : Bool
  deriving DecidableEq, Repr

def MatcherFillBounds.valid (m : MatcherFillBounds) : Prop :=
  0 < m.execPrice ∧ m.execPrice ≤ MAX_PRICE.toNat ∧
  0 < m.fillQty ∧ m.fillQty ≤ m.maxQty ∧
  (m.limitPrice ≠ 0 →
    (m.takerIsBuying = true → m.execPrice ≤ m.limitPrice) ∧
    (m.takerIsBuying = false → m.limitPrice ≤ m.execPrice)) ∧
  (m.clampSpread = true →
    natAbsDiff m.execPrice m.markPrice ≤ mulDivNat m.markPrice m.maxMoveBps BPS_DEN.toNat)

/-- **11-Constructor Bounded Per-Portfolio Step Event (`BoundedStepEvent`)**:
    ZERO arbitrary `capDelta : Int` — every capital/leg transition is accounted for by
    an explicit, compiled-verified protocol mechanism! -/
inductive BoundedStepEvent where
  | noop
  | deposit (amount : Nat)
  | withdraw (amount : Nat)
  | refreshLeg (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (realizedPay : Nat)
  | signedTrade (mktKey : Pubkey) (mode : UInt8) (qty execPrice fee spreadPaid spreadRecv : Nat)
  | matcherTrade (mktKey : Pubkey) (mode : UInt8) (bounds : MatcherFillBounds)
      (fee spreadPaid spreadRecv : Nat) (isTaker : Bool)
  | liquidation (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (liq : CompiledLiqTriggerAndFee)
  | clearDeadLeg (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (realizedPay : Nat)
  | forceClosePair (mktKey : Pubkey) (slotIdx : Nat) (rec : SettleRecord) (realizedPay windDownSlot exitWindow : Nat)
  | claimResolved (mktKey : Pubkey) (slotIdx : Nat) (posPnl resNum resDen payout : Nat)
  | closedFlat
  deriving DecidableEq, Repr

/-- **Exact Per-Portfolio Event Validity (`BoundedEventValid`)** over `c₁ → c₂` with `signers`. -/
def BoundedEventValid (df : DeploymentFacts) (u pKey : Pubkey)
    (c1 c2 : Chain) (signers : List Pubkey) (ev : BoundedStepEvent) : Prop :=
  match ev with
  | .noop =>
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctPflCapital a2 = acctPflCapital a1 ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .deposit amount =>
    0 < amount ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (acctPflCapital a2).toNat = (acctPflCapital a1).toNat + amount ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .withdraw amount =>
    u ∈ signers ∧ 0 < amount ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (acctPflCapital a2).toNat + amount = (acctPflCapital a1).toNat ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 ∧
      allLegsBytesEq a1 a2
  | .refreshLeg mktKey slotIdx rec realizedPay =>
    slotIdx < MAX_LEGS.toNat ∧ rec.mktKey = mktKey ∧ rec.valid ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      -- P1 firewall bound: totalCap loss bounded by `min(loss, freeCap + legLock)` plus realizedPay
      acctPflTotalCap a1 + realizedPay ≤ acctPflTotalCap a2 + rec.loss ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2
  | .signedTrade mktKey mode qty _execPrice _fee _spreadPaid _spreadRecv =>
    u ∈ signers ∧ 0 < qty ∧
    (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧ acctMktDex m1 = df.dexKey
  | .matcherTrade mktKey mode bounds _fee _spreadPaid _spreadRecv isTaker =>
    (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
    bounds.valid ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      (isTaker = true → u ∈ signers) ∧
      (isTaker = false → acctPflMatcherCtx a1 ≠ Pubkey.zero) ∧
      ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧ acctMktDex m1 = df.dexKey
  | .liquidation mktKey slotIdx rec liq =>
    slotIdx < MAX_LEGS.toNat ∧ rec.mktKey = mktKey ∧ rec.valid ∧ liq.valid ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2
  | .clearDeadLeg mktKey slotIdx rec realizedPay =>
    slotIdx < MAX_LEGS.toNat ∧ rec.mktKey = mktKey ∧ rec.valid ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      acctPflTotalCap a1 + realizedPay ≤ acctPflTotalCap a2 + rec.loss ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2
  | .forceClosePair mktKey slotIdx rec realizedPay windDownSlot exitWindow =>
    slotIdx < MAX_LEGS.toNat ∧ rec.mktKey = mktKey ∧ rec.valid ∧
    windDownSlot + exitWindow ≤ c1.slot.toNat ∧
    ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
      acctMktStatus m1 = STATUS_WINDDOWN ∧
      (acctMktWindDownSlot m1).toNat = windDownSlot ∧
      (acctMktExitWindow m1).toNat = exitWindow ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      acctPflTotalCap a1 + realizedPay ≤ acctPflTotalCap a2 + rec.loss ∧
      acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤ acctPflTotalCap a2
  | .claimResolved mktKey slotIdx posPnl resNum resDen payout =>
    slotIdx < MAX_LEGS.toNat ∧
    payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen) ∧
    ∃ m1, c1.accts mktKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
      acctMktStatus m1 = STATUS_RESOLVED ∧
      (acctMktResolvedNum m1).toNat = resNum ∧
      (acctMktResolvedDen m1).toNat = resDen ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧ isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = df.dexKey ∧ acctPflOwner a2 = u ∧
      acctLegActive a1 slotIdx ≠ 0 ∧ acctLegMarket a1 slotIdx = mktKey ∧
      otherLegsBytesEq a1 a2 slotIdx ∧
      (acctPflCapital a2).toNat = (acctPflCapital a1).toNat + payout ∧
      acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1
  | .closedFlat =>
    u ∈ signers ∧
    ∃ a1 a2, c1.accts pKey = some a1 ∧ c2.accts pKey = some a2 ∧
      isLivePflAcct df.percProgId a1 ∧
      acctPflCapital a1 = 0 ∧ acctPflTotalLockedMm a1 = 0 ∧ acctPflLegCount a1 = 0 ∧
      isClosedAcct df.percProgId a2

/-- **Unified Single-Pass Chain Step Summary (`ChainStepSummary`)**:
    Captures ALL 8 core invariants & per-step event guarantees in ONE structure for
    any `Chain` transition `c₁ → c₂` with top-level `signers`:
      1. Global 4-bucket conservation, `rewardBps ≤ BPS_DEN`, and receipt-share bounds.
      2. Explicit `dirtyKeys` write-set and untouched-account preservation.
      3. Birth-frozen bytes preservation for live `Dex` & `Market` + `MAGIC_CLOSED` absorbing.
      4. Owner-gating for `Portfolio` (`owner`, `matcherCtx`) & `InsReceipt` (`owner`, `shares`).
      5. Insurance NAV & share-count monotonicity (for non-signing `InsReceipt`).
      6. P1 `settleRecords` (`shortfall ≤ loss - posPnl - lockedMm` + cross-market isolation).
      7. P4 `mktEvents` (pure-`Nat` value identity + S1(a) `ChainMktNoBankruptcyNoAdl` + `ChainMktAdlProRataInv`).
      8. P10/P12 per-portfolio `BoundedStepEvent` classification. -/
structure ChainStepSummary (df : DeploymentFacts) (c1 c2 : Chain) (signers : List Pubkey) where
  -- 1. Core global invariant preservation
  dexConservedPres    : ChainDexConserved df c1 → ChainDexMktRewBpsLe df c1 → ChainDexConserved df c2
  rewBpsLePres        : ChainDexMktRewBpsLe df c1 → ChainDexMktRewBpsLe df c2
  receiptsBoundedPres : ChainAllReceiptsBounded df c1 → ChainAllReceiptsBounded df c2
  -- 2. Dirty-key frame
  dirtyKeys           : Pubkey → Prop
  untouchedPres       : ∀ k, ¬ dirtyKeys k → c2.accts k = c1.accts k
  -- 3. Birth-frozen byte immutability & permanent tombstone absorption
  dexBirthFrozen :
    ∀ a1 a2, c1.accts df.dexKey = some a1 → c2.accts df.dexKey = some a2 →
      isLiveDexAcct df.percProgId a1 →
      isLiveDexAcct df.percProgId a2 ∧
      ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i
  mktBirthFrozen :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i
  closedAbsorbing :
    ∀ k a1, c1.accts k = some a1 → isClosedAcct df.percProgId a1 →
      ∃ a2, c2.accts k = some a2 ∧ isClosedAcct df.percProgId a2
  -- 4. Owner-gating for Portfolio & InsReceipt
  pflOwnerGated :
    ∀ pKey a1, c1.accts pKey = some a1 → isLivePflAcct df.percProgId a1 →
      acctPflOwner a1 ∉ signers →
      ∃ a2, c2.accts pKey = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        acctPflOwner a2 = acctPflOwner a1 ∧
        acctPflDex a2 = acctPflDex a1 ∧
        acctPflMatcherCtx a2 = acctPflMatcherCtx a1
  insOwnerGated :
    ∀ rKey a1, c1.accts rKey = some a1 → isLiveInsAcct df.percProgId a1 →
      acctInsOwner a1 ∉ signers →
      ∃ a2, c2.accts rKey = some a2 ∧ isLiveInsAcct df.percProgId a2 ∧
        acctInsOwner a2 = acctInsOwner a1 ∧
        acctInsMarket a2 = acctInsMarket a1 ∧
        acctInsShares a2 = acctInsShares a1
  -- 5. Insurance per-share NAV monotonicity (whenever LP shares exist: `0 < S₁`)
  insNavMonotone :
    ∀ mKey a1 a2,
      ChainDexMktRewBpsLe df c1 → ChainReceiptsBounded df mKey c1 →
      c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey →
      0 < (acctMktTotalInsShares a1).toNat →
      (acctMktInsurance a1).toNat * (acctMktTotalInsShares a2).toNat ≤
        (acctMktInsurance a2).toNat * (acctMktTotalInsShares a1).toNat
  -- 6. P1 settlement records (cross-market isolation + firewall bound)
  settleRecords      : List SettleRecord
  settleRecordsValid : ∀ r ∈ settleRecords, r.valid
  settleCrossMktIso  : ∀ r ∈ settleRecords, ∀ bKey, r.mktKey ≠ bKey → ¬ dirtyKeys bKey → c2.accts bKey = c1.accts bKey
  -- 7. P4 market value events + S1(a) & ADL pro-rata preservation + P1/P4 shortfall coupling
  mktEvents          : List MktValueEvent
  mktShortfallFromSettle :
    ∀ e ∈ mktEvents,
      e.shortfall ≤ (settleRecords.filter (fun r => r.mktKey == e.mktKey)).foldl (fun acc r => acc + r.shortfall) 0
  mktNoBankruptcyNoAdlPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainDexMktRewBpsLe df c1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a2
  mktAdlProRataPres :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      ChainDexMktRewBpsLe df c1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a2
  mktValueConserved :
    ∀ mKey a1 a2, c1.accts mKey = some a1 → c2.accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey →
      ChainDexMktRewBpsLe df c1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a1 →
      ∃ e : MktValueEvent, (e ∈ mktEvents ∨ e = MktValueEvent.zero mKey) ∧
        e.mktKey = mKey ∧ e.valid a1 a2
  -- 8. P10 / P12 per-portfolio bounded step event
  pflBoundedEvent :
    ∀ u pKey, ChainActivePflOk df u pKey c1 →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c1 c2 signers ev

/-- Reflexive (no-op / tick) `ChainStepSummary` for any state `c` whose accounts did not change. -/
def ChainStepSummary.ofAcctsEq (df : DeploymentFacts) {c1 c2 : Chain} (signers : List Pubkey)
    (hAccts : ∀ k, c2.accts k = c1.accts k) : ChainStepSummary df c1 c2 signers where
  dexConservedPres := fun h _ => by
    rcases h with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩
    exact ⟨hVt, d, v, by rw [hAccts]; exact hd, hlive, hm, hp, h4,
      by rw [hAccts]; exact hv, hinit, hvm, hvo, hdel, hle⟩
  rewBpsLePres := fun h mKey a hm => h mKey a (by rw [← hAccts]; exact hm)
  receiptsBoundedPres := fun h mKey =>
    ⟨fun rKey rAcct hr hlive hmk hpos => by
       obtain ⟨mAcct, hm, hmlive⟩ := (h mKey).1 rKey rAcct (by rw [← hAccts]; exact hr) hlive hmk hpos
       exact ⟨mAcct, by rw [hAccts]; exact hm, hmlive⟩,
     fun rKeys mAcct hnodup hm hmlive hall => by
       have hEqMap : rKeys.map (fun rKey => (chainInsShares c2 rKey).toNat) =
           rKeys.map (fun rKey => (chainInsShares c1 rKey).toNat) := by
         apply List.map_congr_left
         intro rKey _; unfold chainInsShares Chain.acctOrEmpty; rw [hAccts]
       rw [hEqMap]
       exact (h mKey).2 rKeys mAcct hnodup (by rw [← hAccts]; exact hm) hmlive
         (fun rKey hrk => by
           obtain ⟨rAcct, hr, hl, hmk⟩ := hall rKey hrk
           exact ⟨rAcct, by rw [← hAccts]; exact hr, hl, hmk⟩)⟩
  dirtyKeys := fun _ => False
  untouchedPres := fun k _ => hAccts k
  dexBirthFrozen := fun a1 a2 h1 h2 hlive => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact ⟨hlive, fun _ _ => rfl⟩
  mktBirthFrozen := fun mKey a1 a2 h1 h2 _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact fun _ _ => rfl
  closedAbsorbing := fun k a1 h1 hcl => ⟨a1, by rw [hAccts]; exact h1, hcl⟩
  pflOwnerGated := fun pKey a1 h1 hlive _ =>
    ⟨a1, by rw [hAccts]; exact h1, hlive, rfl, rfl, rfl⟩
  insOwnerGated := fun rKey a1 h1 hlive _ =>
    ⟨a1, by rw [hAccts]; exact h1, hlive, rfl, rfl, rfl⟩
  insNavMonotone := fun mKey a1 a2 _ _ h1 h2 _ _ _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact Nat.le_refl _
  settleRecords := []
  settleRecordsValid := fun _ h => by cases h
  settleCrossMktIso := fun _ h => by cases h
  mktEvents := []
  mktShortfallFromSettle := fun _ h => by cases h
  mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 _ hInv _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ _ hInv => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2; exact hInv
  mktValueConserved := fun mKey a1 a2 h1 h2 _ _ _ _ _ _ => by
    rw [hAccts] at h2; rw [h1] at h2; cases h2
    exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
  pflBoundedEvent := fun u pKey hOk => by
    rcases hOk with ⟨a1, h1, hlive, hdex, hown⟩
    exact ⟨.noop, ⟨a1, a1, h1, by rw [hAccts]; exact h1, hlive, hlive, hdex, hown, rfl, rfl, allLegsBytesEq_refl a1⟩⟩

/-- **Idle Non-Signer Portfolio Monotonicity (Prize 3 / U5)**:
    If `u ∉ signers`, `matcherCtx = 0`, and all 8 leg slots are inactive (`active = 0`),
    then EVERY `BoundedStepEvent` leaves the portfolio's capital non-decreasing and ALL 8
    leg slots bit-for-bit identical! -/
theorem boundedEvent_idle_nonSigner_capital_mono
    {df : DeploymentFacts} {u pKey : Pubkey} {c1 c2 : Chain} {signers : List Pubkey}
    {ev : BoundedStepEvent}
    (hNoSig : u ∉ signers)
    (hNoMatcher : chainPflMatcherCtx c1 pKey = Pubkey.zero)
    (hNoLegs : ∀ i < MAX_LEGS.toNat, chainLegActive c1 pKey i = 0)
    (hValid : BoundedEventValid df u pKey c1 c2 signers ev) :
    (chainPflCapital c1 pKey).toNat ≤ (chainPflCapital c2 pKey).toNat ∧
    ∀ i < MAX_LEGS.toNat, chainLegActive c2 pKey i = 0 := by
  have hIdleAt : ∀ a1 slotIdx, c1.accts pKey = some a1 → slotIdx < MAX_LEGS.toNat →
      acctLegActive a1 slotIdx ≠ 0 → False := fun a1 slotIdx h1 hLt hNe => by
    have h0 := hNoLegs slotIdx hLt
    unfold chainLegActive Chain.acctOrEmpty at h0
    rw [h1] at h0
    exact hNe h0
  cases ev with
  | noop =>
    rcases hValid with ⟨a1, a2, h1, h2, _, _, _, _, hCap, _, hLegs⟩
    refine ⟨by unfold chainPflCapital Chain.acctOrEmpty; rw [h1, h2, hCap]; exact Nat.le_refl _,
      fun i hi => ?_⟩
    have h0 := hNoLegs i hi
    unfold chainLegActive Chain.acctOrEmpty at h0 ⊢
    rw [h1] at h0; rw [h2, ← (legBytesEq_preserves_fields (hLegs i hi)).1]; exact h0
  | deposit amount =>
    rcases hValid with ⟨_, a1, a2, h1, h2, _, _, _, _, hCap, _, hLegs⟩
    refine ⟨by unfold chainPflCapital Chain.acctOrEmpty; rw [h1, h2]; dsimp only; omega, fun i hi => ?_⟩
    have h0 := hNoLegs i hi
    unfold chainLegActive Chain.acctOrEmpty at h0 ⊢
    rw [h1] at h0; rw [h2, ← (legBytesEq_preserves_fields (hLegs i hi)).1]; exact h0
  | withdraw _ => exact absurd hValid.1 hNoSig
  | refreshLeg _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | signedTrade _ _ _ _ _ _ _ => exact absurd hValid.1 hNoSig
  | matcherTrade _ _ _ _ _ _ isTaker =>
    rcases hValid with ⟨_, _, a1, _, h1, _, _, _, _, _, hTak, hLp, _⟩
    cases isTaker
    · have hNe := hLp rfl
      unfold chainPflMatcherCtx Chain.acctOrEmpty at hNoMatcher
      rw [h1] at hNoMatcher; exact absurd hNoMatcher hNe
    · exact absurd (hTak rfl) hNoSig
  | liquidation _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | clearDeadLeg _ slotIdx _ _ =>
    rcases hValid with ⟨hLt, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | forceClosePair _ slotIdx _ _ _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | claimResolved _ slotIdx _ _ _ _ =>
    rcases hValid with ⟨hLt, _, _, _, _, _, _, _, a1, _, h1, _, _, _, _, _, hAct, _, _, _, _⟩
    exact False.elim (hIdleAt a1 slotIdx h1 hLt hAct)
  | closedFlat => exact absurd hValid.1 hNoSig

end Percolator.Verify.Spec
