/-
  Companions.Launcher
  Percolator market launcher + trade-fee splitter, a companion program over UNMODIFIED
  Toly Core (`percolator-lean` d8dee78), written in the style of his companions
  (`RewardModule`, `InsuranceModule`, `EwmaOracle`): zero admin after init, client
  pre-created program-owned accounts that must sign their own initialization,
  a PDA authority derived from a record key, raw CPIs into Core.

  Why a companion can capture fees at all (Core facts, d8dee78):
  - Core Op 2 `CreateMarket` reads no signer; `rewardRecipient` is an immutable birth field
    (`Core/SimpleOps.lean:66-143`, stored at `:137`).
  - 100% of every trade fee is credited to `Market.rewardAccrued` (`Core/Kernels.lean:857-860`).
  - Only `rewardRecipient` may claim it, by signing Core Op 21 `ClaimReward`
    (`Core/VaultOps.lean:243-272`; amount `0` means "everything", `:263`).
  So a market whose `rewardRecipient` is a PDA of this program pays its fees ONLY through
  this program's `Distribute`, which splits them by a ratio frozen at market birth.

  Instructions (1-byte opcode), v2:
  0. `InitLauncher` — one-shot, immutable: `(percProg, dex, quoteMint, protocolOwner, insModuleProg,
     oracleAdapterProg, protocolBps, bufferBps, minTradeFeeBps, bufCooldown, bufDelay, allowed feed owners)`.
  1. `LaunchMarket` — creator signs; CPIs Core Op 2 with `rewardRecipient = splitPda`
     (`["lspl", rec.key, bump]`, verified by SHA-256 like `RewardModule.verifyRewAuthPda`),
     `maxFrontBps = 0` (insurance fronting OFF, RC rule), `insuranceAuth = 0`,
     `bufferAuth = ` Toly's InsuranceModule buffer pool PDA `["buf_pool", mkt, cooldown(, delay)]`
     (stake-as-first-loss, IM unmodified) and `tradeFeeBps >= minTradeFeeBps`;
     records `(cfg, market, marketId, creator, protocolBps, bufferBps)` in a fresh `MarketRecord`.
  2. `Distribute` — permissionless; reads `avail = mkt.rewardAccrued`, pays
     `p = ⌊avail · protocolBps / 10000⌋` to a token account of `protocolOwner`,
     `b = ⌊avail · bufferBps / 10000⌋` back into the market's buffer (Op 21 to a splitter-owned
     token account, then Core Op 24 `DepositBuffer` signed by the splitter: staker yield), and
     `avail - p - b` to a token account of the creator. A zero share is skipped (Core reads
     amount `0` as "claim everything"). Op 24 needs ACTIVE/WINDDOWN (VaultOps.lean:191), so on a
     RESOLVED market `b := 0` and the creator receives the remainder.
  3. `Activate` — permissionless: marks the record `verified` once the market's `oracleAuth` is
     the PDA `["orac", adapterCfg]` of the pinned OracleAdapter program, that adapter is bound to
     this market, and its pinned feed owner is on the launcher's allowlist.
  4. `BindVault` (v3) — permissionless, one-shot: pins the Core portfolio of a Toly
     `PercolatorVault` that lists this market. From then on `Distribute` also pays
     `l = ⌊avail · lpBps / 10000⌋` into that portfolio by Core Op 6 `DepositCollateral` (a pro-rata
     donation to the vault's LPs, `PercolatorVault.pv_donation_attack_unprofitable`).
-/
import LeanSVM
import Percolator.Layout
import Percolator.InsuranceModule
import Percolator.OracleAdapter
import Companions.FeedRelay
import Percolator.PercolatorVault

namespace Companions.Launcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_LCFG : UInt32 := 0x46434C50 -- "PLCF"
def MAGIC_LREC : UInt32 := 0x524D4C50 -- "PLMR"
def TAG_SPLIT  : UInt32 := 0x6C70736C -- "lspl"
def EVT_LAUNCH     : UInt64 := 91
def EVT_DISTRIBUTE : UInt64 := 92
def EVT_ACTIVATE   : UInt64 := 93
def EVT_BIND_VAULT : UInt64 := 94
def EVT_LP_SHARE   : UInt64 := 95

namespace LErr
  def progMismatch   : UInt64 := 900
  def dexMismatch    : UInt64 := 901
  def mintMismatch   : UInt64 := 902
  def mktMismatch    : UInt64 := 903
  def cfgMismatch    : UInt64 := 904
  def badSplitPda    : UInt64 := 905
  def feeTooLow      : UInt64 := 906
  def badParams      : UInt64 := 907
  def badDestination : UInt64 := 908
  def nothingAccrued : UInt64 := 909
  def birthMismatch  : UInt64 := 910
  def badBufferAuth  : UInt64 := 911
  def badInsuranceAuth : UInt64 := 912
  def badAdapter     : UInt64 := 913
  def feedNotAllowed : UInt64 := 914
  def alreadyActive  : UInt64 := 915
  def vaultAlreadyBound : UInt64 := 916
  def badVault       : UInt64 := 917
  def badRelay       : UInt64 := 918
end LErr

/-! ### Exact byte offsets: `LauncherCfg` (480 B), `MarketRecord` (256 B); layouts are append-only -/

namespace CfgOff
  def size              : UInt64 := 480
  def magic             : UInt64 := 0   -- u32 "PLCF"
  def version           : UInt64 := 4   -- u8 (2)
  def percProg          : UInt64 := 8   -- Pubkey
  def dex               : UInt64 := 40  -- Pubkey
  def quoteMint         : UInt64 := 72  -- Pubkey
  def protocolOwner     : UInt64 := 104 -- Pubkey (owner of the protocol's quote token accounts)
  def insModuleProg     : UInt64 := 136 -- Pubkey (Toly's InsuranceModule program: buffer pools)
  def oracleAdapterProg : UInt64 := 168 -- Pubkey (Toly's OracleAdapter program)
  def protocolBps       : UInt64 := 200 -- u64 (share of trade fees to the protocol)
  def bufferBps         : UInt64 := 208 -- u64 (share of trade fees donated to the market buffer)
  def minTradeFeeBps    : UInt64 := 216 -- u64 (1..1000, floor on a launched market's tradeFeeBps)
  def bufCooldown       : UInt64 := 224 -- u64 (buffer pool cooldownSlots, in the pool PDA seeds)
  def bufDelay          : UInt64 := 232 -- u64 (buffer pool withdrawDelaySlots, in the seeds if > 0)
  def marketCount       : UInt64 := 240 -- u64 (markets launched)
  def feedOwner0        : UInt64 := 248 -- Pubkey (allowed adapter feed owner; zero = unused)
  def feedOwner1        : UInt64 := 280 -- Pubkey
  def feedOwner2        : UInt64 := 312 -- Pubkey
  def betaGateProg      : UInt64 := 344 -- Pubkey (reserved for BetaGate; zero = no gate)
  def feedRelayProg     : UInt64 := 376 -- Pubkey (reserved for the FeedRelay market class; zero = off)
  def vaultProg         : UInt64 := 416 -- Pubkey (Toly's PercolatorVault program: LP fee leg)
  def lpBps             : UInt64 := 448 -- u64 (share of trade fees donated to the market's vault LPs)
end CfgOff

namespace RecOff
  def size          : UInt64 := 256
  def magic         : UInt64 := 0   -- u32 "PLMR"
  def splitBump     : UInt64 := 4   -- u8
  def verified      : UInt64 := 5   -- u8 (1 after `Activate`)
  def cfg           : UInt64 := 8   -- Pubkey
  def market        : UInt64 := 40  -- Pubkey
  def creator       : UInt64 := 72  -- Pubkey (owner of the creator's quote token accounts)
  def marketId      : UInt64 := 104 -- u64 (Core marketId: binds this Market instance)
  def protocolBps   : UInt64 := 112 -- u64 (snapshot at birth; never changes)
  def cumProtocol   : UInt64 := 120 -- u64 (quote atoms claimed to the protocol)
  def cumCreator    : UInt64 := 128 -- u64 (quote atoms claimed to the creator)
  def distributions : UInt64 := 136 -- u64
  def launchSlot    : UInt64 := 144 -- u64
  def tradeFeeBps   : UInt64 := 152 -- u64 (birth tradeFeeBps, informational)
  def bufferBps     : UInt64 := 160 -- u64 (snapshot at birth)
  def cumBuffer     : UInt64 := 168 -- u64 (quote atoms donated to the market buffer)
  def adapterCfg    : UInt64 := 176 -- Pubkey (set by `Activate`)
  def lpPortfolio   : UInt64 := 208 -- Pubkey (PercolatorVault's Core portfolio, set by `BindVault`)
  def lpBps         : UInt64 := 240 -- u64 (snapshot at birth)
  def cumLp         : UInt64 := 248 -- u64 (quote atoms donated to the vault LPs)
end RecOff

-- `LaunchMarket` instruction data offsets (152 B).
namespace LaunchIx
  def size         : UInt64 := 152
  def bump         : UInt64 := 1
  def bufBump      : UInt64 := 2   -- bump of the InsuranceModule buffer pool PDA
  def initPrice    : UInt64 := 8
  def imBps        : UInt64 := 16
  def mmBps        : UInt64 := 24
  def liqFeeBps    : UInt64 := 32
  def tradeFeeBps  : UInt64 := 40
  def maxMoveBps   : UInt64 := 48
  def maxOi        : UInt64 := 56
  def maxStaleness : UInt64 := 64
  def minMm        : UInt64 := 72
  def fundingCfg   : UInt64 := 80
  def insuranceAuth : UInt64 := 88  -- Pubkey (32)
  def bufferAuth   : UInt64 := 120 -- Pubkey (32)
end LaunchIx

theorem launcher_layout_sizes_valid :
    CfgOff.lpBps + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    RecOff.cumLp + 8 ≤ RecOff.size ∧ RecOff.size % 8 == 0 ∧
    LaunchIx.bufferAuth + 32 = LaunchIx.size := by
  decide

/-! ### Pure fee-split model and its proofs (0 `sorry`, 0 custom axioms) -/

/-- Protocol share of `avail` accrued quote atoms at `bps` basis points (floor). -/
def protocolShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- Creator share: the exact remainder. -/
def creatorShareNat (avail bps : Nat) : Nat := avail - protocolShareNat avail bps

/-- **THEOREM 1 (`split_conserves`)**: one distribution pays out exactly what accrued:
    `protocol + creator = avail`, and the protocol share never exceeds `avail`. -/
theorem split_conserves (avail bps : Nat) (hbps : bps ≤ 10_000) :
    protocolShareNat avail bps ≤ avail ∧
    protocolShareNat avail bps + creatorShareNat avail bps = avail := by
  unfold creatorShareNat protocolShareNat
  have hm : avail * bps ≤ avail * 10_000 := Nat.mul_le_mul_left avail hbps
  have hd : (avail * bps) / 10_000 ≤ avail := by
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact ⟨hd, by omega⟩

/-- **THEOREM 2 (`protocol_share_exact`)**: the protocol share is the exact floor of its
    configured fraction: `p · 10⁴ ≤ avail · bps < (p + 1) · 10⁴`. -/
theorem protocol_share_exact (avail bps : Nat) :
    protocolShareNat avail bps * 10_000 ≤ avail * bps ∧
    avail * bps < (protocolShareNat avail bps + 1) * 10_000 := by
  unfold protocolShareNat
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := avail * bps) (b := 10_000) (by decide)
  rw [Nat.add_mul, Nat.one_mul]
  exact this

/-- **THEOREM 3 (`creator_share_floor`)**: the creator never receives less than its configured
    fraction: `creator · 10⁴ ≥ avail · (10⁴ − bps)` (rounding dust goes to the creator). -/
theorem creator_share_floor (avail bps : Nat) (hbps : bps ≤ 10_000) :
    creatorShareNat avail bps * 10_000 ≥ avail * (10_000 - bps) := by
  have h1 := (protocol_share_exact avail bps).1
  have h2 := (split_conserves avail bps hbps).2
  have h3 : avail * (10_000 - bps) + avail * bps = avail * 10_000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hbps]
  have h4 : creatorShareNat avail bps * 10_000 + protocolShareNat avail bps * 10_000 =
      avail * 10_000 := by rw [← Nat.add_mul, Nat.add_comm, h2]
  omega

private theorem sum_floor_div_le (D : Nat) (xs : List Nat) :
    (xs.map (fun x => x / D)).sum ≤ xs.sum / D := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : x / D * D ≤ x := Nat.div_mul_le_self _ _
      have h2 : tl.sum / D * D ≤ tl.sum := Nat.div_mul_le_self _ _
      have h3 : (x / D + tl.sum / D) * D ≤ x + tl.sum := by
        rw [Nat.add_mul]; omega
      have h4 : x / D + tl.sum / D ≤ (x + tl.sum) / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

private theorem sum_map_mul (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => a * bps)).sum = xs.sum * bps := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.sum_cons, ih, Nat.add_mul]

/-- **THEOREM 4 (`split_additive_bound`)**: splitting in several distributions never pays the
    protocol more than splitting once: `Σ ⌊aᵢ·bps/10⁴⌋ ≤ ⌊(Σ aᵢ)·bps/10⁴⌋`, so a cranker who
    distributes often can only move rounding dust toward the creator, never away. -/
theorem split_additive_bound (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => protocolShareNat a bps)).sum ≤ protocolShareNat xs.sum bps := by
  have hmap : xs.map (fun a => protocolShareNat a bps) =
      (xs.map (fun a => a * bps)).map (fun x => x / 10_000) := by
    simp [List.map_map, Function.comp_def, protocolShareNat]
  rw [hmap]
  have := sum_floor_div_le 10_000 (xs.map (fun a => a * bps))
  rw [sum_map_mul] at this
  exact this

/-- v2 buffer share (floor), the staker yield donated into the market buffer. -/
def bufferShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- v2 creator share: the exact remainder after protocol and buffer. -/
def creatorShare3Nat (avail pb bb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb

/-- **THEOREM 5 (`split3_conserves`)**: the 3-way split pays out exactly what accrued and the two
    floored shares never exceed it, whenever `protocolBps + bufferBps ≤ 10⁴` (checked at init). -/
theorem split3_conserves (avail pb bb : Nat) (h : pb + bb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + creatorShare3Nat avail pb bb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb ≤ avail * (pb + bb) / 10_000 := by
    unfold protocolShareNat bufferShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    rw [Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add h1 h2
  have hle : avail * (pb + bb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare3Nat; omega

/-- **THEOREM 6 (`split3_extends_v1`)**: with the buffer leg off (`bufferBps = 0`, or a RESOLVED
    market where Op 24 is refused) the v2 split is exactly the v1 split. -/
theorem split3_extends_v1 (avail pb : Nat) :
    bufferShareNat avail 0 = 0 ∧ creatorShare3Nat avail pb 0 = creatorShareNat avail pb := by
  simp [bufferShareNat, creatorShare3Nat, creatorShareNat]

/-- v3 LP share (floor), donated into the market's PercolatorVault portfolio. -/
def lpShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- v3 creator share: the exact remainder after protocol, buffer and LP. -/
def creatorShare4Nat (avail pb bb lb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb - lpShareNat avail lb

/-- **THEOREM 7 (`split4_conserves`)**: the 4-way split pays out exactly what accrued and the three
    floored shares never exceed it, whenever `protocolBps + bufferBps + lpBps ≤ 10⁴` (checked at init). -/
theorem split4_conserves (avail pb bb lb : Nat) (h : pb + bb + lb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb +
      creatorShare4Nat avail pb bb lb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤
      avail * (pb + bb + lb) / 10_000 := by
    unfold protocolShareNat bufferShareNat lpShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    have h3 := Nat.div_mul_le_self (avail * lb) 10_000
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hle : avail * (pb + bb + lb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb + lb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare4Nat; omega

/-- **THEOREM 8 (`split4_extends_split3`)**: with no vault bound (`lpBps` leg 0) the v3 split is
    exactly the v2 split. -/
theorem split4_extends_split3 (avail pb bb : Nat) :
    lpShareNat avail 0 = 0 ∧ creatorShare4Nat avail pb bb 0 = creatorShare3Nat avail pb bb := by
  simp [lpShareNat, creatorShare4Nat, creatorShare3Nat]

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["lspl", recKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array. -/
def writeSplitSeeds (sbuf : Ptr) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_SPLIT
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 recKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`: the 3-seed
    `[tag, key, bump]` PDA check of Toly's `RewardModule.verifyRewAuthPda` / `EwmaOracle.verifyEwoPda`.
    Like those, this does not prove the digest is off-curve (see `verifySplitPda`). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-- `splitPda` must be the exact PDA `SHA-256("lspl" ‖ rec.key ‖ bump ‖ progId ‖ "ProgramDerivedAddress")`
    and must not sign. A client that passes a non-canonical bump whose digest is on-curve creates a
    market whose fees can never be claimed (the SDK derives the canonical bump with
    `findProgramAddressSync`; the e2e checks a real claim). -/
def verifySplitPda (mrec splitPda : AccountView) (bump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  verifyPda3 TAG_SPLIT (AccountView.keyPtr mrec) bump progId (AccountView.keyPtr splitPda) LErr.badSplitPda

/-- `*expectPtr` must be Toly's InsuranceModule buffer pool PDA for `mkt`:
    `["buf_pool", mkt, cooldown_le8, (delay_le8 iff delay > 0), bump]` under `imProg`
    (`InsuranceModule.writeInsPoolPdaSeedsD`, IM:276-289; CLI `deriveInsPool`). IM's `InitPool`
    creates the pool at exactly this address with a runtime-checked PDA signature (IM:452-462). -/
@[noinline] def verifyBufPoolPda (mktKeyPtr : Ptr) (cooldown delay : UInt64) (bump : UInt8)
    (imProgPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 208
  storeU64 buf 0  InsuranceModule.TAG_BUF_POOL
  storeU64 buf 8  cooldown
  storeU64 buf 16 delay
  storeU8  buf 24 bump
  storeU64 buf 32 0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 40 0x6441646576697265 -- "erivedAd"
  storeU32 buf 48 0x73657264         -- "dres"
  storeU8  buf 52 0x73               -- "s"
  let vec := buf + 56
  storeU64 vec 0  buf;        storeU64 vec 8  8
  storeU64 vec 16 mktKeyPtr;  storeU64 vec 24 32
  storeU64 vec 32 (buf + 8);  storeU64 vec 40 8
  let outPtr := buf + 168
  let rc ← if delay > 0 then do
      storeU64 vec 48 (buf + 16); storeU64 vec 56 8
      storeU64 vec 64 (buf + 24); storeU64 vec 72 1
      storeU64 vec 80 imProgPtr;  storeU64 vec 88 32
      storeU64 vec 96 (buf + 32); storeU64 vec 104 21
      sysSha256 vec 7 outPtr
    else do
      storeU64 vec 48 (buf + 24); storeU64 vec 56 1
      storeU64 vec 64 imProgPtr;  storeU64 vec 72 32
      storeU64 vec 80 (buf + 32); storeU64 vec 88 21
      sysSha256 vec 6 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) LErr.badBufferAuth

/-- All 32 bytes zero. -/
def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

/-- `keyPtr` equals a NONZERO allowlist entry at `cData + off` (a zero entry is unused: it would
    otherwise match the System program id). -/
def allowEntry (cData : Ptr) (off : UInt64) (keyPtr : Ptr) : SolanaM Bool := do
  if ← keyIsZero (cData + off) then return false
  pubkeyEq (cData + off) keyPtr

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_LCFG) PErr.invalidMagic

def checkRec (mrec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) RecOff.magic) == MAGIC_LREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr mrec + RecOff.cfg) (AccountView.keyPtr cfg) LErr.cfgMismatch

/-- A genuine Core `Dex` / `Market` owned by `percProg`. -/
def checkCoreDex (dex percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic

def checkCoreMarket (mkt percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic

/-- Destination: an initialized SPL / Token-2022 account of `mint` whose token owner is the
    pubkey stored at `ownerKeyPtr` (protocol owner or creator, both pinned). -/
def checkDestTok (tokAcc tokProg mint : AccountView) (ownerKeyPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokAcc) (AccountView.keyPtr tokProg)) LErr.badDestination
  SolanaM.require ((← AccountView.dataLen tokAcc) >= 165) LErr.badDestination
  let tData := AccountView.dataPtr tokAcc
  SolanaM.require (← pubkeyEq tData (AccountView.keyPtr mint)) LErr.badDestination
  SolanaM.require (← pubkeyEq (tData + 32) ownerKeyPtr) LErr.badDestination
  SolanaM.require ((← loadU8 tData 108) == 1) LErr.badDestination -- AccountState::Initialized

/-- Outlined unsigned 4-account CPI into Core `CreateMarket` (Op 2):
    `[dex(w), mkt(w), mint, oracleAuth]`, 187 B data with the launcher's fixed fields. -/
@[noinline] def cpiCreateMarket (percProg dex mkt mint oracleAuth splitPda : AccountView)
    (ixPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 520
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 IxOp.createMarket
  storeU64 data 1  (← loadU64 ixPtr LaunchIx.initPrice)
  storeU64 data 9  (← loadU64 ixPtr LaunchIx.imBps)
  storeU64 data 17 (← loadU64 ixPtr LaunchIx.mmBps)
  storeU64 data 25 (← loadU64 ixPtr LaunchIx.liqFeeBps)
  storeU64 data 33 (← loadU64 ixPtr LaunchIx.tradeFeeBps)
  storeU64 data 41 (← loadU64 ixPtr LaunchIx.maxMoveBps)
  storeU64 data 49 (← loadU64 ixPtr LaunchIx.maxOi)
  storeU64 data 57 0                                         -- reserved
  storeU64 data 65 (← loadU64 ixPtr LaunchIx.maxStaleness)
  storeU64 data 73 (← loadU64 ixPtr LaunchIx.minMm)
  pubkeyCopy (data + 81) (AccountView.keyPtr splitPda)       -- rewardRecipient := splitPda
  storeU64 data 113 (← loadU64 ixPtr LaunchIx.fundingCfg)
  storeU16 data 121 0                                        -- maxFrontBps = 0: insurance fronting OFF
  pubkeyCopy (data + 123) (ixPtr + LaunchIx.insuranceAuth)
  pubkeyCopy (data + 155) (ixPtr + LaunchIx.bufferAuth)
  writeMeta metas        dex        1 0
  writeMeta (metas + 16) mkt        1 0
  writeMeta (metas + 32) mint       0 0
  writeMeta (metas + 48) oracleAuth 0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) oracleAuth
  writeInstruction buf (AccountView.keyPtr percProg) metas 4 data 187
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `ClaimReward` (Op 21)
    `[dex(w), mkt(w), splitPda(s), mint, dexVault(w), destTok(w), tokProg]` (same shape as
    `RewardModule.cpiClaimReward`). `amount` must be nonzero: Core reads `0` as "all". -/
@[noinline] def cpiClaimReward (percProg dex mkt splitPda mint dexVault destTok tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.claimReward
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mint     0 0
  writeMeta (metas + 64) dexVault 1 0
  writeMeta (metas + 80) destTok  1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mint
  writeAccountInfo (infos + 224) dexVault
  writeAccountInfo (infos + 280) destTok
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `DepositBuffer` (Op 24, VaultOps.lean:175-200)
    `[dex(w), mkt(w), splitPda(s), bufTok(w), mint, dexVault(w), tokProg]`: the splitter donates
    `amount > 0` from its own token account into `Market.buffer` (`B_m`). -/
@[noinline] def cpiDepositBuffer (percProg dex mkt splitPda bufTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositBuffer
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) bufTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) bufTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `DepositCollateral` (Op 6, VaultOps.lean:36-58)
    `[dex(w), pfl(w), splitPda(s), srcTok(w), mint, dexVault(w), tokProg]`: any signer may deposit
    into any portfolio of the Dex (the owner check is on withdraw only, VaultOps.lean:71). -/
@[noinline] def cpiDepositCollateral (percProg dex pfl splitPda srcTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) pfl      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) srcTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Instructions -/

/-- Op 0 (`InitLauncher`): one-shot immutable launcher configuration.
    Accounts (7): `0. cfg (W, S)` fresh 480 B owned by this program, `1. percProg`,
    `2. dex` (Core `Dex` owned by `percProg`), `3. protocolOwner`, `4. insModuleProg`
    (Toly's InsuranceModule), `5. oracleAdapterProg` (Toly's OracleAdapter), `6. vaultProg`
    (Toly's PercolatorVault).
    Ix data (184 B): `[0, pad×7, protocolBps:u64, bufferBps:u64, minTradeFeeBps:u64,
    bufCooldown:u64, bufDelay:u64, feedOwner0:32, feedOwner1:32, feedOwner2:32, gateSlot:32, lpBps:u64]`
    (bytes 144..176 are the BetaGate pin slot of the gate hook, beta-gate/launcher-gate-hook.patch).
    v4 option: `ix.len >= 216` carries `feedRelayProg:32` at 184 (FeedRelay program; absent/zero = relay class off). -/
def handleInitLauncher (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 184) Err.invalidInstructionData
  let percProg      ← AccountView.nextCursor cfg
  let dex           ← AccountView.nextCursor percProg
  let protocolOwner ← AccountView.nextCursor dex
  let imProg        ← AccountView.nextCursor protocolOwner
  let oaProg        ← AccountView.nextCursor imProg
  let pvProg        ← AccountView.nextCursor oaProg
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup protocolOwner
  requireNonDup imProg; requireNonDup oaProg; requireNonDup pvProg
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  checkCoreDex dex percProg
  let protocolBps    ← loadU64 ix.ptr 8
  let bufferBps      ← loadU64 ix.ptr 16
  let minTradeFeeBps ← loadU64 ix.ptr 24
  let bufCooldown    ← loadU64 ix.ptr 32
  let bufDelay       ← loadU64 ix.ptr 40
  let lpBps          ← loadU64 ix.ptr 176
  SolanaM.require (protocolBps <= BPS_DEN && bufferBps <= BPS_DEN - protocolBps &&
                   lpBps <= BPS_DEN - protocolBps - bufferBps) LErr.badParams
  SolanaM.require (minTradeFeeBps >= 1 && minTradeFeeBps <= 1000) LErr.badParams
  SolanaM.require (bufCooldown <= InsuranceModule.MAX_COOLDOWN_SLOTS &&
                   bufDelay <= InsuranceModule.MAX_WITHDRAW_DELAY_SLOTS) LErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_LCFG
  storeU8  cData CfgOff.version 3
  pubkeyCopy (cData + CfgOff.percProg)          (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)               (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.quoteMint)         (AccountView.dataPtr dex + DexOff.quoteMint)
  pubkeyCopy (cData + CfgOff.protocolOwner)     (AccountView.keyPtr protocolOwner)
  pubkeyCopy (cData + CfgOff.insModuleProg)     (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oaProg)
  storeU64 cData CfgOff.protocolBps protocolBps
  storeU64 cData CfgOff.bufferBps bufferBps
  storeU64 cData CfgOff.minTradeFeeBps minTradeFeeBps
  storeU64 cData CfgOff.bufCooldown bufCooldown
  storeU64 cData CfgOff.bufDelay bufDelay
  pubkeyCopy (cData + CfgOff.feedOwner0) (ix.ptr + 48)
  pubkeyCopy (cData + CfgOff.feedOwner1) (ix.ptr + 80)
  pubkeyCopy (cData + CfgOff.feedOwner2) (ix.ptr + 112)
  pubkeyCopy (cData + CfgOff.vaultProg) (AccountView.keyPtr pvProg)
  storeU64 cData CfgOff.lpBps lpBps
  -- v4 (optional, ix.len >= 216): pin the FeedRelay program so `Activate` accepts the relay oracle class
  if ix.len >= 216 then pubkeyCopy (cData + CfgOff.feedRelayProg) (ix.ptr + 184)

/-- Op 1 (`LaunchMarket`): create a Core market whose fees only this program can claim.
    Accounts (9): `0. cfg (W)`, `1. mrec (W, S)` fresh 256 B owned by this program,
    `2. creator (S)`, `3. percProg`, `4. dex (W)`, `5. mkt (W)` fresh 464 B owned by `percProg`,
    `6. mint`, `7. oracleAuth`, `8. splitPda` (`["lspl", mrec, bump]`).
    Ix data (152 B, `LaunchIx`). -/
def handleLaunchMarket (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= LaunchIx.size) Err.invalidInstructionData
  let mrec        ← AccountView.nextCursor cfg
  let creator    ← AccountView.nextCursor mrec
  let percProg   ← AccountView.nextCursor creator
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let oracleAuth ← AccountView.nextCursor mint
  let splitPda   ← AccountView.nextCursor oracleAuth
  requireNonDup cfg; requireNonDup mrec; requireNonDup creator; requireNonDup percProg
  requireNonDup dex; requireNonDup mkt; requireNonDup mint; requireNonDup oracleAuth
  requireNonDup splitPda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  -- `mrec` must sign (blocks a 2-tx front-run that binds someone else's record).
  SolanaM.require (← AccountView.isSigner mrec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature

  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  checkCoreDex dex percProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner

  let bump ← loadU8 ix.ptr LaunchIx.bump
  verifySplitPda mrec splitPda bump progId
  let tradeFeeBps ← loadU64 ix.ptr LaunchIx.tradeFeeBps
  SolanaM.require (tradeFeeBps >= (← loadU64 cData CfgOff.minTradeFeeBps)) LErr.feeTooLow
  -- Fronting is off (RC rule), so insurance has no withdraw role: `insuranceAuth = 0`.
  SolanaM.require (← keyIsZero (ix.ptr + LaunchIx.insuranceAuth)) LErr.badInsuranceAuth
  -- The buffer (first-loss, staker yield) belongs to Toly's InsuranceModule buffer pool of
  -- THIS market with the launcher's cooldown/delay: nobody else can ever withdraw `B_m`.
  verifyBufPoolPda (AccountView.keyPtr mkt) (← loadU64 cData CfgOff.bufCooldown)
    (← loadU64 cData CfgOff.bufDelay) (← loadU8 ix.ptr LaunchIx.bufBump)
    (cData + CfgOff.insModuleProg) (ix.ptr + LaunchIx.bufferAuth)

  -- Core validates every risk parameter and the fresh market account (SimpleOps.lean:66-143).
  cpiCreateMarket percProg dex mkt mint oracleAuth splitPda ix.ptr

  -- Read back the birth fields this program relies on (written by Core, immutable from now on).
  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) LErr.birthMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.birthMismatch
  SolanaM.require ((← loadU16 mData MktOff.maxFrontBps) == 0) LErr.birthMismatch
  SolanaM.require ((← loadU64 mData MktOff.tradeFeeBps) == tradeFeeBps) LErr.birthMismatch
  requireKeyEq (mData + MktOff.bufferAuth) (ix.ptr + LaunchIx.bufferAuth) LErr.birthMismatch
  SolanaM.require (← keyIsZero (mData + MktOff.insuranceAuth)) LErr.birthMismatch
  let marketId ← loadU64 mData MktOff.marketId

  let protocolBps ← loadU64 cData CfgOff.protocolBps
  let rData := AccountView.dataPtr mrec
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_LREC
  storeU8  rData RecOff.splitBump bump
  pubkeyCopy (rData + RecOff.cfg)     (AccountView.keyPtr cfg)
  pubkeyCopy (rData + RecOff.market)  (AccountView.keyPtr mkt)
  pubkeyCopy (rData + RecOff.creator) (AccountView.keyPtr creator)
  storeU64 rData RecOff.marketId marketId
  storeU64 rData RecOff.protocolBps protocolBps
  storeU64 rData RecOff.launchSlot (← getSlot)
  storeU64 rData RecOff.tradeFeeBps tradeFeeBps
  storeU64 rData RecOff.bufferBps (← loadU64 cData CfgOff.bufferBps)
  storeU64 rData RecOff.lpBps (← loadU64 cData CfgOff.lpBps)
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.marketCount) 1
  storeU64 cData CfgOff.marketCount cnt
  log64 EVT_LAUNCH marketId protocolBps tradeFeeBps cnt

/-- Op 2 (`Distribute`): permissionless split of everything accrued on a launched market.
    Accounts (12): `0. cfg`, `1. mrec (W)`, `2. percProg`, `3. dex (W)`, `4. mkt (W)`,
    `5. splitPda`, `6. mint`, `7. dexVault (W)`, `8. protocolTok (W)`, `9. creatorTok (W)`,
    `10. tokProg`, `11. bufTok (W)` (token account of `splitPda`, transit for the buffer and LP
    shares), `12. lpPfl (W)` (the bound vault portfolio; ignored while no vault is bound).
    Ix data (1 B): `[2]`. -/
def handleDistribute (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 13) Err.notEnoughAccountKeys
  let mrec        ← AccountView.nextCursor cfg
  let percProg    ← AccountView.nextCursor mrec
  let dex         ← AccountView.nextCursor percProg
  let mkt         ← AccountView.nextCursor dex
  let splitPda    ← AccountView.nextCursor mkt
  let mint        ← AccountView.nextCursor splitPda
  let dexVault    ← AccountView.nextCursor mint
  let protocolTok ← AccountView.nextCursor dexVault
  let creatorTok  ← AccountView.nextCursor protocolTok
  let tokProg     ← AccountView.nextCursor creatorTok
  let bufTok      ← AccountView.nextCursor tokProg
  let lpPfl       ← AccountView.nextCursor bufTok
  requireNonDup cfg; requireNonDup mrec; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup splitPda; requireNonDup mint; requireNonDup dexVault
  requireNonDup protocolTok; requireNonDup creatorTok; requireNonDup tokProg; requireNonDup bufTok
  requireNonDup lpPfl
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  -- Same Core market instance as at birth, and its immutable recipient is our PDA.
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.badSplitPda
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  checkDestTok protocolTok tokProg mint (cData + CfgOff.protocolOwner)
  checkDestTok creatorTok tokProg mint (rData + RecOff.creator)
  checkDestTok bufTok tokProg mint (AccountView.keyPtr splitPda)

  let avail ← loadU64 mData MktOff.rewardAccrued
  SolanaM.require (avail > 0) LErr.nothingAccrued
  let pAmt ← mulDiv64 avail (← loadU64 rData RecOff.protocolBps) BPS_DEN
  -- Op 24 accepts only ACTIVE / WINDDOWN (VaultOps.lean:191): afterwards the buffer leg is 0.
  let st ← loadU8 mData MktOff.status
  let bAmt ← if st == STATUS_ACTIVE || st == STATUS_WINDDOWN then
      mulDiv64 avail (← loadU64 rData RecOff.bufferBps) BPS_DEN
    else pure 0
  -- LP leg only once a vault is bound (`BindVault`); Core Op 6 has no market-status gate.
  let lpBound := !(← keyIsZero (rData + RecOff.lpPortfolio))
  let lAmt ← if lpBound then mulDiv64 avail (← loadU64 rData RecOff.lpBps) BPS_DEN else pure 0
  if lpBound then
    requireKeyEq (AccountView.keyPtr lpPfl) (rData + RecOff.lpPortfolio) LErr.badVault
  let cAmt ← checkedSub64 (← checkedSub64 (← checkedSub64 avail pAmt) bAmt) lAmt
  let bump ← loadU8 rData RecOff.splitBump
  if pAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg pAmt
      (AccountView.keyPtr mrec) bump
  if bAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg bAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg bAmt
      (AccountView.keyPtr mrec) bump
  if lAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg lAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositCollateral percProg dex lpPfl splitPda bufTok mint dexVault tokProg lAmt
      (AccountView.keyPtr mrec) bump
  if cAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault creatorTok tokProg cAmt
      (AccountView.keyPtr mrec) bump
  -- Core debited exactly `pAmt + bAmt + lAmt + cAmt = avail` (VaultOps.lean:266).
  SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == 0) LErr.birthMismatch

  storeU64 rData RecOff.cumProtocol (← checkedAdd64 (← loadU64 rData RecOff.cumProtocol) pAmt)
  storeU64 rData RecOff.cumBuffer   (← checkedAdd64 (← loadU64 rData RecOff.cumBuffer) bAmt)
  storeU64 rData RecOff.cumLp       (← checkedAdd64 (← loadU64 rData RecOff.cumLp) lAmt)
  storeU64 rData RecOff.cumCreator  (← checkedAdd64 (← loadU64 rData RecOff.cumCreator) cAmt)
  let nd ← checkedAdd64 (← loadU64 rData RecOff.distributions) 1
  storeU64 rData RecOff.distributions nd
  log64 EVT_DISTRIBUTE pAmt bAmt cAmt nd
  if lAmt > 0 then log64 EVT_LP_SHARE lAmt 0 0 nd

/-- v4 oracle class: the market's `oracleAuth` is the PDA of a FeedRelay mode-1 cfg (FeedRelay.lean).
    The relay cfg must be owned by the pinned FeedRelay program, bound to THIS market instance and
    this Core, guarded by the protocol key (`protocolOwner`; production: Squads vault), its source owner
    on the allowlist, and `mkt.oracleAuth == PDA["frly", relayCfg, pdaBump]` under the relay program. -/
def checkRelayOracle (cData : Ptr) (relay mkt : AccountView) (mData : Ptr) (marketId : UInt64) :
    SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) LErr.badRelay
  let rData := AccountView.dataPtr relay
  SolanaM.require ((← loadU32 rData FeedRelay.CfgOff.magic) == FeedRelay.MAGIC_FRLY) LErr.badRelay
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.mode) == 1) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) LErr.badRelay
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.marketId) == marketId) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.percProg) (cData + CfgOff.percProg) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (cData + CfgOff.protocolOwner) LErr.badRelay
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rData FeedRelay.CfgOff.pdaBump)
    (cData + CfgOff.feedRelayProg) (mData + MktOff.oracleAuth) LErr.badRelay
  let so := rData + FeedRelay.CfgOff.sourceOwner
  let ok0 ← allowEntry cData CfgOff.feedOwner0 so
  let ok1 ← allowEntry cData CfgOff.feedOwner1 so
  let ok2 ← allowEntry cData CfgOff.feedOwner2 so
  SolanaM.require (ok0 || ok1 || ok2) LErr.feedNotAllowed

/-- Op 3 (`Activate`): permissionless; marks a launched market `verified` once its two
    remaining birth roles are Toly's companions, bound to THIS market:
    - `mkt.oracleAuth == PDA_OA(["orac", adapterCfg, pdaBump])` of the pinned OracleAdapter,
      the adapter is bound to `(percProg, mkt)` and its pinned feed owner is on the allowlist;
    - `mkt.bufferAuth` is an initialized InsuranceModule buffer pool (`poolKind = 1`) of this
      market instance with the launcher's cooldown/delay (IM wrote it, so its PDA is runtime-checked).
    Accounts (5): `0. cfg`, `1. mrec (W)`, `2. mkt`, `3. adapterCfg`, `4. bufPool`. Ix data: `[3]`. -/
def handleActivate (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mrec    ← AccountView.nextCursor cfg
  let mkt     ← AccountView.nextCursor mrec
  let adp     ← AccountView.nextCursor mkt
  let bufPool ← AccountView.nextCursor adp
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup adp; requireNonDup bufPool
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) == 0) LErr.alreadyActive
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch

  -- Oracle: Toly's OracleAdapter for this market (default), or (v4) a FeedRelay mode-1 cfg when the
  -- 4th account is owned by the pinned FeedRelay program. Both: bound to THIS market, allowed source owner.
  let isRelay ← if (← keyIsZero (cData + CfgOff.feedRelayProg)) then pure false
                else pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.feedRelayProg)
  if isRelay then
    checkRelayOracle cData adp mkt mData marketId
  else
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
    SolanaM.require ((← AccountView.dataLen adp) >= OracleAdapter.AdpOff.size) LErr.badAdapter
    let aData := AccountView.dataPtr adp
    SolanaM.require ((← loadU32 aData OracleAdapter.AdpOff.magic) == OracleAdapter.MAGIC_ADAPTER) LErr.badAdapter
    requireKeyEq (aData + OracleAdapter.AdpOff.market) (AccountView.keyPtr mkt) LErr.badAdapter
    requireKeyEq (aData + OracleAdapter.AdpOff.percProg) (cData + CfgOff.percProg) LErr.badAdapter
    verifyPda3 OracleAdapter.TAG_ORAC_AUTH (AccountView.keyPtr adp)
      (← loadU8 aData OracleAdapter.AdpOff.pdaBump) (cData + CfgOff.oracleAdapterProg)
      (mData + MktOff.oracleAuth) LErr.badAdapter
    let fo := aData + OracleAdapter.AdpOff.feedOwner
    let ok0 ← allowEntry cData CfgOff.feedOwner0 fo
    let ok1 ← allowEntry cData CfgOff.feedOwner1 fo
    let ok2 ← allowEntry cData CfgOff.feedOwner2 fo
    SolanaM.require (ok0 || ok1 || ok2) LErr.feedNotAllowed

  -- Buffer: the initialized IM buffer pool of this market instance.
  requireKeyEq (AccountView.keyPtr bufPool) (mData + MktOff.bufferAuth) LErr.badBufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr bufPool) (cData + CfgOff.insModuleProg)) LErr.badBufferAuth
  SolanaM.require ((← AccountView.dataLen bufPool) == InsuranceModule.InsPoolOff.size) LErr.badBufferAuth
  let pData := AccountView.dataPtr bufPool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) LErr.badBufferAuth
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) LErr.badBufferAuth
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) LErr.badBufferAuth
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == marketId) LErr.badBufferAuth

  storeU8 rData RecOff.verified (if isRelay then 2 else 1) -- 1 = OracleAdapter class, 2 = FeedRelay class (v4)
  pubkeyCopy (rData + RecOff.adapterCfg) (AccountView.keyPtr adp) -- adapter cfg, or the relay cfg when verified == 2
  log64 EVT_ACTIVATE marketId 0 0 0

/-- Op 4 (`BindVault`): permissionless, one-shot. Pins the Core portfolio of a Toly
    `PercolatorVault` as the LP-share destination of a launched market. The vault must be owned by the
    pinned vault program, bound to the same Core program and Dex, list this market's `marketId` in
    its immutable `allowedMarkets` (PV:103, :469), and `lpPfl` must be its `vaultPortfolio` (PV:96).
    Accounts (5): `0. cfg`, `1. mrec (W)`, `2. mkt`, `3. pvVault`, `4. lpPfl`. Ix data: `[4]`. -/
def handleBindVault (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mrec  ← AccountView.nextCursor cfg
  let mkt   ← AccountView.nextCursor mrec
  let pv    ← AccountView.nextCursor mkt
  let lpPfl ← AccountView.nextCursor pv
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup pv; requireNonDup lpPfl
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require (← keyIsZero (rData + RecOff.lpPortfolio)) LErr.vaultAlreadyBound
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pv) (cData + CfgOff.vaultProg)) LErr.badVault
  SolanaM.require ((← AccountView.dataLen pv) == PercolatorVault.PvOff.size) LErr.badVault
  let vData := AccountView.dataPtr pv
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (cData + CfgOff.percProg) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (cData + CfgOff.dex) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr lpPfl) LErr.badVault
  let cnt := (← loadU8 vData PercolatorVault.PvOff.allowedCount).toUInt64
  let a := vData + PercolatorVault.PvOff.allowedMarkets
  let h0 ← if cnt > 0 then pure ((← loadU64 a 0)  == marketId) else pure false
  let h1 ← if cnt > 1 then pure ((← loadU64 a 8)  == marketId) else pure false
  let h2 ← if cnt > 2 then pure ((← loadU64 a 16) == marketId) else pure false
  let h3 ← if cnt > 3 then pure ((← loadU64 a 24) == marketId) else pure false
  let h4 ← if cnt > 4 then pure ((← loadU64 a 32) == marketId) else pure false
  let h5 ← if cnt > 5 then pure ((← loadU64 a 40) == marketId) else pure false
  let h6 ← if cnt > 6 then pure ((← loadU64 a 48) == marketId) else pure false
  let h7 ← if cnt > 7 then pure ((← loadU64 a 56) == marketId) else pure false
  SolanaM.require (h0 || h1 || h2 || h3 || h4 || h5 || h6 || h7) LErr.badVault

  pubkeyCopy (rData + RecOff.lpPortfolio) (AccountView.keyPtr lpPfl)
  log64 EVT_BIND_VAULT marketId 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitLauncher input
  else if op == 1 then handleLaunchMarket input
  else if op == 2 then handleDistribute input
  else if op == 3 then handleActivate input
  else if op == 4 then handleBindVault input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Launcher
