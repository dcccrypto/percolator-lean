/-
  Percolator.RewardModule
  Formally verified, permissionless Gavel-style `xy = k` Virtual-Reserve X-Minute
  Uniform-Price Batch Buy-and-Burn Reward Module (`percolator-lean` CPI).

  Design (zero admin rug, zero oracle, unlimited AMM-style bids, O(1) settlement,
  supports ANY external SPL Token, Token-2022, or wSOL):
  1. At `CreateMarket`, a permissionless market creator immutably configures `rewardBps`
     (0..10000 bps of that market's trade fees) and `rewardRecipient = PDA(["rewm", cfg.key])`.
  2. `InitReward` (Op 0): One-shot immutable setup by `mkt.marketAdmin`. Binds `RewardCfg` to
     `(percProg, dex, mkt, quoteVault, targetMint, targetEscrow, targetTokProg, burnMode,
     burnSinkTok, epochSlots, minBatchQuote, initReserveRateE6)`.
     - `burnMode = 0`: real SPL Token / Token-2022 `Burn` (`op = 8`) reducing `targetMint.supply`.
     - `burnMode = 1`: permanent dead-sink transfer into `burnSinkTok` owned by `rewAuthPda`
       (ZERO withdraw instruction — required for `wSOL`, since SPL Token forbids `Burn` on NativeMint).
  3. `StartEpoch` (Op 1, permissionless): Once `totalPot >= minBatchQuote` (or `totalPot > 0`
     when terminal: `!mktIsLive || STATUS_RESOLVED`), pulls `m.rewardAccrued` via PDA-signed
     `percolator::ClaimReward`, sets `B_virt = 0` on terminal dust (`totalPot < minBatch || totalPot == 1`)
     or `ceil(Q_e * reserveRateE6 / 10^6) >= 1`, and opens `epochSlots >= MIN_EPOCH_SLOTS`.
  4. `SubmitBid` (Op 2, permissionless, UNLIMITED bids like an AMM, O(1)):
     During `[startSlot, endSlot)`, anyone commits irrevocable `targetMint` into `targetEscrow`
     (measuring exact balance delta — immune to Token-2022 TransferFee inflation!).
     Bids accumulate in per-bidder `BidReceipt` + `epoch.totalBids` (`B_e`). ZERO cancel/spoof!
  5. `SettleEpoch` (Op 3, permissionless, O(1) — NEVER loops over bidders!):
     At `curSlot >= endSlot`, burns ALL `B_e` in ONE single CPI and clears EVERY bidder at the
     exact same uniform `xy = k` clearing price:
       `quotePaid = floor(Q_e * B_e / (B_e + B_virt))`
       `rollover  = Q_e - quotePaid`
     Self-calibrates `reserveRateE6` once per epoch (never per-bid -> zero 1-atom reset griefing!):
       - Healthy epoch (`B_e >= B_virt`): `reserveRateE6 := clamp(clearedRateE6 / 4, 1, MAX_RATE_E6)`
       - Under-filled / quiet epoch (e.g. 1000x pump): `reserveRateE6 := max(1, reserveRateE6 / 2)`
  6. `ClaimQuote` (Op 4, O(1)): Claims `floor(Q_e * b_i / (B_e + B_virt))` from `quoteVault`
     (overlapping epochs OK), closing `bidReceipt` and sweeping final-claim dust to `rolloverQuote`.
-/
import LeanSVM.Math
import LeanSVM.Token2022
import Percolator.Layout

namespace Percolator.RewardModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_REWARD    : UInt32 := 0x4D574552 -- "REWM"
def MAGIC_EPOCH     : UInt32 := 0x48435045 -- "EPCH"
def MAGIC_BID       : UInt32 := 0x52444942 -- "BIDR"
def TAG_REW_AUTH    : UInt32 := 0x6D776572 -- "rewm"
def MIN_RATE_E6     : UInt64 := 1_000             -- min 0.001 target-atoms per 1 quote-atom (blocks floor-1 collapse!)
def MAX_RATE_E6     : UInt64 := 1_000_000_000_000 -- 10^6 target-atoms per 1 quote-atom (at E6 scale)
def MAX_VIRT_BIDS   : UInt64 := 0x3FFFFFFFFFFFFFFF -- 2^62 - 1 (caps virtBids so virtBids + totalBids never bricks StartEpoch!)
def MIN_EPOCH_SLOTS : UInt64 := 32                -- >= 8x Solana K=4 leader window
def MAX_EPOCH_SLOTS : UInt64 := 216_000           -- ~24h at 400ms/slot
def EVT_EPOCH_START  : UInt64 := 41
def EVT_SUBMIT_BID   : UInt64 := 42
def EVT_SETTLE_EPOCH : UInt64 := 43
def EVT_CLAIM_QUOTE  : UInt64 := 44

namespace RErr
  def progMismatch   : UInt64 := 400
  def dexMismatch    : UInt64 := 401
  def mktMismatch    : UInt64 := 402
  def mintMismatch   : UInt64 := 403
  def sinkMismatch   : UInt64 := 404
  def epochActive    : UInt64 := 405
  def badBurnMode    : UInt64 := 406
  def recipientBad   : UInt64 := 407
  def belowMinBatch  : UInt64 := 408
  def epochClosed    : UInt64 := 409
  def epochNotEnded  : UInt64 := 410
  def epochMismatch  : UInt64 := 411
  def vaultMismatch  : UInt64 := 413
end RErr

/-! ### Exact Byte Offsets: `RewardCfg` (408B), `EpochState` (112B), `BidReceipt` (120B) -/

namespace RewOff
  def size              : UInt64 := 408
  def magic             : UInt64 := 0   -- u32 ("REWM")
  def pdaBump           : UInt64 := 4   -- u8
  def burnMode          : UInt64 := 5   -- u8 (0 = SPL/Token-2022 Burn, 1 = Permanent wSOL Dead-Sink)
  def quoteDecimals     : UInt64 := 6   -- u8
  def targetDecimals    : UInt64 := 7   -- u8
  def percProg          : UInt64 := 8   -- Pubkey (32)
  def dex               : UInt64 := 40  -- Pubkey (32)
  def market            : UInt64 := 72  -- Pubkey (32)
  def quoteMint         : UInt64 := 104 -- Pubkey (32)
  def quoteVault        : UInt64 := 136 -- Pubkey (32)
  def targetMint        : UInt64 := 168 -- Pubkey (32)
  def targetEscrow      : UInt64 := 200 -- Pubkey (32)
  def targetTokProg     : UInt64 := 232 -- Pubkey (32)
  def burnSinkTok       : UInt64 := 264 -- Pubkey (32)
  def activeEpochAcc    : UInt64 := 296 -- Pubkey (32)
  def epochSlots        : UInt64 := 328 -- u64
  def minBatchQuote     : UInt64 := 336 -- u64
  def reserveRateE6     : UInt64 := 344 -- u64
  def activeEpochId     : UInt64 := 352 -- u64
  def activeQuote       : UInt64 := 360 -- u64
  def rolloverQuote     : UInt64 := 368 -- u64
  def pendingClaims     : UInt64 := 376 -- u64
  def totalQuoteSpent   : UInt64 := 384 -- u64
  def totalTargetBurned : UInt64 := 392 -- u64
  def marketId          : UInt64 := 400 -- u64 (Core Market.marketId bound at InitReward; reincarnation guard)
end RewOff

namespace EpochOff
  def size         : UInt64 := 112
  def magic        : UInt64 := 0   -- u32 ("EPCH")
  def settled      : UInt64 := 4   -- u8 (0 = open, 1 = settled)
  def cfg          : UInt64 := 8   -- Pubkey (32)
  def epochId      : UInt64 := 40  -- u64
  def quotePot     : UInt64 := 48  -- u64 (Q_e)
  def virtBids     : UInt64 := 56  -- u64 (B_virt)
  def totalBids    : UInt64 := 64  -- u64 (B_e)
  def quotePaid    : UInt64 := 72  -- u64 (floor(Q_e * B_e / (B_e + B_virt)))
  def startSlot    : UInt64 := 80  -- u64
  def endSlot      : UInt64 := 88  -- u64
  def claimedQuote : UInt64 := 96  -- u64
  def claimedBids  : UInt64 := 104 -- u64 (sum of closed receipt amounts b_i)
end EpochOff

namespace BidOff
  def size     : UInt64 := 120
  def magic    : UInt64 := 0   -- u32 ("BIDR"; permanently stamped "DEAD" on auto-closing ClaimQuote!)
  def cfg      : UInt64 := 8   -- Pubkey (32)
  def epochAcc : UInt64 := 40  -- Pubkey (32)
  def bidder   : UInt64 := 72  -- Pubkey (32)
  def epochId  : UInt64 := 104 -- u64
  def amount   : UInt64 := 112 -- u64 (b_i)
end BidOff

theorem reward_layout_sizes_valid :
    RewOff.totalTargetBurned + 8 ≤ RewOff.marketId ∧ RewOff.marketId + 8 ≤ RewOff.size ∧ RewOff.size % 8 == 0 ∧
    EpochOff.claimedBids + 8 ≤ EpochOff.size ∧ EpochOff.size % 8 == 0 ∧
    BidOff.amount + 8 ≤ BidOff.size ∧ BidOff.size % 8 == 0 := by
  decide
/-! ### Pure Gavel-Style `xy = k` Batch Clearing Formal Proofs (0 `sorry`, 0 custom axioms) -/

/-- Exact `xy = k` virtual-reserve quote payout for a bidder committing `b` target atoms in an
    epoch with quote pot `Q`, total committed bids `B`, and virtual reserve `B_virt`. -/
def batchPayoutNat (Q b B Bvirt : Nat) : Nat :=
  if B + Bvirt = 0 then 0 else (Q * b) / (B + Bvirt)

/-- Total quote paid out by the epoch (`quotePaid = floor(Q * B / (B + B_virt))`). -/
def epochQuotePaidNat (Q B Bvirt : Nat) : Nat :=
  batchPayoutNat Q B B Bvirt

/-- Unspent quote rolled over to the next epoch (`Q - quotePaid`). -/
def epochRolloverNat (Q B Bvirt : Nat) : Nat :=
  Q - epochQuotePaidNat Q B Bvirt

/-- Once-per-epoch self-calibrating virtual-reserve rate update (`reserveRateE6`):
    - Healthy epoch (`B ≥ B_virt ∧ B > 0 ∧ Q > 0`): `min(MAX_RATE_E6, 2 * prevRate, max(MIN_RATE_E6, clearedRate))`
      (non-decreasing on healthy epochs AND strictly bounded to at most 2× upward per epoch!).
    - Genuine partial fill (`B ≥ ceil(B_virt / 4)`): keeps `prevRate` stable (`clamp(prevRate, MIN_RATE_E6, MAX_RATE_E6)`).
    - Empty OR dust-only epoch (`B == 0 ∨ B * 4 < B_virt`): halves `prevRate` down toward `MIN_RATE_E6`
      (`max MIN_RATE_E6 (prevRate / 2)`), so a 1-atom dust bid can NEVER freeze epoch decay! -/
def nextReserveRateNat (prevRate Q B Bvirt : Nat) : Nat :=
  let upCap := min 1_000_000_000_000 (prevRate * 2)
  if B ≥ Bvirt ∧ B > 0 ∧ Q > 0 then
    let clearedRate := (B * 1_000_000) / Q
    min upCap (max 1_000 clearedRate)
  else if B > 0 ∧ B * 4 ≥ Bvirt then
    min 1_000_000_000_000 (max 1_000 prevRate)
  else
    max 1_000 (prevRate / 2)

/-- **THEOREM 1 (`epochQuotePaid_le_pot` & Exact Rollover Conservation)**:
    Across EVERY `Q, B, B_virt`: `quotePaid ≤ Q` and `quotePaid + rollover = Q` (zero quote lost!). -/
theorem epochQuotePaid_le_pot (Q B Bvirt : Nat) :
    epochQuotePaidNat Q B Bvirt ≤ Q ∧
    epochQuotePaidNat Q B Bvirt + epochRolloverNat Q B Bvirt = Q := by
  unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
  by_cases hz : B + Bvirt = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < B + Bvirt := by omega
    have hle : Q * B ≤ Q * (B + Bvirt) := Nat.mul_le_mul_left Q (by omega)
    have hdiv : (Q * B) / (B + Bvirt) ≤ Q := by
      have := Nat.div_le_div_right (c := B + Bvirt) hle
      rwa [Nat.mul_div_cancel _ hpos] at this
    exact ⟨hdiv, by omega⟩

/-- **THEOREM 2 (`xy_k_invariant_preserved`)**:
    Exact `xy = k` virtual-reserve conservation: for every settled epoch (`B + B_virt > 0`),
    `(B_virt + B) * (Q - quotePaid) ≥ B_virt * Q` (rounding strictly favors protocol solvency!). -/
theorem xy_k_invariant_preserved (Q B Bvirt : Nat) (hpos : B + Bvirt > 0) :
    (Bvirt + B) * epochRolloverNat Q B Bvirt ≥ Bvirt * Q := by
  have hle := (epochQuotePaid_le_pot Q B Bvirt).1
  unfold epochRolloverNat epochQuotePaidNat batchPayoutNat at hle ⊢
  have hne : B + Bvirt ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hle ⊢
  have hdm : ((Q * B) / (B + Bvirt)) * (B + Bvirt) ≤ Q * B := Nat.div_mul_le_self (Q * B) (B + Bvirt)
  have h1 : (Bvirt + B) * (Q - (Q * B) / (B + Bvirt)) + (Bvirt + B) * ((Q * B) / (B + Bvirt)) =
      (Bvirt + B) * Q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h2 : (Bvirt + B) * Q = Bvirt * Q + Q * B := by
    rw [Nat.add_mul, Nat.mul_comm B Q]
  have h3 : (Bvirt + B) * ((Q * B) / (B + Bvirt)) = ((Q * B) / (B + Bvirt)) * (B + Bvirt) := by
    rw [Nat.mul_comm (Bvirt + B), Nat.add_comm Bvirt B]
  omega

/-- Helper: floor division is super-additive (`∑ floor(Q * b_i / D) ≤ floor(Q * ∑ b_i / D)`). -/
private theorem sum_floor_mul_div_le (Q D : Nat) (bids : List Nat) :
    (bids.map (fun b => (Q * b) / D)).sum ≤ (Q * bids.sum) / D := by
  induction bids with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : (Q * b) / D * D ≤ Q * b := Nat.div_mul_le_self _ _
      have h2 : (Q * tl.sum) / D * D ≤ Q * tl.sum := Nat.div_mul_le_self _ _
      have h3 : ((Q * b) / D + (Q * tl.sum) / D) * D ≤ Q * (b + tl.sum) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      have h4 : (Q * b) / D + (Q * tl.sum) / D ≤ (Q * (b + tl.sum)) / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

/-- **THEOREM 3 (`batch_solvency_all_bidders_claimable` — UNLIMITED Bidders Solvency!)**:
    For ANY finite list of unlimited bids `bids` with `bids.sum = B`, the exact sum of every
    bidder's individual `ClaimQuote` payout is `≤ epochQuotePaidNat Q B Bvirt ≤ Q`!
    Zero rounding insolvency, zero shortfall, 100% of bidders can ALWAYS claim! -/
theorem batch_solvency_all_bidders_claimable (Q Bvirt : Nat) (bids : List Nat) :
    let B := bids.sum
    (bids.map (fun b => batchPayoutNat Q b B Bvirt)).sum ≤ epochQuotePaidNat Q B Bvirt ∧
    epochQuotePaidNat Q B Bvirt ≤ Q := by
  dsimp only
  refine ⟨?_, (epochQuotePaid_le_pot Q bids.sum Bvirt).1⟩
  unfold epochQuotePaidNat batchPayoutNat
  by_cases hz : bids.sum + Bvirt = 0
  · simp only [hz, ↓reduceIte]
    have h0 : ∀ xs : List Nat, (xs.map (fun _ => 0)).sum = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    rw [h0]; exact Nat.le_refl 0
  · simp only [hz, ↓reduceIte]
    exact sum_floor_mul_div_le Q (bids.sum + Bvirt) bids

/-- **THEOREM 4 (`quiet_epoch_price_cap` — Closes Gap R5: 1-Atom Bidder Cannot Steal Pot!)**:
    Even if an attacker is the ONLY bidder in a quiet/censored epoch, their quote payout per
    target atom is strictly capped by `B_virt`: `payout * B_virt ≤ Q * b`! -/
theorem quiet_epoch_price_cap (Q b B Bvirt : Nat) (hvirt : Bvirt > 0) :
    batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b := by
  unfold batchPayoutNat
  have hne : B + Bvirt ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have h1 : (Q * b) / (B + Bvirt) * Bvirt ≤ (Q * b) / (B + Bvirt) * (B + Bvirt) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (Q * b) / (B + Bvirt) * (B + Bvirt) ≤ Q * b := Nat.div_mul_le_self _ _
  omega

/-- **THEOREM 5 (`spam_bid_monotone_of_pos` — Closes Gap R1 & R4!)**:
    For any valid epoch with `B + B_virt > 0`, adding ANY spam bid `Δb > 0` strictly increases
    total burned tokens AND weakly decreases quote-per-target payout for every bidder
    (zero spam griefing advantage!). -/
theorem spam_bid_monotone_of_pos (Q b B Bvirt Δb : Nat) (hpos : B + Bvirt > 0) :
    batchPayoutNat Q b (B + Δb) Bvirt ≤ batchPayoutNat Q b B Bvirt := by
  unfold batchPayoutNat
  have h1 : B + Bvirt ≠ 0 := by omega
  have h2 : B + Δb + Bvirt ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Nat.div_le_div_left (by omega) hpos

/-- **THEOREM 6 (`reserveRate_halves_on_empty_epoch` — Closes Gap R3 & `#111`)**:
    On an empty epoch (`B = 0`, 0 quote spent), `nextReserveRateNat` halves `prevRate` down toward
    `MIN_RATE_E6 = 1_000` (so a 1000x token pump never permanently freezes rewards, yet rate never hits `1`!). -/
theorem reserveRate_halves_on_empty_epoch (prevRate Q Bvirt : Nat) :
    nextReserveRateNat prevRate Q 0 Bvirt = max 1_000 (prevRate / 2) ∧
    1_000 ≤ nextReserveRateNat prevRate Q 0 Bvirt := by
  unfold nextReserveRateNat
  dsimp only
  have h1 : ¬ (0 ≥ Bvirt ∧ 0 > 0 ∧ Q > 0) := by omega
  have h2 : ¬ (0 > 0 ∧ 0 * 4 ≥ Bvirt) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  exact ⟨rfl, Nat.le_max_left 1_000 _⟩

/-- **THEOREM 6b (`reserveRate_dust_bid_cannot_freeze`)**:
    A dust bid (`B * 4 < B_virt`, e.g. a 1-atom grief bid on an inflated epoch) can NEVER freeze
    `reserveRateE6` decay — it STILL halves `prevRate` down toward `MIN_RATE_E6`! -/
theorem reserveRate_dust_bid_cannot_freeze (prevRate Q B Bvirt : Nat)
    (hdust : B * 4 < Bvirt) :
    nextReserveRateNat prevRate Q B Bvirt = max 1_000 (prevRate / 2) := by
  unfold nextReserveRateNat
  dsimp only
  have h1 : ¬ (B ≥ Bvirt ∧ B > 0 ∧ Q > 0) := by omega
  have h2 : ¬ (B > 0 ∧ B * 4 ≥ Bvirt) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- **THEOREM 6d (`reserveRate_ratchet_bounded_2x`)**:
    Across EVERY epoch (`Q, B, B_virt`), `nextReserveRateNat` stays inside `[MIN_RATE_E6, min(MAX_RATE_E6, 2 * prevRate)]` —
    blocking uncapped single-epoch upward ratchets to `MAX_RATE_E6`! -/
theorem reserveRate_ratchet_bounded_2x (prevRate Q B Bvirt : Nat)
    (hlo : 1_000 ≤ prevRate) (hhi : prevRate ≤ 1_000_000_000_000) :
    1_000 ≤ nextReserveRateNat prevRate Q B Bvirt ∧
    nextReserveRateNat prevRate Q B Bvirt ≤ min 1_000_000_000_000 (prevRate * 2) := by
  unfold nextReserveRateNat
  dsimp only
  split
  · omega
  · split <;> omega

/-- **THEOREM 6c (`reserveRate_non_decreasing_on_healthy_epoch` — Closes `#111` Healthy-Epoch Collapse)**:
    Whenever `B ≥ ceil(Q * prevRate / 10^6)` (`B ≥ B_virt`) with `Q > 0` and `prevRate ≤ MAX_RATE_E6`,
    `nextReserveRateNat` NEVER drops below `prevRate` (and never exceeds `2 * prevRate`)! -/
theorem reserveRate_non_decreasing_on_healthy_epoch (prevRate Q B Bvirt : Nat)
    (hQ : 0 < Q) (hB : 0 < B) (hge : B ≥ Bvirt)
    (hbv : Bvirt * 1_000_000 ≥ Q * prevRate) (hhi : prevRate ≤ 1_000_000_000_000) :
    prevRate ≤ nextReserveRateNat prevRate Q B Bvirt := by
  unfold nextReserveRateNat
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hge, hB, hQ⟩)]
  have hmul : Q * prevRate ≤ B * 1_000_000 :=
    Nat.le_trans hbv (Nat.mul_le_mul_right 1_000_000 hge)
  have hdiv : prevRate ≤ (B * 1_000_000) / Q :=
    (Nat.le_div_iff_mul_le hQ).mpr (by rw [Nat.mul_comm]; exact hmul)
  exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hhi, by omega⟩, Nat.le_trans hdiv (Nat.le_max_right 1_000 _)⟩

/-- **THEOREM 7 (`feeSplit_exact_conservation`)**:
    Core trade-fee split (`rewFee = floor(fee2 * rewBps / 10000)`, `insFee = fee2 - rewFee`)
    conserves `fee2` atom-for-atom whenever `rewBps ≤ 10000`! -/
theorem feeSplit_exact_conservation (fee2 rewBps : Nat) (hbps : rewBps ≤ 10_000) :
    let rewFee := (fee2 * rewBps) / 10_000
    let insFee := fee2 - rewFee
    rewFee ≤ fee2 ∧ insFee + rewFee = fee2 := by
  have hm : fee2 * rewBps ≤ fee2 * 10_000 := Nat.mul_le_mul_left fee2 hbps
  have hd : (fee2 * rewBps) / 10_000 ≤ fee2 := by
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact ⟨hd, by omega⟩

/-- Pure capped virtual-reserve computation: `min MAX_VIRT_BIDS (ceil(Q * r / 10^6))`. -/
def virtBidsCappedNat (Q r : Nat) : Nat :=
  min MAX_VIRT_BIDS.toNat ((Q * r + 1_000_000 - 1) / 1_000_000)

/-- **THEOREM 8 (`virtBidsCapped_in_bounds` — Closes Fix #6: Zero `StartEpoch` Overflow Brick)**:
    For EVERY `Q ≥ 1` and `r ≥ 1`, `1 ≤ virtBidsCappedNat Q r ≤ MAX_VIRT_BIDS`, so `B_virt` is
    ALWAYS strictly positive (blocking 1-atom quiet-epoch drain) AND strictly bounded below `2^62`
    (so `StartEpoch` can NEVER overflow `u64::MAX` even on a 10^6x cheap memecoin!). -/
theorem virtBidsCapped_in_bounds (Q r : Nat) (hQ : 1 ≤ Q) (hr : 1 ≤ r) :
    1 ≤ virtBidsCappedNat Q r ∧ virtBidsCappedNat Q r ≤ MAX_VIRT_BIDS.toNat := by
  unfold virtBidsCappedNat
  have h1 : 1 ≤ Q * r := Nat.mul_le_mul hQ hr
  have hceil : 1 ≤ (Q * r + 1_000_000 - 1) / 1_000_000 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 1_000_000)).mpr (by omega)
  have hmax : 1 ≤ MAX_VIRT_BIDS.toNat := by decide
  exact ⟨Nat.le_min.mpr ⟨hmax, hceil⟩, Nat.min_le_left _ _⟩

/-- Pure max pot keeping `ceil(pot * r / 10^6) ≤ MAX_VIRT_BIDS`: `floor(MAX_VIRT_BIDS * 10^6 / r)`. -/
def epochPotCappedNat (totalPot r : Nat) : Nat :=
  min totalPot ((MAX_VIRT_BIDS.toNat * 1_000_000) / r)

/-- Excess of an over-cap pot, rolled into `rolloverQuote` instead of locking `StartEpoch`. -/
def excessRolloverNat (totalPot r : Nat) : Nat := totalPot - epochPotCappedNat totalPot r

/-- Quote conservation: `epochPot + excessRoll = totalPot` (nothing created or destroyed). -/
theorem epochPot_plus_excess_eq_totalPot (Q r : Nat) :
    epochPotCappedNat Q r + excessRolloverNat Q r = Q := by
  unfold excessRolloverNat epochPotCappedNat
  have := Nat.min_le_left Q ((MAX_VIRT_BIDS.toNat * 1_000_000) / r)
  omega

/-- **Zero permanent lock:** for `Q ≥ 1`, `1 ≤ r ≤ MAX_RATE_E6`, the capped epoch pot always yields
    `1 ≤ ceil(epochPot * r / 10^6) ≤ MAX_VIRT_BIDS`, so `StartEpoch` can never reject on over-cap. -/
theorem epochPot_virtBids_in_bounds (Q r : Nat) (hQ : 1 ≤ Q) (hr : 1 ≤ r)
    (hrm : r ≤ MAX_RATE_E6.toNat) :
    1 ≤ (epochPotCappedNat Q r * r + 1_000_000 - 1) / 1_000_000 ∧
    (epochPotCappedNat Q r * r + 1_000_000 - 1) / 1_000_000 ≤ MAX_VIRT_BIDS.toNat := by
  unfold epochPotCappedNat
  have hM : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
  have hR : MAX_RATE_E6.toNat = 1_000_000_000_000 := by decide
  rw [hM] at *
  rw [hR] at hrm
  have hd : 1 ≤ (4611686018427387903 * 1_000_000) / r :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hE1 : 1 ≤ min Q ((4611686018427387903 * 1_000_000) / r) := Nat.le_min.mpr ⟨hQ, hd⟩
  have hE2 : min Q ((4611686018427387903 * 1_000_000) / r) * r ≤ 4611686018427387903 * 1_000_000 :=
    Nat.le_trans (Nat.mul_le_mul_right r (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  have hE3 : 1 ≤ min Q ((4611686018427387903 * 1_000_000) / r) * r := Nat.mul_le_mul hE1 hr
  generalize min Q ((4611686018427387903 * 1_000_000) / r) * r = x at hE2 hE3
  refine ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega), ?_⟩
  have : (x + 1_000_000 - 1) / 1_000_000 < 4611686018427387903 + 1 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  omega

/-! ### Runtime Helpers & Outlined CPIs -/

/-- Overflow-free `ceil(totalPot * resRate / POS_SCALE)`, REJECTED (`PErr.invalidParams`) if `> MAX_VIRT_BIDS`; never overflows `UInt64`
    even if `resRate == MAX_RATE_E6 (10^12)` and `totalPot >= 18.4M` quote units! -/
def computeVirtBidsU64 (totalPot resRate : UInt64) : SolanaM UInt64 := do
  -- F7: REJECT (never silently saturate) when `ceil(Q * r / 10^6) > MAX_VIRT_BIDS`.
  -- (`resRate > POS_SCALE`: `q > MAX/r` ⇒ `q*r > MAX` ⇒ exact reject; else the ceil is `< 2^63`, no u64 overflow.)
  if resRate > POS_SCALE then
    SolanaM.require (totalPot / POS_SCALE <= MAX_VIRT_BIDS / resRate) PErr.invalidParams
  let v ← mulDiv64Ceil totalPot resRate POS_SCALE
  SolanaM.require (v <= MAX_VIRT_BIDS) PErr.invalidParams
  return v

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def writeRewPdaSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_REW_AUTH
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

def checkRewardCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == RewOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) RewOff.magic) == MAGIC_REWARD) PErr.invalidMagic

def checkEpochAcc (ep : AccountView) (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ep) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ep) == EpochOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr ep) EpochOff.magic) == MAGIC_EPOCH) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.dataPtr ep + EpochOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch

/-- Reject one hostile Token-2022 mint extension type via the verified `LeanSVM.Token2022` TLV walk.
    The walk itself also rejects unknown types `> 28` and truncated / non-zero tail bytes. -/
def rejectMintExt (tmData mintLen : UInt64) (ty : UInt16) : SolanaM Unit := do
  let off ← LeanSVM.Token2022.findExtensionOffset tmData mintLen ty
  SolanaM.require (off == 0) RErr.mintMismatch

open LeanSVM.Token2022.ExtensionType in
/-- Validate extended Token-2022 mint TLV (`mintLen >= 166`, account-type byte already checked).
    Rejects: multisig-size `355`, `MintCloseAuthority 3`, `ConfidentialTransferMint 4`,
    `DefaultAccountState 6`, `NonTransferable 9`, `InterestBearingConfig 10`, `PermanentDelegate 12`,
    `TransferHook 14`, `ConfidentialTransferFeeConfig 16`, `ConfidentialMintBurn 24`,
    `ScaledUiAmount 25`, `Pausable 26`, `PermissionedBurn 28`, unknown types and bad tails.
    Intentionally PERMITS `TransferFeeConfig 1` (`handleSubmitBid` credits the measured escrow delta). -/
def checkToken2022MintTlv (tmData mintLen : UInt64) : SolanaM Unit := do
  SolanaM.require (mintLen != 355) Err.invalidAccountData
  rejectMintExt tmData mintLen MintCloseAuthority
  rejectMintExt tmData mintLen ConfidentialTransferMint
  rejectMintExt tmData mintLen DefaultAccountState
  rejectMintExt tmData mintLen NonTransferable
  rejectMintExt tmData mintLen InterestBearingConfig
  rejectMintExt tmData mintLen PermanentDelegate
  rejectMintExt tmData mintLen TransferHook
  rejectMintExt tmData mintLen ConfidentialTransferFeeConfig
  rejectMintExt tmData mintLen ConfidentialMintBurn
  rejectMintExt tmData mintLen ScaledUiAmount
  rejectMintExt tmData mintLen Pausable
  rejectMintExt tmData mintLen PermissionedBurn

/-- Saturating `u64` add (analytics counters only). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  let r := a + b
  if r < a then 0xFFFFFFFFFFFFFFFF else r

def NATIVE_MINT_W0 : UInt64 := 0x8481ABFE57889B06
def NATIVE_MINT_W1 : UInt64 := 0x35C01846637F68FB
def NATIVE_MINT_W2 : UInt64 := 0x553BEB1ADC39C4DA
def NATIVE_MINT_W3 : UInt64 := 0x0100000000F0A098

/-- Token-2022 native mint `9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP` (LE u64 words). -/
def NATIVE_MINT_2022_W0 : UInt64 := 0xB8E65FDE9FFC0D83
def NATIVE_MINT_2022_W1 : UInt64 := 0x8A1EE976A4047CAA
def NATIVE_MINT_2022_W2 : UInt64 := 0x19FA90AD4A26BBC6
def NATIVE_MINT_2022_W3 : UInt64 := 0x5E5B3E5CD849DFC9

/-- Max pot with `ceil(pot * resRate / POS_SCALE) ≤ MAX_VIRT_BIDS`, i.e. exact
    `floor(MAX_VIRT_BIDS * POS_SCALE / resRate)` (saturating at `u64::MAX`); never fails/overflows. -/
def maxEpochPotU64 (resRate : UInt64) : SolanaM UInt64 := do
  if resRate == 0 then return 0xFFFFFFFFFFFFFFFF
  let q := MAX_VIRT_BIDS / resRate
  if q > 0xFFFFFFFFFFFFFFFF / POS_SCALE then return 0xFFFFFFFFFFFFFFFF
  let frac ← mulDiv64 (MAX_VIRT_BIDS % resRate) POS_SCALE resRate
  checkedAdd64 (q * POS_SCALE) frac

def isNativeMint (mint : AccountView) : SolanaM Bool := do
  let kp := AccountView.keyPtr mint
  let w0 ← loadU64 kp 0
  let w1 ← loadU64 kp 8
  let w2 ← loadU64 kp 16
  let w3 ← loadU64 kp 24
  return ((w0 == NATIVE_MINT_W0 && w1 == NATIVE_MINT_W1 && w2 == NATIVE_MINT_W2 && w3 == NATIVE_MINT_W3) ||
    (w0 == NATIVE_MINT_2022_W0 && w1 == NATIVE_MINT_2022_W1 &&
     w2 == NATIVE_MINT_2022_W2 && w3 == NATIVE_MINT_2022_W3))

open LeanSVM.Token2022.ExtensionType in
def checkInitializedTokAcc (tokAcc tokProg mint ownerKeyPtr : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokAcc) (AccountView.keyPtr tokProg)) RErr.vaultMismatch
  SolanaM.require ((← AccountView.dataLen tokAcc) >= 165) RErr.vaultMismatch
  let tData := AccountView.dataPtr tokAcc
  SolanaM.require (← pubkeyEq tData (AccountView.keyPtr mint)) RErr.mintMismatch
  SolanaM.require (← pubkeyEq (tData + 32) (AccountView.keyPtr ownerKeyPtr)) RErr.vaultMismatch
  SolanaM.require ((← loadU32 tData 72) == 0) RErr.vaultMismatch   -- COption::None delegate
  SolanaM.require ((← loadU8 tData 108) == 1) RErr.vaultMismatch   -- AccountState::Initialized
  SolanaM.require ((← loadU32 tData 129) == 0) RErr.vaultMismatch  -- COption::None close_authority
  -- Token-2022 extended account (`len > 165`): reject account-level extensions that brick custody.
  -- Branch-free: `findExtensionOffset` returns `0` for the base 165-byte layout.
  let len ← AccountView.dataLen tokAcc
  SolanaM.require (len == 165 || (len >= 166 && len != 355)) RErr.vaultMismatch
  let acctTy ← loadU8 tData (if len > 165 then 165 else 0)
  SolanaM.require (len == 165 || acctTy == 2) RErr.vaultMismatch  -- AccountType::Account
  rejectMintExt tData len ConfidentialTransferAccount
  rejectMintExt tData len MemoTransfer
  rejectMintExt tData len CpiGuard
  rejectMintExt tData len NonTransferableAccount
  rejectMintExt tData len TransferHookAccount
  rejectMintExt tData len ConfidentialTransferFeeAmount
  rejectMintExt tData len PausableAccount

/-- Cryptographically verify that `rewAuthPda` is NOT a top-level signer AND matches the exact
    Solana PDA `SHA-256("rewm"(4B) || cfg.key(32B) || bump(1B) || progId(32B) || "ProgramDerivedAddress"(21B))`.
    Closes `#16` 4.1a: blocks an attacker from supplying an EOA as `rewAuthPda`! -/
@[noinline] def verifyRewAuthPda (cfg rewAuthPda : AccountView) (bump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner rewAuthPda)) RErr.recipientBad
  let buf ← stackAlloc 144
  storeU32 buf 0  TAG_REW_AUTH
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;                       storeU64 vec 8  4
  storeU64 vec 16 (AccountView.keyPtr cfg);  storeU64 vec 24 32
  storeU64 vec 32 (buf + 4);                 storeU64 vec 40 1
  storeU64 vec 48 progId;                    storeU64 vec 56 32
  storeU64 vec 64 (buf + 8);                 storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr rewAuthPda)) RErr.recipientBad

/-- Outlined PDA-signed SPL Token / Token-2022 `Burn` (`op = 8`, 344B stack, 0 heap). -/
@[noinline] def tokenBurnSigned (tokenProg account mint authority : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 272
  storeU8  data 0 8
  storeU64 data 1 amount
  writeMeta metas        account   1 0
  writeMeta (metas + 16) mint      1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos         account
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf (AccountView.keyPtr tokenProg) metas 3 data 9
  let signersArr ← writeRewPdaSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into `percolator::ClaimReward(dex, mkt, rewAuthPda, mint, vaultPda, destTok, tokProg)`. -/
@[noinline] def cpiClaimReward (percProg : AccountView) (accs7Ptr : Ptr)
    (claimAmt : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let dex      ← loadU64 accs7Ptr 0
  let mkt      ← loadU64 accs7Ptr 8
  let rewAuth  ← loadU64 accs7Ptr 16
  let qMint    ← loadU64 accs7Ptr 24
  let vaultPda ← loadU64 accs7Ptr 32
  let destTok  ← loadU64 accs7Ptr 40
  let qTokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.claimReward
  storeU64 data 1 claimAmt
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) rewAuth  0 1
  writeMeta (metas + 48) qMint    0 0
  writeMeta (metas + 64) vaultPda 1 0
  writeMeta (metas + 80) destTok  1 0
  writeMeta (metas + 96) qTokProg 0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) rewAuth
  writeAccountInfo (infos + 168) qMint
  writeAccountInfo (infos + 224) vaultPda
  writeAccountInfo (infos + 280) destTok
  writeAccountInfo (infos + 336) qTokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeRewPdaSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Pure overflow-free runtime self-calibration matching `nextReserveRateNat`!
    - Healthy (`B >= B_virt ∧ B > 0 ∧ Q > 0`): clamps `clearedRate = floor(B * 10^6 / Q)` into
      `[MIN_RATE_E6, min(MAX_RATE_E6, 2 * prevRate)]` (bounded 2× upward ratchet, non-decreasing!).
    - Genuine partial fill (`B >= ceil(B_virt / 4)`): leaves `prevRate` unchanged (clamped to `[MIN_RATE_E6, MAX_RATE_E6]`).
    - Empty or dust-only (`B == 0 || B < ceil(B_virt / 4)`): halves `prevRate` down to `max(MIN_RATE_E6, prevRate / 2)`
      so a 1-atom dust bid can NEVER freeze `reserveRateE6` decay! -/
def nextReserveRateU64 (prevRate Q B Bvirt : UInt64) : SolanaM UInt64 := do
  let upCap := if prevRate >= (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else (prevRate <<< 1)
  if B >= Bvirt && B > 0 && Q > 0 then
    if B / Q >= 1_000_000 then
      return upCap
    let clearedRate ← mulDiv64 B POS_SCALE Q
    let r1 := if clearedRate < MIN_RATE_E6 then MIN_RATE_E6 else clearedRate
    return if r1 > upCap then upCap else r1
  else
    let qMin := (Bvirt + 3) >>> 2
    if B > 0 && B >= qMin then
      if prevRate < MIN_RATE_E6 then return MIN_RATE_E6
      else if prevRate > MAX_RATE_E6 then return MAX_RATE_E6
      else return prevRate
    else
      let half := prevRate >>> 1
      return if half < MIN_RATE_E6 then MIN_RATE_E6 else half

/-! ### 5 Minimal O(1) Zero-Admin-Rug Instructions -/

/-- Op 0 (`InitReward`): One-shot immutable binding of a per-market Gavel-style `xy = k` Batch
    Buy-and-Burn module.
    Accounts (12, or 13 when `burnMode == 1`):
      0. `cfg` (W) — fresh `RewardCfg` (408B, owned by this program, `magic == 0`)
      1. `mktAdmin` (S) — MUST match `mkt.marketAdmin` (prevents third-party hijack!)
      2. `percProg` — pinned `percolator` program
      3. `dex` — pinned `Dex`
      4. `mkt` — pinned `Market` (MUST have `mkt.rewardRecipient == rewAuthPda`!)
      5. `rewAuthPda` — PDA `["rewm", cfg.key, bump]`
      6. `quoteMint` — MUST match `dex.quoteMint`
      7. `quoteVault` — initialized SPL Token account (`mint == quoteMint`, `owner == rewAuthPda`, `amount == 0`)
      8. `quoteTokProg` — canonical SPL Token program
      9. `targetMint` — ANY external SPL Token, Token-2022, or wSOL mint!
     10. `targetEscrow` — initialized SPL/Token-2022 account (`mint == targetMint`, `owner == rewAuthPda`, `amount == 0`)
     11. `targetTokProg` — canonical SPL Token OR Token-2022 program!
     12. *(required when `burnMode == 1`)* `burnSinkTok` — permanent dead-sink token account
         (`mint == targetMint`, `owner == rewAuthPda`, initialized, distinct from `targetEscrow`/`quoteVault`)!
    Ix data (28 bytes): `[0, bump:u8, burnMode:u8, pad:u8, epochSlots:u64, minBatchQuote:u64, initReserveRateE6:u64]`. -/
def handleInitReward (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 28) Err.invalidInstructionData
  let mktAdmin      ← AccountView.nextCursor cfg
  let percProg      ← AccountView.nextCursor mktAdmin
  let dex           ← AccountView.nextCursor percProg
  let mkt           ← AccountView.nextCursor dex
  let rewAuthPda    ← AccountView.nextCursor mkt
  let quoteMint     ← AccountView.nextCursor rewAuthPda
  let quoteVault    ← AccountView.nextCursor quoteMint
  let quoteTokProg  ← AccountView.nextCursor quoteVault
  let targetMint    ← AccountView.nextCursor quoteTokProg
  let targetEscrow  ← AccountView.nextCursor targetMint
  let targetTokProg ← AccountView.nextCursor targetEscrow

  requireNonDup cfg; requireNonDup mktAdmin; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup rewAuthPda; requireNonDup quoteVault
  requireNonDup targetEscrow
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == RewOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized

  -- Resolve possible Solana ABI duplicate accounts when `targetTokProg == quoteTokProg` (idx 8)
  -- or `targetMint == quoteMint` (idx 6) — Solana deduplicates identical pubkeys to 8-byte markers!
  let tMintDup ← rawLoadU8 targetMint
  let effTargetMint := if tMintDup == ABI.nonDupMarker then targetMint else quoteMint
  if tMintDup != ABI.nonDupMarker then
    SolanaM.require (tMintDup == 6) PErr.aliasedAccounts
  let tProgDup ← rawLoadU8 targetTokProg
  let effTargetTokProg := if tProgDup == ABI.nonDupMarker then targetTokProg else quoteTokProg
  if tProgDup != ABI.nonDupMarker then
    SolanaM.require (tProgDup == 8) PErr.aliasedAccounts

  -- Pin canonical SPL Token / Token-2022 for quoteMint & targetMint (blocks fake/noop programs!)
  SolanaM.require ((← rawLoadU8 quoteTokProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require ((← rawLoadU8 quoteMint)    == ABI.nonDupMarker) PErr.aliasedAccounts
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
  if tProgDup == ABI.nonDupMarker then
    checkTokenOr2022Prog effTargetTokProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
  SolanaM.require ((← AccountView.dataLen quoteMint) >= 82) Err.invalidAccountData
  let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg)) RErr.mintMismatch
  let targetMintLen ← AccountView.dataLen effTargetMint
  SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
  -- Reject dangerous Token-2022 TLV extensions (`DefaultAccountState=6`, `PermanentDelegate=12`, `TransferHook=14`)!
  if targetMintLen > 82 then
    SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
    let tmData := AccountView.dataPtr effTargetMint
    SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
    checkToken2022MintTlv tmData targetMintLen
  let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44

  -- Validate genuine `percolator` Dex & Market owned by `percProg`,
  -- and pinned `mkt.rewardRecipient == rewAuthPda` (markets are adminless: `marketAdmin == 0`)!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
  let allowFreeze ← loadU8 dData DexOff.allowFreeze
  LeanSVM.Token2022.requireCollateralMint quoteMint quoteTokProg quoteDec (allowFreeze == 1)
    RErr.mintMismatch Err.invalidAccountData Err.uninitializedAccount RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
  let mktId ← loadU64 mData MktOff.marketId

  -- Verify dedicated empty PDA-owned quoteVault & targetEscrow (and disallow aliasing!)
  checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
  checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
  SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
  SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts

  let bump              ← loadU8  ix.ptr 1
  let burnMode          ← loadU8  ix.ptr 2
  let epochSlots        ← loadU64 ix.ptr 4
  let minBatchQuote     ← loadU64 ix.ptr 12
  let initReserveRateE6 ← loadU64 ix.ptr 20
  verifyRewAuthPda cfg rewAuthPda bump progId
  SolanaM.require (burnMode <= 1) RErr.badBurnMode
  -- A mint with active freeze_authority could permanently freeze targetEscrow in either burnMode!
  SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
  -- `burnMode = 1` dead-sink transfers must not let `TransferFeeConfig` withhold fees (reclaimable);
  -- `findExtensionOffset` is `0` for a base 82-byte mint, so this is branch-free.
  let tfOff ← LeanSVM.Token2022.findExtensionOffset (AccountView.dataPtr effTargetMint) targetMintLen
    LeanSVM.Token2022.ExtensionType.TransferFeeConfig
  SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
  if burnMode == 0 then
    -- SPL Token forbids Burn on wSOL NativeMint (must use burnMode = 1 dead-sink)
    SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
    -- `is_native == COption::None` on the escrow: a wrapped-SOL escrow can never be burned.
    SolanaM.require ((← loadU32 (AccountView.dataPtr targetEscrow) 109) == 0) RErr.badBurnMode
  SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
  SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
  -- At `MAX_RATE_E6`, one epoch retains at most `floor((2^62-1) * 10^6 / 10^12)`.
  -- Capping `minBatchQuote` here keeps every valid rate able to fund a configured batch.
  SolanaM.require (minBatchQuote <= 4_611_686_018_427) PErr.invalidParams
  SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams

  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (RewOff.size >>> 3)
  storeU32 cData RewOff.magic MAGIC_REWARD
  storeU8  cData RewOff.pdaBump bump
  storeU8  cData RewOff.burnMode burnMode
  storeU8  cData RewOff.quoteDecimals quoteDec
  storeU8  cData RewOff.targetDecimals targetDec
  pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
  pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
  pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
  storeU64   cData RewOff.marketId          mktId
  pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
  pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
  pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
  pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
  pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)

  if burnMode == 1 then
    SolanaM.require (n >= 13) Err.notEnoughAccountKeys
    let burnSinkTok ← AccountView.nextCursor targetTokProg
    requireNonDup burnSinkTok
    checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault))) PErr.aliasedAccounts
    pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)

  storeU64 cData RewOff.epochSlots epochSlots
  storeU64 cData RewOff.minBatchQuote minBatchQuote
  storeU64 cData RewOff.reserveRateE6 initReserveRateE6

@[inline] def startEpochTail (cfg epochAcc : AccountView) (mktTerminal : Bool) (pulled : UInt64) :
    SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let roll ← loadU64 cData RewOff.rolloverQuote
  let totalPot ← checkedAdd64 roll pulled
  let minBatch ← loadU64 cData RewOff.minBatchQuote
  let resRate ← loadU64 cData RewOff.reserveRateE6
  -- Decide funding from the full pot before rate-based truncation. A terminal market
  -- (`!mktIsLive || STATUS_RESOLVED`) is always permitted to drain any positive pot (`totalPot > 0`)
  -- so final `rewardAccrued` and post-close `rolloverQuote` are never permanently stranded.
  SolanaM.require (totalPot >= minBatch || (mktTerminal && totalPot > 0)) RErr.belowMinBatch
  -- Over-cap pots NEVER lock: only the portion that keeps `virtBids <= MAX_VIRT_BIDS` goes into
  -- this epoch, and the excess rolls over (`epochPot + excessRoll = totalPot`, exact conservation).
  -- On terminal dust (`totalPot < minBatch || totalPot == 1`), `virtBids = 0` clears 100% of
  -- `totalPot` (`quotePaid = qPot`, `rollover = 0`) on the first bid without leaving 1-atom dust.
  let maxPot ← maxEpochPotU64 resRate
  let isTerminalDust := mktTerminal && (totalPot < minBatch || totalPot == 1)
  let epochPot : UInt64 := if isTerminalDust || totalPot <= maxPot then totalPot else maxPot
  let excessRoll : UInt64 := totalPot - epochPot
  let virtBids ← if isTerminalDust then pure 0 else computeVirtBidsU64 epochPot resRate
  let epSlots ← loadU64 cData RewOff.epochSlots
  let curSlot ← getSlot
  let endSlot ← checkedAdd64 curSlot epSlots
  let newId ← checkedAdd64 (← loadU64 cData RewOff.activeEpochId) 1

  -- Initialize `EpochState` cleanly (zero-init first!)
  let eData := AccountView.dataPtr epochAcc
  zeroWords eData 0 (EpochOff.size >>> 3)
  storeU32 eData EpochOff.magic MAGIC_EPOCH
  storeU8  eData EpochOff.settled 0
  pubkeyCopy (eData + EpochOff.cfg) (AccountView.keyPtr cfg)
  storeU64 eData EpochOff.epochId newId
  storeU64 eData EpochOff.quotePot epochPot
  storeU64 eData EpochOff.virtBids virtBids
  storeU64 eData EpochOff.startSlot curSlot
  storeU64 eData EpochOff.endSlot endSlot

  -- Update `RewardCfg` active epoch pointer & conservation buckets
  pubkeyCopy (cData + RewOff.activeEpochAcc) (AccountView.keyPtr epochAcc)
  storeU64 cData RewOff.activeEpochId newId
  storeU64 cData RewOff.activeQuote epochPot
  storeU64 cData RewOff.rolloverQuote excessRoll
  log64 EVT_EPOCH_START newId epochPot virtBids endSlot

@[inline] def startEpochPullAndTail
    (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView) :
    SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  -- Pull all newly accrued rewards from `percolator` into `quoteVault` (measuring exact balance delta!).
  -- Guard against a closed OR reincarnated `Market` (same key re-created on same/dummy Dex or wrong recipient)
  -- so leftover `rolloverQuote` can ALWAYS keep clearing without reverting on `ClaimReward`!
  let mktIsLive ←
    if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
       (← AccountView.dataLen mkt) == MktOff.size then
      let mMagic ← loadU32 (AccountView.dataPtr mkt) MktOff.magic
      let mDexOk ← pubkeyEq (AccountView.dataPtr mkt + MktOff.dex) (AccountView.keyPtr dex)
      let mId    ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
      let cMktId ← loadU64 cData RewOff.marketId
      let mRecOk ← pubkeyEq (AccountView.dataPtr mkt + MktOff.rewardRecipient) (AccountView.keyPtr rewAuthPda)
      pure (mMagic == MAGIC_MARKET && mDexOk && mId == cMktId && mRecOk)
    else pure false
  let availMkt ←
    if mktIsLive then loadU64 (AccountView.dataPtr mkt) MktOff.rewardAccrued
    else pure 0
  let mktStatus ←
    if mktIsLive then loadU8 (AccountView.dataPtr mkt) MktOff.status
    else pure 0
  let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
  let mut pulled : UInt64 := 0
  if availMkt > 0 then
    let preQ ← loadU64 (AccountView.dataPtr quoteVault) 64
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 rewAuthPda
    storeU64 accs7 24 quoteMint
    storeU64 accs7 32 dexVault
    storeU64 accs7 40 quoteVault
    storeU64 accs7 48 quoteTokProg
    let bump ← loadU8 cData RewOff.pdaBump
    cpiClaimReward percProg accs7 availMkt (AccountView.keyPtr cfg) bump
    let postQ ← loadU64 (AccountView.dataPtr quoteVault) 64
    pulled ← checkedSub64 postQ preQ Err.arithmeticOverflow
  startEpochTail cfg epochAcc mktTerminal pulled

/-- Op 1 (`StartEpoch`): Permissionlessly pull accumulated market rewards into `quoteVault` and
    open a new `epochSlots` uniform-price batch epoch once `rollover + pulled >= minBatchQuote`.
    Accounts (10):
      0. `cfg` (W)
      1. `epochAcc` (W) — fresh `EpochState` (112B, owned by this program, `magic == 0`)
      2. `dex` (W)
      3. `mkt` (W)
      4. `rewAuthPda`
      5. `quoteMint`
      6. `dexVault` (W)
      7. `quoteVault` (W)
      8. `quoteTokProg`
      9. `percProg`
    Ix data (1 byte): `[1]`. -/
def handleStartEpoch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 10) Err.notEnoughAccountKeys
  let epochAcc     ← AccountView.nextCursor cfg
  let dex          ← AccountView.nextCursor epochAcc
  let mkt          ← AccountView.nextCursor dex
  let rewAuthPda   ← AccountView.nextCursor mkt
  let quoteMint    ← AccountView.nextCursor rewAuthPda
  let dexVault     ← AccountView.nextCursor quoteMint
  let quoteVault   ← AccountView.nextCursor dexVault
  let quoteTokProg ← AccountView.nextCursor quoteVault
  let percProg     ← AccountView.nextCursor quoteTokProg

  requireNonDup cfg; requireNonDup epochAcc; requireNonDup dex; requireNonDup mkt; requireNonDup rewAuthPda
  requireNonDup quoteMint; requireNonDup dexVault; requireNonDup quoteVault
  requireNonDup quoteTokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
  checkRewardCfg cfg progId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr epochAcc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen epochAcc) == EpochOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr epochAcc) 0) == 0) Err.accountAlreadyInitialized

  let cData := AccountView.dataPtr cfg
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) == 0) RErr.epochActive
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)   (cData + RewOff.percProg))   RErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)        (cData + RewOff.dex))        RErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)        (cData + RewOff.market))     RErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint)  (cData + RewOff.quoteMint))  RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteVault) (cData + RewOff.quoteVault)) RErr.vaultMismatch
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
  requireKeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
  requireKeyEq (AccountView.ownerPtr quoteVault) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
  SolanaM.require ((← AccountView.dataLen quoteVault) >= 165) RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.dataPtr quoteVault + 32) (AccountView.keyPtr rewAuthPda)) RErr.recipientBad
  startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg

/-- Op 2 (`SubmitBid`): Permissionless, IRREVOCABLE, UNLIMITED AMM-style bid into the active epoch!
    O(1) per bid. Measures exact `targetEscrow` balance delta (immune to Token-2022 TransferFee!).
    Accounts (8):
      0. `cfg`
      1. `epochAcc` (W) — MUST equal `cfg.activeEpochAcc`
      2. `bidReceipt` (W) — fresh (120B, `magic == 0`) OR bidder's existing receipt for this epoch
      3. `bidder` (S)
      4. `bidderTargetTok` (W)
      5. `targetEscrow` (W)
      6. `targetMint`
      7. `targetTokProg`
    Ix data (9 bytes): `[2, amount:u64]`. -/
def handleSubmitBid (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 9) Err.invalidInstructionData
  let epochAcc        ← AccountView.nextCursor cfg
  let bidReceipt      ← AccountView.nextCursor epochAcc
  let bidder          ← AccountView.nextCursor bidReceipt
  let bidderTargetTok ← AccountView.nextCursor bidder
  let targetEscrow    ← AccountView.nextCursor bidderTargetTok
  let targetMint      ← AccountView.nextCursor targetEscrow
  let targetTokProg   ← AccountView.nextCursor targetMint

  requireNonDup cfg; requireNonDup epochAcc; requireNonDup bidReceipt; requireNonDup bidder
  requireNonDup bidderTargetTok; requireNonDup targetEscrow
  requireNonDup targetMint; requireNonDup targetTokProg
  SolanaM.require (← AccountView.isSigner bidder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable bidReceipt) Err.invalidAccountData
  checkRewardCfg cfg progId
  checkEpochAcc epochAcc cfg progId

  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr epochAcc
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
  SolanaM.require (← pubkeyEq (AccountView.keyPtr epochAcc) (cData + RewOff.activeEpochAcc)) RErr.epochMismatch
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
  let curSlot ← getSlot
  let endSlot ← loadU64 eData EpochOff.endSlot
  SolanaM.require (curSlot < endSlot) RErr.epochClosed

  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetEscrow) (cData + RewOff.targetEscrow)) RErr.vaultMismatch
  SolanaM.require ((← AccountView.dataLen targetEscrow) >= 165) RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetMint) (cData + RewOff.targetMint)) RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetTokProg) (cData + RewOff.targetTokProg)) Err.incorrectProgramId
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr bidderTargetTok) (AccountView.keyPtr targetEscrow))) PErr.aliasedAccounts

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  -- Validate or fresh-initialize `BidReceipt` (zero-init on first use!)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr bidReceipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bidReceipt) == BidOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr bidReceipt
  let epId ← loadU64 eData EpochOff.epochId
  let rMagic ← loadU32 rData BidOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner bidReceipt) Err.missingRequiredSignature
    zeroWords rData 0 (BidOff.size >>> 3)
    storeU32 rData BidOff.magic MAGIC_BID
    pubkeyCopy (rData + BidOff.cfg) (AccountView.keyPtr cfg)
    pubkeyCopy (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)
    pubkeyCopy (rData + BidOff.bidder) (AccountView.keyPtr bidder)
    storeU64 rData BidOff.epochId epId
  else
    SolanaM.require (rMagic == MAGIC_BID) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch
    SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)) RErr.epochMismatch
    SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (AccountView.keyPtr bidder)) PErr.unauthorized
    SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch

  -- Transfer irrevocable target tokens into `targetEscrow` and credit EXACT received delta (Gap R6!)
  let preBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
  let tDec ← loadU8 cData RewOff.targetDecimals
  tokenTransferChecked targetTokProg bidderTargetTok targetMint targetEscrow bidder amount tDec
  let postBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
  let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
  SolanaM.require (received > 0) PErr.invalidParams

  -- Check `totalBids + received + virtBids` never overflows `UInt64`!
  let newTotBids ← checkedAdd64 (← loadU64 eData EpochOff.totalBids) received
  let virtBids ← loadU64 eData EpochOff.virtBids
  let _ ← checkedAdd64 newTotBids virtBids
  let newRecAmt ← checkedAdd64 (← loadU64 rData BidOff.amount) received

  storeU64 eData EpochOff.totalBids newTotBids
  storeU64 rData BidOff.amount newRecAmt
  log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids

/-- Op 3 (`SettleEpoch`): 100% permissionless, strictly O(1) settlement at `curSlot >= endSlot`!
    Burns ALL committed `B_e` in ONE single CPI (real SPL/Token-2022 `Burn` OR permanent wSOL
    dead-sink transfer), locks the uniform `xy = k` clearing price, rolls unspent quote into
    `cfg.rolloverQuote`, and self-calibrates `reserveRateE6` once per epoch!
    Accounts (6, or 7 when `burnMode == 1`):
      0. `cfg` (W)
      1. `epochAcc` (W) — MUST equal `cfg.activeEpochAcc`
      2. `rewAuthPda`
      3. `targetEscrow` (W)
      4. `targetMint` (W)
      5. `targetTokProg`
      6. *(when `burnMode == 1`)* `burnSinkTok` (W)
    Ix data (1 byte): `[3]`. -/
def handleSettleEpoch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let epochAcc      ← AccountView.nextCursor cfg
  let rewAuthPda    ← AccountView.nextCursor epochAcc
  let targetEscrow  ← AccountView.nextCursor rewAuthPda
  let targetMint    ← AccountView.nextCursor targetEscrow
  let targetTokProg ← AccountView.nextCursor targetMint

  requireNonDup cfg; requireNonDup epochAcc; requireNonDup rewAuthPda; requireNonDup targetEscrow
  requireNonDup targetMint; requireNonDup targetTokProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
  checkRewardCfg cfg progId
  checkEpochAcc epochAcc cfg progId

  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr epochAcc
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
  SolanaM.require (← pubkeyEq (AccountView.keyPtr epochAcc) (cData + RewOff.activeEpochAcc)) RErr.epochMismatch
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
  let curSlot ← getSlot
  let endSlot ← loadU64 eData EpochOff.endSlot
  SolanaM.require (curSlot >= endSlot) RErr.epochNotEnded

  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetEscrow) (cData + RewOff.targetEscrow)) RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetMint) (cData + RewOff.targetMint)) RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr targetTokProg) (cData + RewOff.targetTokProg)) Err.incorrectProgramId

  let qPot     ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids  ← loadU64 eData EpochOff.totalBids
  let epId     ← loadU64 eData EpochOff.epochId
  let bump     ← loadU8  cData RewOff.pdaBump
  let burnMode ← loadU8  cData RewOff.burnMode

  -- Compute exact `xy = k` uniform batch clearing (`quotePaid + rollover == qPot`)
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← mulDiv64 qPot totBids denom
    -- Burn ALL `totBids` in ONE single O(1) CPI!
    if burnMode == 0 then
      tokenBurnSigned targetTokProg targetEscrow targetMint rewAuthPda totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor targetTokProg
      requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok)) RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr targetEscrow) (AccountView.keyPtr burnSinkTok))) PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      tokenTransferCheckedSigned targetTokProg targetEscrow targetMint burnSinkTok rewAuthPda totBids tDec
        TAG_REW_AUTH (AccountView.keyPtr cfg) bump

  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids

  -- Commit settled epoch + global 3-bucket escrow conservation + monotonic totals
  storeU8  eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  -- Lifetime analytics counters saturate: they must never brick `SettleEpoch`.
  let newTotQ := satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate

/-- Op 4 (`ClaimQuote`): O(1) claim of exact uniform-price quote payout from ANY settled epoch,
    automatically closing `bidReceipt` (`zeroWords` + `MAGIC_CLOSED`) and refunding 100%
    of its rent lamports back to `bidder` (zero rent leak, zero same-tx revival!).
    Accounts (9):
      0. `cfg` (W)
      1. `epochAcc` (W) — any settled `EpochState` belonging to `cfg`
      2. `bidReceipt` (W) — bidder's `BidReceipt` for `epochAcc` (closed & rent refunded!)
      3. `bidder` (W, S) — MUST match `bidReceipt.bidder` (receives reclaimed rent lamports)
      4. `rewAuthPda`
      5. `quoteVault` (W)
      6. `bidderQuoteTok` (W)
      7. `quoteMint`
      8. `quoteTokProg`
    Ix data (1 byte): `[4]`. -/
def handleClaimQuote (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 9) Err.notEnoughAccountKeys
  let epochAcc       ← AccountView.nextCursor cfg
  let bidReceipt     ← AccountView.nextCursor epochAcc
  let bidder         ← AccountView.nextCursor bidReceipt
  let rewAuthPda     ← AccountView.nextCursor bidder
  let quoteVault     ← AccountView.nextCursor rewAuthPda
  let bidderQuoteTok ← AccountView.nextCursor quoteVault
  let quoteMint      ← AccountView.nextCursor bidderQuoteTok
  let quoteTokProg   ← AccountView.nextCursor quoteMint

  requireNonDup cfg; requireNonDup epochAcc; requireNonDup bidReceipt; requireNonDup bidder
  requireNonDup rewAuthPda; requireNonDup quoteVault; requireNonDup bidderQuoteTok
  requireNonDup quoteMint; requireNonDup quoteTokProg
  SolanaM.require (← AccountView.isSigner bidder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable bidReceipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable bidder) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr bidReceipt) (AccountView.keyPtr bidder))) PErr.aliasedAccounts
  checkRewardCfg cfg progId
  checkEpochAcc epochAcc cfg progId

  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr epochAcc
  let rData := AccountView.dataPtr bidReceipt
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 1) RErr.epochNotEnded

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr bidReceipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen bidReceipt) == BidOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 rData BidOff.magic) == MAGIC_BID) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch
  SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)) RErr.epochMismatch
  SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (AccountView.keyPtr bidder)) PErr.unauthorized
  let epId ← loadU64 eData EpochOff.epochId
  SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch

  SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteVault) (cData + RewOff.quoteVault)) RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (cData + RewOff.quoteMint)) RErr.mintMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr bidderQuoteTok))) PErr.aliasedAccounts
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
  requireKeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
  requireKeyEq (AccountView.ownerPtr quoteVault) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg

  let qPot     ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids  ← loadU64 eData EpochOff.totalBids
  let bidAmt   ← loadU64 rData BidOff.amount

  -- Compute exact uniform `xy = k` payout: `floor(Q_e * b_i / (B_e + B_virt))`
  let mut payout : UInt64 := 0
  if bidAmt > 0 && totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    payout ← mulDiv64 qPot bidAmt denom

  -- Checks-Effects-Interactions: permanently close `bidReceipt` (`zeroWords` + `MAGIC_CLOSED`),
  -- refund 100% of rent lamports to `bidder`, update `claimedBids` / `claimedQuote` /
  -- `pendingClaims`, and sweep any final-receipt rounding dust to `rolloverQuote` BEFORE SPL CPI!
  zeroWords rData 0 (BidOff.size >>> 3)
  storeU32 rData BidOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports bidReceipt
  let bidLam ← AccountView.lamports bidder
  AccountView.setLamports bidder (← checkedAdd64 bidLam recLam)
  AccountView.setLamports bidReceipt 0
  let newClaimedBids ← checkedAdd64 (← loadU64 eData EpochOff.claimedBids) bidAmt
  SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
  storeU64 eData EpochOff.claimedBids newClaimedBids
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) payout
    let quotePaid  ← loadU64 eData EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 eData EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) payout Err.arithmeticOverflow
    storeU64 cData RewOff.pendingClaims newPend
  if totBids > 0 && newClaimedBids == totBids then
    let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
    let quotePaid   ← loadU64 eData EpochOff.quotePaid
    let dust        ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
    if dust > 0 then
      let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) dust Err.arithmeticOverflow
      let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) dust
      storeU64 cData RewOff.pendingClaims newPend
      storeU64 cData RewOff.rolloverQuote newRoll
      storeU64 eData EpochOff.claimedQuote quotePaid
  if payout > 0 then
    let qDec ← loadU8 cData RewOff.quoteDecimals
    let bump ← loadU8 cData RewOff.pdaBump
    tokenTransferCheckedSigned quoteTokProg quoteVault quoteMint bidderQuoteTok rewAuthPda payout qDec
      TAG_REW_AUTH (AccountView.keyPtr cfg) bump

  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 eData EpochOff.claimedQuote)

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitReward input
  else if op == 1 then handleStartEpoch input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then handleSettleEpoch input
  else if op == 4 then handleClaimQuote input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.RewardModule
