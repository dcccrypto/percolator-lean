/-
  Companions.RiskController (v9, for the rewritten Core)

  The growth controller (leverage and size from the LP's own capital) and the LevGuard overlay that can only tighten, as a companion
  next to UNMODIFIED Core. One LP portfolio is owned by this program's address `rcPda`, and it is the counterparty of every fill here.
  Spec of the rules: docs/risk-spec-2.11.md (section "v9" first: what changed for the rewritten Core).

  Why a companion can enforce it (Core `Percolator/Core/Impl`):
  - A portfolio's owner is written once, by Op 5. The LP is created here with `owner = rcPda`, so only this program signs for it.
  - Op 11 `Trade` needs both owners' signatures, and Op 23 needs a matcher that the owner chose; the LP never chooses one. So every
    fill against the LP goes through `Trade` below. The rules are checked after the Core call, and a refusal reverts everything.
  - Two users can still trade with each other in Core. A position that did not come from here can be closed INTO the LP. A record per
    portfolio, `TakerRec = PDA["plrt", rcfg, takerPfl]`, holds how many units this portfolio opened THROUGH this program and still
    holds (`Leg.rawBasis`: it moves only when the holder trades or loses the position, never when a side is cut). Each fill splits
    into a covered reduction (up to the record), an uncovered one and an opening part:
      * a pure covered reduction is never gated by the RC's own gates and trades at exactly the mark, for free;
      * any other fill must pass the LP's rules, and its opening part the taker's rules too.

  What the rewritten Core made simpler. One Core fill closes, hands over and opens at once (`TradeFill.fill`): the LP takes over what
  it cannot close, a rest that is worth no contract vanishes with the last contract, and who only closes at the mark needs no margin
  and no young price. So a close of the whole position is ONE order in every state of the two positions. The two receivers of v8,
  `Split`, `Drain` and the exit cases existed only because the old Core refused some of these fills; they are gone. (They could not be
  kept as they were either: Core refuses a trade between two portfolios of one owner, which is what `Drain` was.)

  What can still stop a close, all of it in Core: the holder's or the LP's losses are larger than their money (then Op 12 is due), or
  the LP must take contracts over and lacks the initial margin or a young price for them. The LP lock (`lpCovers`) is there so that the
  second does not happen inside the risk window. Past it: trade with somebody else, or wait for the wind-down, where Core Op 13 closes
  any settled position without a counterparty.

  Instructions (first byte):
  0 InitRisk  `[rcfg(W), payer(S), percProg, dex, mkt, lpPfl(W,S new Core portfolio), rcPda, mrec?]`, 232 bytes, see
              `handleInit`. The payer must control the market's `rewardRecipient` (1039): be it, or be the creator in the Launcher's
              MarketRecord `mrec`. `rcfg` is the PDA ["plrk", mkt, payer] and must be empty: ONE controller per market and creator, a
              second InitRisk always fails. Op 8, twice, makes the account before it.
  1 Trade     `[rcfg(W), percProg, dex, mkt(W), lp(W), rcPda, takerPfl(W), takerOwner(S,W), takerRec(W), systemProgram, others(W)..]`
              `others`: every OTHER market in which the taker holds a position, ascending by market number, at most 8.
              data `[1, takerBuys u8, pos u8, flags u8, 0 u32, qty u64 @8, limitPx u64 @16]`; `pos` = how many of `others` have a
              smaller number than `mkt`; flags bit 0 = reduce-only (cut to what the position is worth, so "close all" = any large
              number); other bits are refused. Before it, in the same transaction, the taker's portfolio needs a Core Refresh (Op 10)
              if there are `others`. The first fill creates `takerRec` (the taker pays).
  2 Crank     `[rcfg(W), mkt, lp]` (anybody)
  3 Report    `[rcfg(W), riskKey(S)]`, data `[3, 0 x7, lCapX100 @8, nMultBps @16, attestedDepth @24]`
  4 SetDials  `[rcfg(W), riskAuth(S), mkt, lp?]`, data `[4, 0 x7, lambda @8, kink @16, utilMax @24, thr0..2 @32, lev1..3 @56, padBps @80
              (optional)]`; raising the stress band needs `lp` and the LP lock (1035); lowering it waits for open records (1036)
  5 LpWithdraw `[rcfg, percProg, dex, lp(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt]`,
              data `[5, 0 x7, amount @8]`. An LP with a position needs a Core Refresh before it in the same transaction.
  6 SyncRec   `[rcfg(W), takerRec(W), takerPfl, mkt]` (anybody): cuts a record to the live position
  7 InitRec   `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]` (anybody): makes a record before the first fill
  8 PrepareCfg `[rcfg(W), mkt, creator, systemProgram]` (anybody): one step towards an empty `rcfg` of this program at its PDA: Allocate,
              then Assign, then nothing. Before it somebody sends the rent (a plain transfer). So nobody can block the address by
              sending lamports to it or by calling this first.
  9 FeedCheck `[rcfg(W), mkt, relayCfg, feed]` (anybody): right before a Trade that is not a covered exit, in the same transaction. It
              checks the mark against the market's public source (Pyth or PushFeed) and leaves a ticket for this slot in the cfg; the next
              Trade or Crank uses the ticket up.
  10 .. 14    removed (12 to 14 were InitReceiver, Split and Drain)
  26 MakeDex  `[dex(W), payer(S,W), percProg, mint, vault(W), token program, System program]` (anybody): one step towards the closed dex
-/
import LeanSVM
import Percolator.Layout
import Companions.FeedRelay
import Companions.PushFeed
import Companions.CoreCompat
import Companions.OldKernels
import Companions.PdaAccounts

namespace Companions.RiskController

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Companions.PdaAccounts

def MAGIC_RCFG : UInt32 := 0x43524C50 -- "PLRC"
def TAG_RC     : UInt32 := 0x63726c70 -- "plrc"
def EVT_INIT   : UInt64 := 151
def EVT_FILL   : UInt64 := 152
def EVT_CRANK  : UInt64 := 153
def EVT_REPORT : UInt64 := 154
def EVT_DIALS  : UInt64 := 155
def EVT_LPWD   : UInt64 := 156
def EVT_SYNC   : UInt64 := 157
def EVT_ROUTE  : UInt64 := 161 -- Trade, before the gates: [1 = quoted as a covered exit, qty sent, what the reduced position was worth, units it gives up]
def EVT_FEED   : UInt64 := 162 -- FeedCheck: [source price, mark, cap, spread]
def EVT_LPWD_CLOSED : UInt64 := 169 -- LpWithdraw after the market was closed [amount, 0, 0, 0]
/-- The largest stress σ (bps of the mark) a cfg may set. -/
def PAD_MAX    : UInt64 := 5000
/-- v8b (PROD-016): the smallest stress σ (bps of the mark; 2000 = 20%). σ is the band of the LP lock `lpCovers`. What a lock
    that holds buys, which parts of it the runtime ensures, and where it is anchored are stated in
    docs/risk-spec-2.11.md ("The risk window", "The anchor") and nowhere else; the formal statement is `CapitalV8.window_path` (made for the old Core: a model only). -/
def PAD_MIN    : UInt64 := 2000
/-- An admissible stress σ (InitRisk, SetDials). -/
def padOk (pad : UInt64) : Bool := PAD_MIN <= pad && pad <= PAD_MAX
/-- v8b default stress σ = PAD_MIN (20%); InitRisk pad 0 = default. -/
def PAD_DEFAULT : UInt64 := 2000

-- Error band 1020-1039 (specs/README.md, risk-v22.md).
namespace RErr
  def progMismatch   : UInt64 := 1020
  def bindMismatch   : UInt64 := 1021 -- dex/market/lpPfl/marketId differ from the cfg
  def badPda         : UInt64 := 1022
  def badParams      : UInt64 := 1023 -- dial / tier / fee validation
  def capacityFull   : UInt64 := 1024 -- users OI on the taker's side would exceed N (GrowthCapacityFull)
  def leverage       : UInt64 := 1025 -- taker below the dynamic IM (GrowthLeverageExceeded)
  def tooYoung       : UInt64 := 1026 -- LevGuard age gate (no opens before t0 + minAge)
  def limitPrice     : UInt64 := 1027
  def unauthorized   : UInt64 := 1028 -- risk key / risk authority / lp authority
  def oiLock         : UInt64 := 1029 -- LP withdrawal would strand open capacity
  def birthMismatch  : UInt64 := 1030
  def lpCapacity     : UInt64 := 1031 -- a non-exit RC fill would grow W past N = λ·C/P, or grow it off an ACTIVE market
  def recMismatch    : UInt64 := 1032 -- takerRec is not this (rcfg, takerPfl)'s record / not a record
  -- 1037 and 1038 are retired (Split); 1033 and 1034 had another meaning before v9
  def lpLock         : UInt64 := 1035 -- a fill (or a higher stress band) that the LP cannot margin on its worst side
  def recordsOpen    : UInt64 := 1036 -- LpWithdraw or a lower stress band while holders have records on an ACTIVE market
  def feedProof      : UInt64 := 1033 -- FeedCheck: not this market's relay account and feed
  def feedGate       : UInt64 := 1034 -- the price is catching up: relay halted, source old or unsure, or further from the mark than the pool's spread (at most
                                      --  0.3 %); or a fill that needs a ticket has none, or (user market) leaves more open interest than the feed's cap
  def ordersOnly     : UInt64 := 1040 -- Trade in a pool that takes priced orders only (Companions/PoolOrders.lean)
  def notAuthority   : UInt64 := 1039 -- v8c (M4b): InitRisk payer does not control the market's immutable rewardRecipient
end RErr

/-! ### Exact byte offsets: `RiskCfg` (472 B, v9). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 472
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required, 2 = `MODE_BOOK`
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 7 (v9: the rewritten Core); `checkCfg` requires it
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def market        : UInt64 := 72
  def lpPfl         : UInt64 := 104  -- the LP
  def riskAuth      : UInt64 := 136  -- dial setter (zero = frozen)
  def lpAuth        : UInt64 := 168  -- LP withdrawal authority (LongTailVault PDA / Squads)
  def riskKey       : UInt64 := 200  -- LevGuard report key (zero = no reports)
  def marketId      : UInt64 := 232
  def lambdaBps     : UInt64 := 240
  def kinkBps       : UInt64 := 248
  def utilMaxBps    : UInt64 := 256
  def spreadBps     : UInt64 := 264
  def lLaunch       : UInt64 := 272  -- x100
  def lTier         : UInt64 := 280  -- x100 = floor(1e6 / mkt.imBps)
  def thr0          : UInt64 := 288  -- tier thresholds, collateral atoms
  def thr1          : UInt64 := 296
  def thr2          : UInt64 := 304
  def lev1          : UInt64 := 312  -- tier leverage x100 (tier 0 = lLaunch)
  def lev2          : UInt64 := 320
  def lev3          : UInt64 := 328
  def epochSlots    : UInt64 := 336  -- ratchet epoch (v2.2 RATCHET_EPOCH_SLOTS = 9000)
  def minAgeSlots   : UInt64 := 344  -- LevGuard age gate (v2.2: 6 h = 54000)
  def t0Slot        : UInt64 := 352
  def ceilX100      : UInt64 := 360  -- stored ratcheted ceiling
  def ceilSlot      : UInt64 := 368
  def bufferSeen    : UInt64 := 376  -- last seen mkt.buffer (it falls when bad debt is paid)
  def badDebtSlot   : UInt64 := 384  -- slot in which a fall was last seen (0 = never)
  def repLCap       : UInt64 := 392
  def repNMult      : UInt64 := 400
  def repDepth      : UInt64 := 408
  def repSlot       : UInt64 := 416  -- 0 = no report
  def reportTtl     : UInt64 := 424
  def nFloorAtoms   : UInt64 := 432  -- LevGuard N_floor ($200 in collateral atoms)
  def rcLong        : UInt64 := 440  -- v3: Σ long records, raw-basis units (RC-routed long raw still held)
  def rcShort       : UInt64 := 448  -- v3: Σ short records, raw-basis units
  def lastTarget    : UInt64 := 456  -- the last target of the ceiling, for display; between FeedCheck and the next Trade or Crank: the ticket
  def padBps        : UInt64 := 464  -- the stress band of the LP lock, bps of the mark (PAD_MIN 2000..PAD_MAX; default 2000)
  -- The loss book of a user market's pool (`bookLoss`). It stands in the words of the LevGuard report: such a pool has no report key.
  def bookLossAt    : UInt64 := 392  -- what the pool lost lately, collateral atoms
  def bookMark      : UInt64 := 400  -- the mark at the last look
  def bookSlot      : UInt64 := 408  -- the slot of the last look
end CfgOff

/-! ### `TakerRec` (80 B) = PDA["plrt", rcfg, takerPfl, bump] owned by this program -/
namespace RecOff
  def size    : UInt64 := 80
  def magic   : UInt64 := 0   -- u32 "PLRT"
  def bump    : UInt64 := 4
  def isLong  : UInt64 := 5   -- u8
  def version : UInt64 := 6   -- u8 = 2 (v3: raw-basis units); `checkRec` requires it
  def mag     : UInt64 := 8   -- u64 RC-routed quantity still held, Core RAW-BASIS units (`Leg.rawBasis`)
  def rcfg    : UInt64 := 16
  def pfl     : UInt64 := 48
end RecOff
def MAGIC_REC : UInt32 := 0x54524C50 -- "PLRT"
def CFG_VERSION : UInt8 := 7
/-- What InitRisk makes: a pool that trades only by priced orders (Companions/PoolOrders.lean). `Trade` serves pools that an older program made. -/
def CFG_ORDERS  : UInt8 := 8
/-- The two versions that this program reads. (One subtraction: the certifier's replay rejects an inlined `||`.) -/
def versionOk (v : UInt8) : Bool := v - CFG_VERSION <= 1
theorem versionOk_iff (v : UInt8) : versionOk v = true ↔ v = CFG_VERSION ∨ v = CFG_ORDERS := by
  revert v; decide
def REC_VERSION : UInt8 := 2
def TAG_REC   : UInt32 := 0x74726c70 -- "plrt"
def TAG_CFG   : UInt32 := 0x6b726c70 -- "plrk"
/-- Rent-exempt minimum for 80 B at the default rent (`(128 + 80)·3480·2`). -/
def REC_RENT  : UInt64 := 1447680

theorem rec_layout_valid : RecOff.rcfg + 32 = RecOff.pfl ∧ RecOff.pfl + 32 = RecOff.size := by decide

theorem rc_layout_sizes_valid :
    CfgOff.lastTarget + 8 = CfgOff.padBps ∧ CfgOff.padBps + 8 = CfgOff.size ∧
    CfgOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.dex ∧ CfgOff.dex + 32 = CfgOff.market ∧
    CfgOff.market + 32 = CfgOff.lpPfl ∧ CfgOff.lpPfl + 32 = CfgOff.riskAuth ∧
    CfgOff.riskAuth + 32 = CfgOff.lpAuth ∧ CfgOff.lpAuth + 32 = CfgOff.riskKey ∧
    CfgOff.riskKey + 32 = CfgOff.marketId := by
  decide

/-! ## Pure model of the v2.2 growth controller (Nat; mirrors the runtime functions below 1:1)
  Rust references: ours-prog 43363b4a `growth_v19.rs` (G), `lev_guard_v22.rs` (LG). -/

def BPS : Nat := 10000
def MAXL : Nat := 65535
/-- Saturation of `N` (units at E6). Core's `MAX_OI` is 1e13, so a capacity of 1e18 is never binding;
    the cap only keeps `N` inside u64 at tiny marks (council lean-risk-r1 #3). -/
def NCAP_MAX_N : Nat := 1000000000000000000
/-- Above this `N` the utilisation ratio is evaluated on `(users, N)` divided by a common factor so that
    `users·1e4`, `kink·N` and `N·(1e4−kink)` stay below `1e19 < 2^64` (council lean-risk-r1 #3). -/
def NSCALE_N : Nat := 1000000000000000

/-- `N = min(⌊C·λ·100/price⌋, 1e18)` = `⌊(C·λ/1e4)·1e6/price⌋` in one floor (G:252 `n_cap_q`). The runtime evaluates it
    as `⌊C/P⌋·m + ⌊(C mod P)·m/P⌋` (`nCap_split`), so it is total over u64 (council lean-risk-r2 #6). -/
def nCapN (c lam price : Nat) : Nat := if price = 0 then 0 else min (c * (lam * 100) / price) NCAP_MAX_N

/-- The runtime's split evaluation is exactly the one-floor quotient. -/
theorem nCap_split (c m p : Nat) (hp : 0 < p) : (c / p) * m + (c % p) * m / p = c * m / p := by
  have h0 := Nat.div_add_mod c p
  have h1 : c * m = p * ((c / p) * m) + (c % p) * m := by
    calc c * m = (p * (c / p) + c % p) * m := by rw [h0]
      _ = p * ((c / p) * m) + (c % p) * m := by rw [Nat.add_mul, Nat.mul_assoc]
  rw [h1, Nat.mul_add_div hp]

/-- `(min(users, n), n)`, divided by `s = ⌊n/1e15⌋ + 1` when `n > 1e15`. -/
def scaleUN (users n : Nat) : Nat × Nat :=
  if n ≤ NSCALE_N then (min users n, n)
  else (min users n / (n / NSCALE_N + 1), n / (n / NSCALE_N + 1))

/-- `base = max(⌈1e6/L⌉, engineImr)` (G:91 `ceiling_imr_bps`). -/
def baseImrN (engineImr l : Nat) : Nat := max ((1000000 + l - 1) / l) engineImr

/-- Kinked dynamic IMR (G:292-321). Caller guarantees `0 < n`, `users ≤ n`, `kink < 1e4`, `base ≤ 1e4`. -/
def dynImrN (users n base kink : Nat) : Nat :=
  if users * BPS ≤ kink * n then base
  else if base + ((BPS - base) * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink)) < BPS
  then base + ((BPS - base) * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink))
  else BPS

/-- Ratchet (G:204-240): rise at most +100 per epoch towards the target, fall to it at once. -/
def ratchetN (prev prevSlot target now epoch : Nat) : Nat × Nat :=
  if target = prev then (prev, prevSlot)
  else if target < prev then (target, now)
  else if prevSlot + epoch ≤ now then (min (prev + 100) target, now)
  else (prev, prevSlot)

/-- Target ceiling (G:2549 `target_ceiling_x100`): launch if not graduated or stress ≥ 3. -/
def targetN (grad : Bool) (stress launch lTier signal scap : Nat) : Nat :=
  if !grad || 3 ≤ stress then min launch lTier
  else min (max (min launch lTier) (min signal scap)) lTier

/-- Utilisation fee (G:696): 0 up to the kink, then linear to `max` at full use. -/
def utilFeeN (users n kink maxFee : Nat) : Nat :=
  if n = 0 ∨ users * BPS ≤ kink * n ∨ maxFee = 0 then 0
  else min ((maxFee * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink))) maxFee

/-- Risk-increasing taker fill (G:323): `after ≠ 0 ∧ (before = 0 ∨ flip ∨ |after| > |before|)`.
    Positions as (isLong, magnitude). -/
def riskIncN (bLong : Bool) (bMag : Nat) (aLong : Bool) (aMag : Nat) : Bool :=
  aMag != 0 && (bMag == 0 || bLong != aLong || bMag < aMag)

/-- Capacity part of the gate (G:455-491): admitted iff `0 < n ∧ users ≤ n`. -/
def capOkN (users n : Nat) : Bool := 0 < n && users ≤ n

theorem nCap_mono_capital (c1 c2 lam price : Nat) (h : c1 ≤ c2) :
    nCapN c1 lam price ≤ nCapN c2 lam price := by
  unfold nCapN
  split
  · exact Nat.le_refl _
  · have hx : c1 * (lam * 100) / price ≤ c2 * (lam * 100) / price := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right _ h
    omega

theorem nCap_le_max (c lam price : Nat) : nCapN c lam price ≤ NCAP_MAX_N := by
  unfold nCapN; split <;> omega

/-- The scaled pair keeps `users ≤ n ≤ 1e15`, so every product in `dynImr`/`utilFee` is `≤ 1e19 < 2^64`
    (the runtime `checkedMul64` there can no longer fail; council lean-risk-r1 #3). -/
theorem scaleUN_bounds (users n : Nat) :
    (scaleUN users n).1 ≤ (scaleUN users n).2 ∧ (scaleUN users n).2 ≤ NSCALE_N := by
  unfold scaleUN
  split
  · constructor
    · exact Nat.min_le_right _ _
    · assumption
  · rename_i hn
    have hs : 0 < n / NSCALE_N + 1 := Nat.succ_pos _
    constructor
    · exact Nat.div_le_div_right (Nat.min_le_right _ _)
    · have : n / (n / NSCALE_N + 1) < NSCALE_N := by
        rw [Nat.div_lt_iff_lt_mul hs]
        unfold NSCALE_N at *
        omega
      omega

theorem scaleUN_pos (users n : Nat) (h : 0 < n) : 0 < (scaleUN users n).2 := by
  unfold scaleUN
  split
  · exact h
  · rename_i hn
    apply Nat.div_pos _ (Nat.succ_pos _)
    unfold NSCALE_N at *
    omega

theorem scaleUN_small (users n : Nat) (hn : n ≤ NSCALE_N) (hu : users ≤ n) : scaleUN users n = (users, n) := by
  unfold scaleUN
  rw [ite_eq_left hn, Nat.min_eq_left hu]

/-- No-overflow witness for the three u64 products of the runtime `dynImr` / `utilFee`. -/
theorem scaled_products_fit (users n kink : Nat) (hk : kink < BPS) :
    (scaleUN users n).1 * BPS < 2 ^ 64 ∧ kink * (scaleUN users n).2 < 2 ^ 64 ∧
    (scaleUN users n).2 * (BPS - kink) < 2 ^ 64 := by
  have ⟨h1, h2⟩ := scaleUN_bounds users n
  unfold NSCALE_N at h2
  unfold BPS at *
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right 10000 (Nat.le_trans h1 h2); omega
  · have := Nat.mul_le_mul (Nat.le_of_lt hk) h2; omega
  · have := Nat.mul_le_mul h2 (Nat.sub_le 10000 kink); omega

/-- The ceiling never makes the requirement looser than Core's birth IMR (Kani `t1_ceiling_never_looser`). -/
theorem baseImr_ge_engine (engineImr l : Nat) : engineImr ≤ baseImrN engineImr l :=
  Nat.le_max_right _ _

theorem dynImr_ge_base (users n base kink : Nat) (hb : base ≤ BPS) :
    base ≤ dynImrN users n base kink := by
  unfold dynImrN
  by_cases h1 : users * BPS ≤ kink * n
  · simp [h1]
  · rw [ite_eq_right h1]
    split
    · exact Nat.le_add_right _ _
    · exact hb

theorem dynImr_le_max (users n base kink : Nat) (hb : base ≤ BPS) :
    dynImrN users n base kink ≤ BPS := by
  unfold dynImrN
  by_cases h1 : users * BPS ≤ kink * n
  · rw [ite_eq_left h1]; exact hb
  · rw [ite_eq_right h1]
    split
    · rename_i h2; exact Nat.le_of_lt h2
    · exact Nat.le_refl _

/-- Below the kink the dynamic IMR is exactly the base (G:303). -/
theorem dynImr_below_kink (users n base kink : Nat) (h : users * BPS ≤ kink * n) :
    dynImrN users n base kink = base := by
  unfold dynImrN; rw [ite_eq_left h]

/-- Ratchet: a rise is at most +100 (one x) per step (Kani `t6_ratchet_single_step`). -/
theorem ratchet_step_le (prev prevSlot target now epoch : Nat) :
    (ratchetN prev prevSlot target now epoch).1 ≤ prev + 100 := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [ite_eq_left h1]; exact Nat.le_add_right _ _
  · rw [ite_eq_right h1]
    by_cases h2 : target < prev
    · rw [ite_eq_left h2]; exact Nat.le_trans (Nat.le_of_lt h2) (Nat.le_add_right _ _)
    · rw [ite_eq_right h2]
      by_cases h3 : prevSlot + epoch ≤ now
      · rw [ite_eq_left h3]; exact Nat.min_le_left _ _
      · rw [ite_eq_right h3]; exact Nat.le_add_right _ _

/-- Ratchet: a lower target binds at once (G:204 "falls at once"). -/
theorem ratchet_falls_at_once (prev prevSlot target now epoch : Nat) (h : target < prev) :
    (ratchetN prev prevSlot target now epoch).1 = target := by
  unfold ratchetN
  have h1 : ¬ target = prev := Nat.ne_of_lt h
  rw [ite_eq_right h1, ite_eq_left h]

/-- Ratchet: when rising it never overshoots the target. -/
theorem ratchet_le_target_rising (prev prevSlot target now epoch : Nat) (h : prev ≤ target) :
    (ratchetN prev prevSlot target now epoch).1 ≤ target := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [ite_eq_left h1]; exact h
  · rw [ite_eq_right h1]
    have h2 : ¬ target < prev := Nat.not_lt.mpr h
    rw [ite_eq_right h2]
    by_cases h3 : prevSlot + epoch ≤ now
    · rw [ite_eq_left h3]; exact Nat.min_le_right _ _
    · rw [ite_eq_right h3]; exact h

/-- In force = min(stored, live target) is never above the live target (G:2585). -/
theorem inForce_le_target (stored target : Nat) : min stored target ≤ target := Nat.min_le_right _ _

/-- Target never exceeds the market ceiling `L_tier` (Kani `t6_ceiling_bounded`). -/
theorem target_le_tier (grad : Bool) (stress launch lTier signal scap : Nat) :
    targetN grad stress launch lTier signal scap ≤ lTier := by
  unfold targetN
  split
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _

/-- Stress ≥ 3 pins the target to launch leverage. -/
theorem target_stress3 (grad : Bool) (stress launch lTier signal scap : Nat) (h : 3 ≤ stress) :
    targetN grad stress launch lTier signal scap = min launch lTier := by
  unfold targetN
  simp [h]

/-- A reducing / closing fill is never gated (Kani `t3_reductions_always_pass`). -/
theorem gate_reduce_allows (bLong : Bool) (bMag : Nat) (aMag : Nat) (h : aMag ≤ bMag) :
    riskIncN bLong bMag bLong aMag = false := by
  unfold riskIncN
  by_cases ha : aMag = 0
  · simp [ha]
  · have : ¬ bMag < aMag := by omega
    have hb : ¬ bMag = 0 := by omega
    simp [this, hb]

/-- Admitted ⇒ users OI on the taker's side ≤ N (the capacity half of Kani `t5_capacity_invariant`).
    Model lemma (true by the definition of `capOkN`); it says nothing about the LP — see `w_run_bound`. -/
theorem capacity_after_admit (users n : Nat) (h : capOkN users n = true) : users ≤ n := by
  unfold capOkN at h
  simp at h
  exact h.2

/-- Pure arithmetic: `|uS − uL| ≤ max(uL, uS)`. It bounds `|LP|` only when the LP is the ONLY counterparty
    of users' net flow (v2.2's exclusivity). Over Lean Core P2P OI breaks that premise (council lean-risk-r1
    #1/#4); the deployed LP bound is `wGateOk` / `w_run_bound` with `w_ge_abs`. -/
theorem lp_abs_le_max_users (uL uS : Nat) : (uS - uL) + (uL - uS) ≤ max uL uS := by
  omega

theorem utilFee_le_max (users n kink maxFee : Nat) : utilFeeN users n kink maxFee ≤ maxFee := by
  unfold utilFeeN
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-! ### LP-side bound, covered exits not gated (council lean-risk-r1 #1, lean-risk-r2 #1)
  `s` = signed LP position (long > 0), `rcL`/`rcS` = Σ RC coverage records per side.
  `W = max(s + rcL, rcS − s)` is the LP's |exposure| in the worst case where every RC-covered long (or every
  covered short) exits: a covered long close of `x` moves `s → s + x`, `rcL → rcL − x`. -/

/-- `W` on integers (model). -/
def wZ (s : Int) (rcL rcS : Nat) : Int := if s + rcL ≤ rcS - s then rcS - s else s + rcL

/-- `|LP| ≤ W`: a bound on W is a bound on the LP, long or short. -/
theorem w_ge_abs (s : Int) (rcL rcS : Nat) : s ≤ wZ s rcL rcS ∧ -s ≤ wZ s rcL rcS := by
  unfold wZ; split <;> omega

/-- A covered LONG close of `x ≤ rcL` (the LP buys `x`, the record and `rcL` drop by `x`) never increases W. -/
theorem covered_long_close_W_noninc (s : Int) (rcL rcS x : Nat) (hx : x ≤ rcL) :
    wZ (s + x) (rcL - x) rcS ≤ wZ s rcL rcS := by
  unfold wZ; split <;> split <;> omega

/-- A covered SHORT close of `x ≤ rcS` (the LP sells `x`) never increases W. -/
theorem covered_short_close_W_noninc (s : Int) (rcL rcS x : Nat) (hx : x ≤ rcS) :
    wZ (s - x) rcL (rcS - x) ≤ wZ s rcL rcS := by
  unfold wZ; split <;> split <;> omega

/-- An RC open of `x` (the record and `rcL` grow by `x`, the LP sells `x`) grows W by at most `x`: the gate
    then needs `W ≤ N`. -/
theorem long_open_W (s : Int) (rcL rcS x : Nat) :
    wZ (s - x) (rcL + x) rcS ≤ wZ s rcL rcS + x := by
  unfold wZ; split <;> split <;> omega

/-- An RC open of `x` on the SHORT side (the record and `rcS` grow by `x`, the LP buys `x`) grows W by at most `x`. -/
theorem short_open_W (s : Int) (rcL rcS x : Nat) :
    wZ (s + x) rcL (rcS + x) ≤ wZ s rcL rcS + x := by
  unfold wZ; split <;> split <;> omega

/-- With no hand-offs the LP is exactly the mirror of RC-routed OI (`s = rcS − rcL`) and
    `W = max(rcL, rcS)`: v2.2's `max(uL, uS)` restricted to RC-routed OI. -/
theorem w_no_handoff (rcL rcS : Nat) :
    wZ ((rcS : Int) - rcL) rcL rcS = (if rcS ≤ rcL then (rcL : Int) else rcS) := by
  unfold wZ; split <;> split <;> omega

/-- The runtime W (u64, saturating; `lpLong`/`m` = side and magnitude of the LP leg). -/
def satAdd (a b : UInt64) : UInt64 := if a + b < a then 0xFFFFFFFFFFFFFFFF else a + b
def wOf (lpLong : Bool) (m rcL rcS : UInt64) : UInt64 :=
  if lpLong then (let x := satAdd m rcL; let y := if rcS >= m then rcS - m else 0; if x < y then y else x)
  else (let x := if rcL >= m then rcL - m else 0; let y := satAdd rcS m; if x < y then y else x)

/-- The runtime LP-side decision for every fill that is not a pure covered exit (used verbatim by `postFillGate`):
    W does not grow; or, for a fill with NO hand-off part, it ends `≤ N` on an ACTIVE market. A hand-off (the
    uncovered reduction of a position not opened through the RC) may only shrink or keep W, so the LP's exposure
    grows only through RC opens at the RC's leverage, capacity and price (v2.2 exclusivity for LP growth;
    council lean-risk-r1 #1, lean-risk-r2 #3). -/
def wGateOk (wb wa n : UInt64) (active handoff : Bool) : Bool := wa <= wb || (!handoff && active && wa <= n)

def wGateOkN (wb wa n : Nat) (active handoff : Bool) : Bool :=
  decide (wa ≤ wb) || (!handoff && active && decide (wa ≤ n))

theorem wGateOk_toNat (wb wa n : UInt64) (active handoff : Bool) :
    wGateOk wb wa n active handoff = wGateOkN wb.toNat wa.toNat n.toNat active handoff := by
  unfold wGateOk wGateOkN
  simp [UInt64.le_iff_toNat_le]

/-- An admitted fill that grows W leaves `W ≤ N`, on an ACTIVE market, and was not a hand-off. -/
theorem wGate_admit_bound (wb wa n : UInt64) (active handoff : Bool) (h : wGateOk wb wa n active handoff = true)
    (hg : wb < wa) : wa ≤ n ∧ active = true ∧ handoff = false := by
  unfold wGateOk at h
  have hnot : ¬ wa ≤ wb := UInt64.not_le.mpr hg
  simp [hnot] at h
  exact ⟨h.2, h.1.2, h.1.1⟩

/-- A hand-off never grows W. -/
theorem wGate_handoff_noninc (wb wa n : UInt64) (active : Bool) (h : wGateOk wb wa n active true = true) :
    wa ≤ wb := by
  unfold wGateOk at h
  simpa using h

/-- A chain of RC fills: each step is `(W after, N at that fill, ACTIVE, pure covered exit?)`; a hand-off step is
    modelled as an opening step (it is only weaker: `wGateOkN … true ≤ wGateOkN … false`). The runtime does
    not gate a pure exit; that it does not grow W is `covered_long_close_W_noninc` / `covered_short_close_W_noninc`
    (modelled as the `wa ≤ start` side of the step). `none` = some step refused (the whole tx reverts). -/
def wRun (start : Nat) : List (Nat × Nat × Bool × Bool) → Option Nat
  | [] => some start
  | (wa, n, act, ex) :: rest =>
      if (ex && decide (wa ≤ start)) || wGateOkN start wa n act false then wRun wa rest else none

/-- After ANY sequence of admitted RC fills (exits included), `W ≤ B` whenever `B` bounds the start and N at every
    fill. With `w_ge_abs`, `|LP| ≤ B`. Moves that are not RC fills (Core ADL or liquidation of the LP shrink |LP|;
    C moving N) are outside this statement (spec §2.6). -/
theorem w_run_bound (B : Nat) : ∀ (fills : List (Nat × Nat × Bool × Bool)) (start r : Nat),
    start ≤ B → (∀ f ∈ fills, f.2.1 ≤ B) → wRun start fills = some r → r ≤ B
  | [], start, r, hs, _, h => by
      simp [wRun] at h; omega
  | (wa, n, act, ex) :: rest, start, r, hs, hn, h => by
      simp only [wRun] at h
      split at h
      · rename_i hok
        have hnB : n ≤ B := hn (wa, n, act, ex) (List.mem_cons_self ..)
        have hwa : wa ≤ B := by
          unfold wGateOkN at hok
          by_cases h1 : wa ≤ start
          · omega
          · simp [h1] at hok; omega
        exact w_run_bound B rest wa r hwa (fun f hf => hn f (List.mem_cons_of_mem _ hf)) h
      · simp at h

/-! ### Fill split (model of the runtime split in `handleTrade`)
  Positions as (isLong, magnitude): taker before `b`, after `a`, record `r`. -/

/-- Reducing part of the taker's fill (the part of `b` closed). -/
def redN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) : Nat :=
  if bM = 0 then 0 else if aM ≠ 0 ∧ aL = bL then bM - aM else bM

/-- Opening part (new exposure on the after side). -/
def openN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) : Nat :=
  if aM = 0 then 0 else if bM ≠ 0 ∧ aL = bL then aM - bM else aM

/-- Covered part = the reduction up to the record, if the record is on the side being reduced. -/
def covN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) : Nat :=
  if rM ≠ 0 ∧ bM ≠ 0 ∧ rL = bL then min (redN bL bM aL aM) rM else 0

theorem cov_le_red (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM ≤ redN bL bM aL aM := by
  unfold covN; split <;> omega

theorem cov_le_rec (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM ≤ rM := by
  unfold covN; split <;> omega

/-- A record only ever covers what it holds: the reduction is split exactly into covered + uncovered. -/
theorem split_exact (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM + (redN bL bM aL aM - covN bL bM aL aM rL rM) = redN bL bM aL aM := by
  have := cov_le_red bL bM aL aM rL rM; omega

/-- A full close of an RC-opened position whose record covers it is a pure covered exit:
    `aM = 0`, record on the same side with `rM ≥ bM` ⇒ uncovered part is 0 and nothing opens. -/
theorem full_close_is_exit (bL : Bool) (bM : Nat) (aL : Bool) (rM : Nat) (h : bM ≤ rM) (hb : bM ≠ 0) :
    redN bL bM aL 0 - covN bL bM aL 0 bL rM = 0 ∧ openN bL bM aL 0 = 0 := by
  have hr : rM ≠ 0 := by omega
  simp only [redN, covN, openN, hb]
  simp [hr, hb]
  omega

/-- A partial close inside the record is a pure covered exit. -/
theorem partial_close_is_exit (bL : Bool) (bM aM rM : Nat) (h1 : aM ≤ bM) (h2 : bM - aM ≤ rM)
    (hb : bM ≠ 0) (hr : rM ≠ 0) : redN bL bM bL aM - covN bL bM bL aM bL rM = 0 ∧ openN bL bM bL aM = 0 := by
  simp only [redN, covN, openN]
  by_cases ha : aM = 0
  · simp [ha, hb, hr]; omega
  · simp [ha, hb, hr]; omega

/-! ### Raw-basis records (council lean-risk-r3 #1, #4)
  Records are in Core raw-basis units, the split above runs on the measured RAW legs, so a record never drifts against
  its leg: Core ADL and other traders' fills change a side's `(oi, raw)`, never a leg's `rawBasis`. -/

/-- The runtime record update of `postFillGate` (raw units): what is left of the record on the reduced side plus the
    opening part, never more than the live leg. -/
def recNextN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) : Nat :=
  let r1 := if rM ≠ 0 ∧ bM ≠ 0 ∧ rL = bL then rM - covN bL bM aL aM rL rM else 0
  let op := openN bL bM aL aM
  let r2 := if op > 0 then (if bM ≠ 0 ∧ aM ≠ 0 ∧ aL = bL then r1 + op else op) else r1
  if aM = 0 then 0 else min r2 aM

/-- A portfolio whose record equals its leg (every fill through the RC) keeps record == leg after ANY RC fill
    (open, partial / full close, flip). With `full_close_is_exit` / `partial_close_is_exit` (bM ≤ rM): every close of an
    RC-only position is a pure covered exit, with no tolerance (r3 #1; the r2 `unc ≤ 1` allowance is gone, r3 #4). -/
theorem rec_tracks_leg (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool)
    (hside : bM = 0 ∨ rL = bL) : recNextN bL bM aL aM rL bM = aM := by
  unfold recNextN covN redN openN
  by_cases ha : aM = 0
  · simp [ha]
  · by_cases hb : bM = 0
    · simp [ha, hb]; split <;> omega
    · have hr : rL = bL := hside.resolve_left hb
      subst hr
      by_cases hs : aL = rL
      · subst hs; simp [ha, hb]; split <;> omega
      · simp [ha, hb, hs]; split <;> omega

/-- Core moves outside the RC (ADL or liquidation of the LP leg: `s → s'`; ADL / liquidation / P2P of covered takers
    only shrink the effective value of the records: `rcL' ≤ rcL`, `rcS' ≤ rcS`) grow W by at most `|s − s'|` (r3 #5: they
    do NOT only shrink it; spec §2.6 R15). -/
theorem w_core_move_bound (s s' : Int) (rcL rcS rcL' rcS' : Nat) (hl : rcL' ≤ rcL) (hs : rcS' ≤ rcS) :
    wZ s' rcL' rcS' ≤ wZ s rcL rcS + max (s - s') (s' - s) := by
  unfold wZ; split <;> split <;> omega

/-- λ tie (r3 #2): with `λ·(im + fee) ≤ 1e8` an LP leg of `w ≤ N = ⌊C·λ·100/P⌋` atoms needs IM + buyer fee
    `w·P·(im + fee) / 1e10 ≤ C` (notional `w·P/1e6`, bps `/1e4`), before Core's ceil atoms and the minMm floor. -/
theorem lam_tie_im (w p c lam imFee : Nat) (hw : w ≤ c * (lam * 100) / p) (ht : lam * imFee ≤ 100000000) :
    w * p * imFee ≤ c * 10000000000 := by
  have h1 : w * p ≤ c * (lam * 100) := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · have := (Nat.le_div_iff_mul_le hp).mp hw; omega
  have h2 : w * p * imFee ≤ c * (lam * 100) * imFee := Nat.mul_le_mul_right _ h1
  have h3 : c * (lam * 100) * imFee = c * 100 * (lam * imFee) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h4 : c * 100 * (lam * imFee) ≤ c * 100 * 100000000 := Nat.mul_le_mul_left _ ht
  omega

/-- r4 #3 (spec R22 ii): two hand-offs pay at most ONE fee atom more than one hand-off of their sum (Core's fee is a
    per-fill ceil, `⌈x/d⌉`); by induction k hand-offs pay at most k − 1 atoms more than `lpImCovers` priced at W. -/
theorem fee_ceil_split (a b d : Nat) : (a + d - 1) / d + (b + d - 1) / d ≤ (a + b + d - 1) / d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have ha := Nat.div_add_mod (a + d - 1) d
  have hb := Nat.div_add_mod (b + d - 1) d
  have hc := Nat.div_add_mod (a + b + d - 1) d
  have ma := Nat.mod_lt (a + d - 1) hd
  have mb := Nat.mod_lt (b + d - 1) hd
  have mc := Nat.mod_lt (a + b + d - 1) hd
  have key : d * ((a + d - 1) / d + (b + d - 1) / d) < d * ((a + b + d - 1) / d + 2) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left key
  omega

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def writeRcSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_RC
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (RM:524-544 style). -/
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

def checkCfg (rcfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) CfgOff.magic) == MAGIC_RCFG) PErr.invalidMagic
  -- v3 aggregates are raw-basis units: an older cfg must not be read as one (council lean-risk-r3 note)
  SolanaM.require (versionOk (← loadU8 (AccountView.dataPtr rcfg) CfgOff.version)) Err.invalidAccountData

/-- Core accounts bound in the cfg: owner == percProg, size, magic, key == cfg field, marketId == cfg field, (v8d) dex == cfg field. -/
@[noinline] def checkBoundMkt (mkt : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.bindMismatch
  SolanaM.require ((← loadU64 (AccountView.dataPtr mkt) MktOff.marketId) == (← loadU64 cData CfgOff.marketId))
    RErr.bindMismatch
  requireKeyEq (AccountView.dataPtr mkt + MktOff.dex) (cData + CfgOff.dex) RErr.bindMismatch

/-- v8d (LOW-1) pure model of LpWithdraw's branch choice: `keyOk` = the account passed is at the cfg's market key; `owner`, `size`,
    `magic`, `dex`, `mid` = it is owned by cfg.percProg, has MktOff.size bytes, MAGIC_MARKET, market.dex == cfg.dex and
    market.marketId == cfg.marketId (the facts `checkBoundMkt` requires besides the key). CLOSED = the key matches and one fact
    fails. Spec: docs/risk-spec-2.11.md "Closed market (v8d)". -/
def mktClosedB (keyOk owner size magic dex mid : Bool) : Bool := keyOk && !(owner && size && magic && dex && mid)

/-- The closed branch is never taken for an account `checkBoundMkt` accepts (all six facts hold), so a live bound market always
    takes the unchanged path. -/
theorem mktClosed_never_bound : mktClosedB true true true true true true = false := by decide

/-- The closed branch is taken only at the cfg's market key, and only when the owner is not Core or the bound identity is gone. -/
theorem mktClosed_only_if (k o z m d i : Bool) (h : mktClosedB k o z m d i = true) :
    k = true ∧ (o = false ∨ z = false ∨ m = false ∨ d = false ∨ i = false) := by
  cases k <;> cases o <;> cases z <;> cases m <;> cases d <;> cases i <;> simp_all [mktClosedB]

/-- A wrong key never takes the closed branch (a substitute account goes to `checkBoundMkt`, which refuses it). -/
theorem mktClosed_needs_key (o z m d i : Bool) : mktClosedB false o z m d i = false := by simp [mktClosedB]

/-- v8d (LOW-1): runtime `mktClosedB` over the account passed as `mkt`, written as early returns in the order owner, size,
    magic, dex, marketId (lean-svm 24dcb46's strict replay rejects the inlined `&&` chain; same style as `legLong`). Market data
    is read only after owner and size passed (a deleted account has 0 bytes). Why it cannot fire on a live market: Core a653dcf
    writes a market's magic, marketId and dex only in CreateMarket (on a fresh account) and the magic again only in CloseAccount
    (RESOLVED and drained); nothing in Core reassigns or resizes a market; marketId comes from the dex's strictly increasing
    nextMarketId and a dex cannot be closed. InitRisk checked owner, size, magic and dex and copied the key and marketId. So while
    the bound market exists all six facts hold. -/
@[noinline] def boundMktClosed (mkt : AccountView) (cData : Ptr) : SolanaM Bool := do
  if !(← pubkeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market)) then return false
  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true
  if (← AccountView.dataLen mkt) != MktOff.size then return true
  let mData := AccountView.dataPtr mkt
  if (← loadU32 mData 0) != MAGIC_MARKET then return true
  if !(← pubkeyEq (mData + MktOff.dex) (cData + CfgOff.dex)) then return true
  return (← loadU64 mData MktOff.marketId) != (← loadU64 cData CfgOff.marketId)

/-- A Core portfolio bound in the cfg at `off` (`CfgOff.lpPfl` = the LP). -/
def checkBoundBook (book : AccountView) (cData : Ptr) (off : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr book) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen book) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr book) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (!(← OldKernels.pubkeyIsZero (cData + off))) RErr.bindMismatch
  requireKeyEq (AccountView.keyPtr book) (cData + off) RErr.bindMismatch

/-- The LP. -/
def checkLp (lp : AccountView) (cData : Ptr) : SolanaM Unit := checkBoundBook lp cData CfgOff.lpPfl

def ceilDiv (a b : UInt64) : UInt64 := (a + b - 1) / b

def NCAP_MAX : UInt64 := 1000000000000000000
def NSCALE : UInt64 := 1000000000000000

/-- Runtime `nCapN`, total over u64 (council lean-risk-r2 #6): with `m = λ·100 ≤ 1e7`, `a = ⌊C/P⌋`, `b = C mod P`,
    `N = a·m + ⌊b·m/P⌋` (`nCap_split`); `a > ⌊1e18/m⌋` already means `N > 1e18` (saturate), otherwise `a·m ≤ 1e18`
    and `⌊b·m/P⌋ < m`, so nothing overflows; `b·m < P·m ≤ 1e12·1e7` fits the 128-bit `mulDiv64`. -/
def nCap (c lam price : UInt64) : SolanaM UInt64 := do
  if price == 0 || lam == 0 then return 0
  let m := (if lam < 100000 then lam else 100000) * 100
  let a := c / price
  if a > NCAP_MAX / m then return NCAP_MAX
  let lo ← mulDiv64 (c % price) m price
  let v := a * m + lo
  return (if v < NCAP_MAX then v else NCAP_MAX)

/-- Runtime `scaleUN`. -/
def scaleU (users n : UInt64) : UInt64 × UInt64 :=
  let u := if users < n then users else n
  if n <= NSCALE then (u, n)
  else
    let s := n / NSCALE + 1
    (u / s, n / s)

/-- v8: the divisor of `scaleU` as a scalar (`scaleU users n = (min users n / scaleDiv n, n / scaleDiv n)`; `x / 1 = x`), so the
    runtime builds the pair without a pair-valued branch (lean-svm 24dcb46 strict replay). Equality: `ExitV8.Link.scaleU_eq_scaleDiv`
    (kept out of this module: a theorem here changes the certified ELF bytes). -/
def scaleDiv (n : UInt64) : UInt64 := if n <= NSCALE then 1 else n / NSCALE + 1

/-- Runtime `baseImrN`; `l ≥ 100` is a cfg invariant. -/
def baseImr (engineImr l : UInt64) : UInt64 :=
  -- = `ceilDiv 1000000 l` (same u64 sum, `1000000 + l − 1 = l + 999999`); one constant add (v8: the two-step form, inlined into
  -- `postFillGate`, hit a lean-svm forwardOpt validator incompleteness, logs/optdiag2.log)
  let x := (l + 999999) / l
  if x < engineImr then engineImr else x

/-- Runtime `dynImrN` on the scaled pair (caller: `0 < n`, `kink < 1e4`, `base ≤ 1e4`). -/
@[noinline] def dynImr (users0 n0 base kink : UInt64) : SolanaM UInt64 := do
  let sd := scaleDiv n0
  let users := (if users0 < n0 then users0 else n0) / sd
  let n := n0 / sd
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return base
  let den ← checkedMul64 n (BPS_DEN - kink)
  let extra ← mulDiv64Ceil (BPS_DEN - base) (lhs - rhs) den
  let v ← checkedAdd64 base extra
  return (if v < BPS_DEN then v else BPS_DEN)

/-- Runtime `utilFeeN` on the scaled pair (`users ≥ n` gives `maxFee` either way). -/
@[noinline] def utilFee (users0 n0 kink maxFee : UInt64) : SolanaM UInt64 := do
  if n0 == 0 || maxFee == 0 then return 0
  let sd := scaleDiv n0
  let users := (if users0 < n0 then users0 else n0) / sd
  let n := n0 / sd
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return 0
  let den ← checkedMul64 n (BPS_DEN - kink)
  let f ← mulDiv64Ceil maxFee (lhs - rhs) den
  return (if f < maxFee then f else maxFee)

def tierOf (d t0 t1 t2 : UInt64) : UInt64 :=
  if d == 0 then 0 else if d >= t2 then 3 else if d >= t1 then 2 else if d >= t0 then 1 else 0

def tableAt (tier launch l1 l2 l3 : UInt64) : UInt64 :=
  if tier == 0 then launch else if tier == 1 then l1 else if tier == 2 then l2 else l3

def targetCeil (grad : Bool) (stress launch lTier signal scap : UInt64) : UInt64 :=
  let launch' := if launch < lTier then launch else lTier
  if !grad || stress >= 3 then launch'
  else
    let s := if signal < scap then signal else scap
    let up := if launch' < s then s else launch'
    if up < lTier then up else lTier

/-- v8: the leg helpers return scalars, not pairs. lean-svm 24dcb46's strict lowering replay rejects an inlined helper that returns a
    pair from several exits ("replay inline returns disagree on resume location", logs/certify-v8.md); `legLong` / `legRawMag`
    / `legPosMag` are exactly the components of v7b's `legRaw` / `legPos`.
    `legLong`: the leg of `pflData` on market `mid` is long with a nonzero raw basis (flat / absent / zero raw = false). -/
def legLong (pflData mid : UInt64) : SolanaM Bool := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return false
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return false
  return side == SIDE_LONG

/-- Raw basis `Leg.rawBasis` of the leg of `pflData` on market `mid` (flat / absent = 0). Unlike the effective quantity, a leg's
    raw basis moves only with its holder's own fills / liquidation (r3 #1). -/
def legRawMag (pflData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  if side == SIDE_FLAT then return 0
  loadU64 lp LegOff.rawBasis

/-- Effective value of a raw quantity on a side at the live `(oi, raw)` (Core `effQtyCeil`, K:238). -/
def sideEff (mData : Ptr) (long : Bool) (q : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  OldKernels.effQtyCeil q oi raw

/-- `|eff|` of the leg of `pflData` on market `mid` with Core's own `effQtyCeil` (K:238-244) against the live market side
    (flat / absent = 0); its side is `legLong`. -/
def legPosMag (pflData mData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return 0
  sideEff mData (side == SIDE_LONG) rawB

/-- Live W in contracts: the LP's position `(lpLong, m)` against the sums of the records, each at its side's live ratio. -/
@[noinline] def wLive (mData : Ptr) (lpLong : Bool) (m rcLraw rcSraw : UInt64) : SolanaM UInt64 := do
  let rcL ← sideEff mData true rcLraw
  let rcS ← sideEff mData false rcSraw
  return wOf lpLong m rcL rcS

/-- What everybody but the LP holds on a side. -/
@[noinline] def usersSide (mData : Ptr) (long lpLong : Bool) (m : UInt64) : SolanaM UInt64 := do
  let oi ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let b := if lpLong == long then m else 0
  return (if oi >= b then oi - b else 0)

/-- Stress level from Core's state: 3 if the market is not active, 2 while a side is cut (more units than contracts), 1 for an epoch
    after bad debt was seen, else 0. -/
def stressOf (cData mData : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let st ← loadU8 mData MktOff.status
  if st != STATUS_ACTIVE then return 3
  let oL ← loadU64 mData MktOff.oiLong
  let uL ← loadU64 mData MktOff.rawBasisLong
  let oS ← loadU64 mData MktOff.oiShort
  let uS ← loadU64 mData MktOff.rawBasisShort
  if oL < uL || oS < uS then return 2
  let bds ← loadU64 cData CfgOff.badDebtSlot
  let ep ← loadU64 cData CfgOff.epochSlots
  if bds != 0 && now < bds + ep then return 1
  return 0

/-- Remember bad debt. The old Core counted it (`cumBadDebtPaid`); in the rewritten Core it is paid by the market's buffer
    (`Portfolio.close`): a broke position either takes at least one atom from the buffer, or finds it empty and winds the market down,
    which is stress 3. So on an active market every bad debt makes the buffer fall, and a fall is what is looked for here. It also
    falls when its owner takes money out; that counts as stress too, because it leaves less for the next loss. Somebody could hide a
    fall between two looks only by paying the whole loss back into the buffer. -/
@[noinline] def noteBadDebt (cData mData : Ptr) (now : UInt64) : SolanaM Unit := do
  let cur ← loadU64 mData MktOff.buffer
  let seen ← loadU64 cData CfgOff.bufferSeen
  if cur < seen then
    storeU64 cData CfgOff.badDebtSlot (if now == 0 then 1 else now)
  storeU64 cData CfgOff.bufferSeen cur

def reportFresh (cData : Ptr) (now : UInt64) : SolanaM Bool := do
  let rs ← loadU64 cData CfgOff.repSlot
  if rs == 0 || now < rs then return false
  return now - rs <= (← loadU64 cData CfgOff.reportTtl)

/-- Live target ceiling (x100) from capital C, mark price and stress. -/
def liveTarget (cData mData : Ptr) (c now : UInt64) : SolanaM UInt64 := do
  let lam ← loadU64 cData CfgOff.lambdaBps
  let lamB := if lam < BPS_DEN then lam else BPS_DEN
  let bookDepth ← mulDiv64 c lamB BPS_DEN
  let t0 ← loadU64 cData CfgOff.thr0
  let t1 ← loadU64 cData CfgOff.thr1
  let t2 ← loadU64 cData CfgOff.thr2
  let bookTier := tierOf bookDepth t0 t1 t2
  let fresh ← reportFresh cData now
  let vm ← loadU8 cData CfgOff.venueMode
  let attMax := (← loadU8 cData CfgOff.attMaxTier).toUInt64
  let attTier := tierOf (← loadU64 cData CfgOff.repDepth) t0 t1 t2
  let venueTier : UInt64 :=
    if vm != 1 then 3 else if fresh then (if attTier < attMax then attTier else attMax) else 0
  let tier := if venueTier < bookTier then venueTier else bookTier
  let launch ← loadU64 cData CfgOff.lLaunch
  let lTier ← loadU64 cData CfgOff.lTier
  let l1 ← loadU64 cData CfgOff.lev1
  let l2 ← loadU64 cData CfgOff.lev2
  let l3 ← loadU64 cData CfgOff.lev3
  let signal := tableAt tier launch l1 l2 l3
  let stress ← stressOf cData mData now
  let scap : UInt64 :=
    if stress == 0 then 0xFFFF
    else if stress >= 3 then launch
    else tableAt (if tier >= stress then tier - stress else 0) launch l1 l2 l3
  return targetCeil (tier >= 1) stress launch lTier signal scap

/-- Ratchet touch (G:204): records the live target and moves the stored ceiling toward it. -/
def ratchetTouch (cData : Ptr) (target now : UInt64) : SolanaM Unit := do
  let prev ← loadU64 cData CfgOff.ceilX100
  let prevSlot ← loadU64 cData CfgOff.ceilSlot
  let ep ← loadU64 cData CfgOff.epochSlots
  storeU64 cData CfgOff.lastTarget target
  if target == prev then return ()
  if target < prev then
    storeU64 cData CfgOff.ceilX100 target
    storeU64 cData CfgOff.ceilSlot now
  else if prevSlot + ep <= now then
    storeU64 cData CfgOff.ceilX100 (if prev + 100 < target then prev + 100 else target)
    storeU64 cData CfgOff.ceilSlot now

/-- Leverage in force (x100): `min(stored, live target)`, then the LevGuard report cap
    `max(min(2x, L_tier), lCap)` (LG:222-274; floors only lift the overlay term). -/
@[noinline] def lInForce (cData : Ptr) (target now : UInt64) : SolanaM UInt64 := do
  let stored ← loadU64 cData CfgOff.ceilX100
  let l := if stored < target then stored else target
  if !(← reportFresh cData now) then return l
  let cap ← loadU64 cData CfgOff.repLCap
  if cap == 0 then return l
  let lTier ← loadU64 cData CfgOff.lTier
  let lFloor := if 200 < lTier then 200 else lTier
  let ov := if cap < lFloor then lFloor else cap
  return (if ov < l then ov else l)

/-- LevGuard size overlay `n_eff = min(N, max(⌊N·nMult/1e4⌋, min(N_floor, N)))` (LG:284-299). -/
@[noinline] def nEff (cData : Ptr) (n price now : UInt64) : SolanaM UInt64 := do
  if !(← reportFresh cData now) then return n
  let m ← loadU64 cData CfgOff.repNMult
  let scaled ← mulDiv64 n (if m < BPS_DEN then m else BPS_DEN) BPS_DEN
  let fl ← nCap (← loadU64 cData CfgOff.nFloorAtoms) BPS_DEN price
  let flN := if fl < n then fl else n
  let v := if scaled < flN then flN else scaled
  return (if v < n then v else n)

/-- LP conservative equity as Core counts it in its IM check (K:420-423): `capital + totalLockedMm`. -/
def lpEquity (lpData : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← loadU64 lpData PflOff.capital) (← loadU64 lpData PflOff.totalLockedMm)

/-- v7b (council lean-risk-r8 #2): pure form of `freshEquity`: the IM equity `eq = capital + totalLockedMm` a book keeps after
    Core settles a pending loss `loss` of its leg, which first burns the leg's unrealized `posPnl`, then free capital, then the
    leg's `lockedMm` (`settleFirewallLoss` K:760-790); beyond that it is bad debt (eq 0). A pending GAIN is not counted. -/
def settledEq (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net >= eq then 0 else eq - net

/-- v7b: the bad debt the same settle would leave (Core's shortfall `sf`, refused 107 on a trade, K:697-699): `net − eq` when the loss
    exceeds the book's equity, else 0. -/
def settledDebt (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net > eq then net - eq else 0

/-- v7b (council lean-risk-r8 #2): a book's IM equity as Core will count it once it settles: Core books a portfolio's mark and
    funding loss into its capital only when that leg settles (`settleAndRefreshLeg` K:793-820: `loss = ⌈rawB·(entryK − kSide) /
    (POS_SCALE·K_SCALE)⌉`, and UpdateOracle moves `kSide` by the price move and funding together, SO:217-247). The RC reads the
    stored `capital + totalLockedMm` and subtracts the loss it would settle against the market's live `kSide`, so the per-book rule
    and N never read a stale book. A book that is fresh (`entryK == kSide`, e.g. the book a fill just settled) reads as stored. -/
@[noinline] def freshEquity (mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let eq ← lpEquity lpData
  let slot ← OldKernels.findLegLoop lpData mid 0
  if slot >= MAX_LEGS then return eq
  let lp := OldKernels.legPtrAt lpData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return eq
  let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let entryK ← loadU64 lp LegOff.entryK
  if entryK <= kSide then return eq
  let loss ← OldKernels.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
  let pp ← loadU64 lp LegOff.posPnl
  return settledEq eq loss pp

/-- Core's largest move of a user's market a step, bps: only markets of users have it. -/
def USER_MOVE_BPS : UInt64 := 90

/-! ### The loss book of a user market's pool (docs/pool-orders.md, "Whoever can move the price")
    The price of a thin token can be moved by whoever pays for it, and no rule about prices sees the difference to a real move. So the
    pool of a user's market counts what it loses. The loss of a pool between two looks is its position times the move of the mark: only a
    fill changes the position, and every fill looks first. Deposits and withdrawals do not enter, so nobody can hide a loss with money.
    A gain pays back a loss and never counts ahead. The book forgets a tenth of the pool a day, for all the time since the last look: a refused
    opening leaves no look, so with a limit of one day a pool that lost a fifth would never open again.
    A side of the market may be worth `(a tenth of the pool - the loss) * 2`: a fifth of the pool with an empty book, nothing after a
    loss of a tenth. So moves of up to 50 % take no more than a tenth of the pool and what the book forgets meanwhile
    (`PoolOrdersVerify.pushes_take_a_tenth`). What a larger move can still take is cut by `lostTooMuch`: then anybody may
    have the winners closed. -/
def BOOK_DAY   : UInt64 := 216000 -- slots
def BOOK_YEAR  : UInt64 := 78840000 -- 365 days: longer than any loss lasts, and nothing overflows
def LOSS_PARTS : UInt64 := 10     -- a tenth of the pool a day
def LOSS_STOP  : UInt64 := 5      -- from a fifth of what is left on, the winners are closed
def LOSS_LEVER : UInt64 := 2      -- 1 / the largest move (50 %) that the tenth is meant for

/-- What the book forgets in `dt` slots. -/
def fadeOf (eq dt : UInt64) : SolanaM UInt64 := mulDiv64 (eq / LOSS_PARTS) (if dt < BOOK_YEAR then dt else BOOK_YEAR) BOOK_DAY

/-- The loss after a move by which the pool lost (`lost`) or gained `v`. -/
def bookNext (loss fade v : UInt64) (lost : Bool) : UInt64 :=
  let l := if loss < fade then 0 else loss - fade
  if lost then satAdd l v else if l < v then 0 else l - v

/-- What the money at risk is, for the size of a side: all of the pool, or for a pool with a book twice what is left of its tenth. -/
def bookRoom (eq loss : UInt64) : UInt64 :=
  let most := eq / LOSS_PARTS
  if most < loss then 0 else (most - loss) * LOSS_LEVER

/-- `CfgOff.venueMode` of a pool on a public feed in a closed dex: it has a loss book too. Only InitRisk writes it, and nobody can ask for it, so no pool from
    before has it. Such a pool has no report key, as that of a user's market. -/
def MODE_BOOK : UInt8 := 2

/-- 1 for a pool with a loss book: a pool of priced orders on a market of a user, or on a public feed in a closed dex. -/
@[noinline] def hasBook (cData mData : Ptr) : SolanaM UInt64 := do
  if (← loadU8 cData CfgOff.version) != CFG_ORDERS then return 0
  if (← loadU8 cData CfgOff.venueMode) == MODE_BOOK then return 1
  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return 0
  return 1

/-- What `m` contracts are worth over a move from `was` to `mark`; rounded against the pool's room. -/
@[noinline] def moveWorth (m was mark : UInt64) (lost : Bool) : SolanaM UInt64 := do
  let d := if was < mark then mark - was else was - mark
  if lost then OldKernels.mulDiv64CeilSat m d POS_SCALE else mulDiv64 m d POS_SCALE

/-- Look before a fill: the pool holds `m` contracts since the last look. -/
@[noinline] def bookLoss (cData mData : Ptr) (eq m : UInt64) (long : Bool) (now : UInt64) : SolanaM Unit := do
  if (← hasBook cData mData) == 0 then return ()
  let mark ← loadU64 mData MktOff.markPrice
  let was ← loadU64 cData CfgOff.bookMark
  let last ← loadU64 cData CfgOff.bookSlot
  storeU64 cData CfgOff.bookMark mark
  storeU64 cData CfgOff.bookSlot now
  let lost := long == (mark < was)
  let v ← moveWorth m was mark lost
  let fade ← fadeOf eq (now - last)
  storeU64 cData CfgOff.bookLossAt (bookNext (← loadU64 cData CfgOff.bookLossAt) fade v lost)

/-- How many contracts a side of the market may hold: `λ` times the pool, or for a pool with a book no more than once its room, whatever `λ` the
    creator sets. -/
@[noinline] def sideMost (cData mData : Ptr) (eq mark : UInt64) : SolanaM UInt64 := do
  let lam ← loadU64 cData CfgOff.lambdaBps
  if (← hasBook cData mData) == 0 then nCap eq lam mark
  else nCap (bookRoom eq (← loadU64 cData CfgOff.bookLossAt)) (if lam < BPS_DEN then lam else BPS_DEN) mark

/-! ### CPIs -/

/-- "pldx": the closed dex of a Core program and a mint, at an address of this program. In a closed dex Core opens a portfolio only if the
    dex's own key signs, so every portfolio there is a pool or a seat of this program. -/
def TAG_DEX : UInt32 := 0x78646c70

/-- Is the dex closed? Its byte 7 says so, for good. -/
@[inline] def dexClosed (dex : AccountView) : SolanaM Bool := do return (← loadU8 (AccountView.dataPtr dex) 7) != 0

/-- The signer entry of the closed dex, with its bump looked for. In line, as `seatSigner`. -/
@[inline] def dexSigner (sbuf : Ptr) (percProg dex : AccountView) (bump : UInt64) : SolanaM Ptr := do
  writePdaSigner4 sbuf TAG_DEX (AccountView.keyPtr percProg) (AccountView.dataPtr dex + DexOff.quoteMint) bump.toUInt8

@[noinline] def dexBump (percProg dex : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  canonBump TAG_DEX (AccountView.keyPtr percProg) (AccountView.dataPtr dex + DexOff.quoteMint) progId (AccountView.keyPtr dex) RErr.badPda

/-- Core Op 5 `InitPortfolio` `[dex, pfl(W,S), owner = rcPda (S)]`. The new account signed the outer transaction, `rcPda` signs here. -/
@[noinline] def cpiInitPortfolio (percProg dex pfl rcPda : AccountView)
    (cfgKeyPtr progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 480
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.initPortfolio
  let shut ← dexClosed dex
  writeMeta metas        dex   0 (if shut then 1 else 0)
  writeMeta (metas + 16) pfl   1 1
  writeMeta (metas + 32) rcPda 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  if shut then
    let _ ← dexSigner (buf + 344) percProg dex (← dexBump percProg dex progId)
    let two := buf + 440
    storeU64 two 0  (buf + 272)
    storeU64 two 8  3
    storeU64 two 16 (buf + 352)
    storeU64 two 24 4
    let rc ← sysInvokeSignedC buf infos 3 two 2
    SolanaM.require (rc == 0) rc
  else
    let rc ← sysInvokeSignedC buf infos 3 signersArr 1
    SolanaM.require (rc == 0) rc

/-- The taker's other markets, all writable. Their metas go to the places of a Core trade's markets; place `pos` is left out, it is for
    the market that is traded. Their account infos go to fixed places, in the order given: the runtime finds an info by its key, and the
    certifier must know what stands where. The loop's own bound (8, the most a taker can have) keeps it inside the buffer. -/
def appendMarketsLoop (cur : AccountView) (metas infos : Ptr) (pos i nOthers : UInt64) : SolanaM Unit := do
  if _h : i < 8 then
    if i < nOthers then
      requireNonDup cur
      let k := if i < pos then i else i + 1
      writeMeta (metas + k * 16) cur 1 0
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < nOthers then
        let next ← AccountView.nextCursor cur
        appendMarketsLoop next metas infos pos (i + 1) nOthers
termination_by (8 - i.toNat)
decreasing_by
  have hlt : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- One market's order in the data of a Core trade: `[buyer only reduces, seller only reduces, quantity, price]`. -/
@[noinline] def writeOrder (row : Ptr) (buyerOnly sellerOnly : UInt8) (qty px : UInt64) : SolanaM Unit := do
  storeU8  row 0 buyerOnly
  storeU8  row 1 sellerOnly
  storeU64 row 2 qty
  storeU64 row 10 px

/-- Zero the 168 bytes of a Core trade's data, one store each: a loop with a count is not bounded for the certifier. -/
@[noinline] def zeroTradeData (data : Ptr) : SolanaM Unit := do
  storeU64 data 0 0
  storeU64 data 8 0
  storeU64 data 16 0
  storeU64 data 24 0
  storeU64 data 32 0
  storeU64 data 40 0
  storeU64 data 48 0
  storeU64 data 56 0
  storeU64 data 64 0
  storeU64 data 72 0
  storeU64 data 80 0
  storeU64 data 88 0
  storeU64 data 96 0
  storeU64 data 104 0
  storeU64 data 112 0
  storeU64 data 120 0
  storeU64 data 128 0
  storeU64 data 136 0
  storeU64 data 144 0
  storeU64 data 152 0
  storeU64 data 160 0

/-- Core Op 11 `Trade` `[dex, buyer's portfolio(W), seller's portfolio(W), buyer(S), seller(S), markets(W)..]`. One of the owners is
    `rcPda` (signs here), the other signed the outer transaction. The markets are `mkt` at place `pos` and the taker's `nOthers` other
    markets around it; Core refuses a wrong order and a missing market, and leaves a needless one as it is. Only `mkt` is traded: every other order is zero.
    `only` = the taker may only reduce (then Core itself refuses anything else); `buys` = the taker is the buyer. -/
@[noinline] def cpiTrade (percProg dex mkt taker takerOwn lp rcPda : AccountView) (buys : Bool) (only : UInt8)
    (qty px : UInt64) (others : AccountView) (nOthers pos : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nOthers <= 8) RErr.badParams
  SolanaM.require (pos <= nOthers) RErr.badParams
  let buf ← stackAlloc 1288
  let metas := buf + 40
  let infos := buf + 264
  let data  := buf + 1048
  let sbuf  := buf + 1216
  zeroTradeData data
  storeU8 data 0 IxOp.trade
  writeOrder (data + 1 + pos * 18) (if buys then only else 0) (if buys then 0 else only) qty px
  let pB := if buys then taker else lp
  let oB := if buys then takerOwn else rcPda
  let pS := if buys then lp else taker
  let oS := if buys then rcPda else takerOwn
  writeMeta metas        dex 0 0
  writeMeta (metas + 16) pB  1 0
  writeMeta (metas + 32) pS  1 0
  writeMeta (metas + 48) oB  0 1
  writeMeta (metas + 64) oS  0 1
  writeMeta (metas + 80 + pos * 16) mkt 1 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  taker
  writeAccountInfo (infos + 112) lp
  writeAccountInfo (infos + 168) takerOwn
  writeAccountInfo (infos + 224) rcPda
  writeAccountInfo (infos + 280) mkt
  -- eight more places for the other markets; one that is not needed names the traded market again, which the runtime ignores
  writeAccountInfo (infos + 336) mkt
  writeAccountInfo (infos + 392) mkt
  writeAccountInfo (infos + 448) mkt
  writeAccountInfo (infos + 504) mkt
  writeAccountInfo (infos + 560) mkt
  writeAccountInfo (infos + 616) mkt
  writeAccountInfo (infos + 672) mkt
  writeAccountInfo (infos + 728) mkt
  if nOthers > 0 then
    appendMarketsLoop others (metas + 80) (infos + 336) pos 0 nOthers
  let nAccs := 6 + nOthers
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data (19 + nOthers * 18)
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 14 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 7 `WithdrawCollateral` `[dex, pfl(W), owner = rcPda (S), destTok(W), mint, vaultPda(W), tokProg, mkt]`. Core wants the
    markets of the open positions behind the seven. The LP can only have one, in `mkt`: `nMkt` is 1 if it has, else 0 and `mkt` is not
    passed. Without it Core refuses if there is an open position after all (`placeReady` finds no market for it). -/
@[noinline] def cpiWithdraw (percProg dex pfl rcPda destTok mint vaultPda tokProg mkt : AccountView)
    (nMkt amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nMkt <= 1) RErr.badParams
  let buf ← stackAlloc 816
  let metas := buf + 40
  let infos := buf + 168
  let data  := buf + 616
  let sbuf  := buf + 632
  storeU8  data 0 IxOp.withdrawCollateral
  storeU64 data 1 amount
  writeMeta metas         dex      0 0
  writeMeta (metas + 16)  pfl      1 0
  writeMeta (metas + 32)  rcPda    0 1
  writeMeta (metas + 48)  destTok  1 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  vaultPda 1 0
  writeMeta (metas + 96)  tokProg  0 0
  writeMeta (metas + 112) mkt      0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeAccountInfo (infos + 392) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas (7 + nMkt) data 9
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos (7 + nMkt) signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Dial validation (v2.2 `growth_dials_ok` G:828, `tier_config_ok` G:1807, fee fit G:759) -/

/-- λ tie (council lean-risk-r3 #2): W ≤ N = λ·C/P keeps the LP's IM + Core's buyer fee on any covered exit ≤ C
    (`lam_tie_im`). `im, fee ≤ 1e4` (Core market params) and `λ ≤ 1e5`, so the product cannot wrap. -/
def tieOk (lam im fee : UInt64) : Bool :=
  lam <= 100000 && im <= BPS_DEN && fee <= BPS_DEN && lam * (im + fee) <= 100000000

def dialsOk (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64) : Bool :=
  tieOk lam im fee &&
  (lam >= 1 && kink < BPS_DEN && util <= 2000 && spread <= BPS_DEN && -- so that the next sum cannot wrap: a spread of -1 % sells below the mark
  im > mm && spread + util < im - mm && 2 * fee <= spread &&
  launch >= 100 && launch <= lTier &&
  t0 >= 1 && t0 < t1 && t1 < t2 &&
  launch <= l1 && l1 <= l2 && l2 <= l3 && l3 <= lTier)

/-- The smallest spread of a pool in such a market. Its price comes later and jumps more than that of a coin on a big exchange. -/
def USER_MIN_SPREAD_BPS : UInt64 := 100
@[noinline] def userSpread (mv spread : UInt64) : SolanaM Unit := do
  if mv == USER_MOVE_BPS then SolanaM.require (spread >= USER_MIN_SPREAD_BPS) RErr.badParams

/-- `tieOk` is exactly `λ·(im + fee) ≤ 1e8` on the naturals (no wrap). -/
theorem tieOk_nat (lam im fee : UInt64) (h : tieOk lam im fee = true) :
    lam.toNat * (im.toNat + fee.toNat) ≤ 100000000 := by
  unfold tieOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hi⟩, hf⟩, ht⟩ := h
  have hl' := UInt64.le_iff_toNat_le.mp hl
  have hi' := UInt64.le_iff_toNat_le.mp hi
  have hf' := UInt64.le_iff_toNat_le.mp hf
  have ht' := UInt64.le_iff_toNat_le.mp ht
  have hB : (BPS_DEN : UInt64).toNat = 10000 := rfl
  have hl2 : (100000 : UInt64).toNat = 100000 := rfl
  have h8 : (100000000 : UInt64).toNat = 100000000 := rfl
  rw [hB] at hi' hf'
  rw [hl2] at hl'
  have hm : lam.toNat * (im.toNat + fee.toNat) ≤ 100000 * 20000 := Nat.mul_le_mul hl' (by omega)
  rw [h8, UInt64.toNat_mul, UInt64.toNat_add, Nat.mod_eq_of_lt (a := im.toNat + fee.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht'
  exact ht'

/-- `dialsOk` admits only λ with `λ·(im + fee) ≤ 1e8` (r3 #2). -/
theorem dialsOk_tie (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64)
    (h : dialsOk lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 = true) :
    lam.toNat * (im.toNat + fee.toNat) ≤ 100000000 := by
  unfold dialsOk at h
  exact tieOk_nat lam im fee ((Bool.and_eq_true _ _).mp h).1

/-- v8h (pre-review F1): `dialsOk` admits only a spread that pays the LP at least two Core buyer fees (`2·fee ≤ spread`).
    The LP pays `fee` on every open (Core mode 0 charges both sides) and `fee` again on a hand-off into it; the exec spread
    is what it earns back. Core's `tradeFeeBps` is written only by CreateMarket, so the check at InitRisk / SetDials holds
    for the life of the market. `fee ≤ 1e4` (`tieOk`) so `2·fee` cannot wrap. -/
theorem dialsOk_spread_fee (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64)
    (h : dialsOk lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 = true) :
    2 * fee.toNat ≤ spread.toNat := by
  unfold dialsOk at h
  have h1 := ((Bool.and_eq_true _ _).mp h)
  have hf : fee ≤ BPS_DEN := by
    have := h1.1
    unfold tieOk at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.2
  have h2 := h1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have h3 := h2.1.1.1.1.1.1.1.1.1.2
  have hf' := UInt64.le_iff_toNat_le.mp hf
  have hB : (BPS_DEN : UInt64).toNat = 10000 := rfl
  rw [hB] at hf'
  have h4 := UInt64.le_iff_toNat_le.mp h3
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp; omega)] at h4
  simpa using h4

/-! ### InitRisk authority (M4b, v8c)

Who may bind an RC to a market: spec docs/risk-spec-2.11.md "InitRisk authority" (the one statement). The record constants below are
the Launcher's MarketRecord layout (Companions/Launcher.lean `RecOff`, `MAGIC_LREC`, `TAG_SPLIT`); ci/check-rc-launcher-layout.sh
keeps them equal. -/
def MREC_SIZE    : UInt64 := 272
def MREC_MAGIC   : UInt32 := 0x524D4C50 -- "PLMR"
def MREC_BUMP    : UInt64 := 4          -- u8 splitBump
def MREC_MARKET  : UInt64 := 40         -- Pubkey
def MREC_CREATOR : UInt64 := 72         -- Pubkey
def TAG_SPLIT    : UInt32 := 0x6C70736C -- "lspl"

/-- The record conjuncts (the 8th account); `recAuthority` checks each as one revert. -/
def recAuthOk (lenOk magicOk marketOk creatorOk pdaOk : Bool) : Bool :=
  lenOk && magicOk && marketOk && creatorOk && pdaOk

/-- THE InitRisk decision, as a model: the handler's `recAuthority` reverts `RErr.notAuthority` exactly when
    `initAuthOk isRecip (recAuthOk ..)` is false (the payer is the market's rewardRecipient, or a record vouches for it). The link
    is the native execution cases (ci/check-rc-initauth-native.lean) and the e2e rows, not a refinement theorem. -/
def initAuthOk (isRecipient recOk : Bool) : Bool := isRecipient || recOk

/-- A recipient wallet always passes (mode B). -/
theorem initAuthOk_recipient (r : Bool) : initAuthOk true r = true := rfl

/-- A payer that is not the recipient passes only through the record. -/
theorem initAuthOk_stranger (r : Bool) (h : initAuthOk false r = true) : r = true := by
  simpa [initAuthOk] using h

/-- The record route needs every conjunct: size, magic, market, creator == payer, and the PDA binding to the recipient. -/
theorem recAuthOk_iff (a b c d e : Bool) :
    recAuthOk a b c d e = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simp [recAuthOk, Bool.and_assoc]

/-- Not the recipient and any broken conjunct (here: the record does not name the payer, does not name the market, or its PDA is not
    the recipient) is refused. -/
theorem initAuthOk_refuses (a b c d e : Bool) (h : c = false ∨ d = false ∨ e = false) :
    initAuthOk false (recAuthOk a b c d e) = false := by
  rcases h with h | h | h <;> simp [initAuthOk, recAuthOk, h]

/-- The record route of InitRisk, taken only when the payer is not the market's rewardRecipient (`initAuthOk` with `isRecipient =
    false`): an 8th account `mrec` must follow `rcPda` and every conjunct of `recAuthOk` must hold, else `RErr.notAuthority`:
    size 272, magic "PLMR", `market` == mkt, `creator` == payer, and the PDA ["lspl", mrec, splitBump] under the owner of `mrec`
    == the market's rewardRecipient. Each conjunct is a revert (no Bool-valued helper: lean-svm 24dcb46 strict replay rejects an
    inlined Bool-returning record helper here). Its own function (an inlined effectful `if` hit the same replay). -/
@[noinline] def recAuthority (n : UInt64) (isRecip : Bool) (rcPda mkt payer : AccountView) : SolanaM Unit := do
  if !isRecip then
    SolanaM.require (n >= 8) RErr.notAuthority
    let mrec ← AccountView.nextCursor rcPda
    requireNonDup mrec
    let rData := AccountView.dataPtr mrec
    SolanaM.require ((← AccountView.dataLen mrec) == MREC_SIZE) RErr.notAuthority
    SolanaM.require ((← loadU32 rData 0) == MREC_MAGIC) RErr.notAuthority
    requireKeyEq (rData + MREC_MARKET) (AccountView.keyPtr mkt) RErr.notAuthority
    requireKeyEq (rData + MREC_CREATOR) (AccountView.keyPtr payer) RErr.notAuthority
    verifyPda3 TAG_SPLIT (AccountView.keyPtr mrec) (← loadU8 rData MREC_BUMP) (AccountView.ownerPtr mrec)
      (AccountView.dataPtr mkt + MktOff.rewardRecipient) RErr.notAuthority

/-! ### Handlers -/

/-- The mode that a new pool gets: `MODE_BOOK` on a public feed in a closed dex, where no attested tier can be asked for; else the one asked for. -/
@[noinline] def initMode (mData cData : Ptr) (dex : AccountView) (vm : UInt8) : SolanaM Unit := do
  if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then storeU8 cData CfgOff.venueMode vm
  else if (← loadU8 (AccountView.dataPtr dex) 7) == 0 then storeU8 cData CfgOff.venueMode vm
  else
    SolanaM.require (vm == 0) RErr.badParams
    storeU8 cData CfgOff.venueMode MODE_BOOK

/-- The report key; a pool with a loss book gets none, whatever was asked for: the book stands in the report's words. -/
@[noinline] def initReportKey (mData cData key : Ptr) : SolanaM Unit := do
  if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then return ()
  if (← loadU8 cData CfgOff.venueMode) == MODE_BOOK then return ()
  pubkeyCopy (cData + CfgOff.riskKey) key

/-- Op 0 `InitRisk`. Data (232 bytes):
    `[0, bump, venueMode, attMaxTier, 0 u32, lambda@8, kink@16, utilMax@24, spread@32, lLaunch@40, thr0@48, thr1@56, thr2@64, lev1@72,
      lev2@80, lev3@88, epochSlots@96, minAgeSlots@104, reportTtl@112, nFloorAtoms@120, riskAuth@128(32), lpAuth@160(32),
      riskKey@192(32), padBps@224 (0 = the default)]`. -/
def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 232) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor payer
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpPfl    ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lpPfl
  requireNonDup rcfg; requireNonDup payer; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup lpPfl; requireNonDup rcPda
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.size) Err.invalidAccountData
  requireFunded rcfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) RErr.progMismatch
  -- percProg must at least be a program; WHICH Core it is cannot be fixed on-chain (deployments differ), so
  -- clients check `cfg.percProg` against their Core id (client/risk.ts `assertCfgBound`; council #5).
  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch
  -- Core dex + market (genuine, same dex)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) 0) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  requireFunded mkt
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) RErr.bindMismatch
  -- v8c (M4b): WHO may bind an RC to this market. The payer (a signer, above) must control the market's immutable
  -- rewardRecipient: be it (wallet-fee market), or vouch through the optional 8th account (`recAuthority`). A stranger gets 1039.
  let isRecip ← pubkeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr payer)
  recAuthority n isRecip rcPda mkt payer
  -- ONE controller per market and creator: the cfg stands at their address, and it was empty (above). A cfg is never emptied again.
  let _ ← canonBump TAG_CFG (AccountView.keyPtr mkt) (AccountView.keyPtr payer) progId (AccountView.keyPtr rcfg) RErr.badPda
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  -- dials
  let im ← loadU64 mData MktOff.imBps
  let mm ← loadU64 mData MktOff.mmBps
  SolanaM.require (im > 0 && im <= BPS_DEN) RErr.badParams
  let lTier := 1000000 / im
  let lam ← loadU64 ix.ptr 8
  let kink ← loadU64 ix.ptr 16
  let util ← loadU64 ix.ptr 24
  let spread ← loadU64 ix.ptr 32
  let launch ← loadU64 ix.ptr 40
  let t0 ← loadU64 ix.ptr 48
  let t1 ← loadU64 ix.ptr 56
  let t2 ← loadU64 ix.ptr 64
  let l1 ← loadU64 ix.ptr 72
  let l2 ← loadU64 ix.ptr 80
  let l3 ← loadU64 ix.ptr 88
  let ep ← loadU64 ix.ptr 96
  let vm ← loadU8 ix.ptr 2
  let am ← loadU8 ix.ptr 3
  SolanaM.require (dialsOk lam kink util spread im mm (← loadU64 mData MktOff.tradeFeeBps) launch lTier t0 t1 t2 l1 l2 l3)
    RErr.badParams
  userSpread (← loadU64 mData MktOff.maxMoveBps) spread
  SolanaM.require (ep >= 1 && ep <= 216000 && vm <= 1 && am <= 3) RErr.badParams
  let pad0 ← loadU64 ix.ptr 224
  let pad := if pad0 == 0 then PAD_DEFAULT else pad0
  SolanaM.require (padOk pad) RErr.badParams
  -- a zero LP authority would lock the LP capital for good (council lean-risk-r1 #5)
  SolanaM.require (!(← OldKernels.pubkeyIsZero (ix.ptr + 160))) RErr.badParams
  -- LP portfolio: Core Op 5 with owner = rcPda
  requireFunded lpPfl
  -- a pool of a user's market only in a closed dex: no ordinary wallet may stand on the other side
  if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then SolanaM.require (← dexClosed dex) RErr.bindMismatch
  cpiInitPortfolio percProg dex lpPfl rcPda (AccountView.keyPtr rcfg) progId bump
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData 0) == MAGIC_PORTFOLIO) RErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr rcPda) RErr.birthMismatch
  let now ← OldKernels.getClockSlot
  let cData := AccountView.dataPtr rcfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_RCFG
  storeU8  cData CfgOff.bump bump
  initMode mData cData dex vm
  storeU8  cData CfgOff.attMaxTier am
  storeU8  cData CfgOff.version CFG_ORDERS
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)      (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.market)   (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.lpPfl)    (AccountView.keyPtr lpPfl)
  pubkeyCopy (cData + CfgOff.riskAuth) (ix.ptr + 128)
  pubkeyCopy (cData + CfgOff.lpAuth)   (ix.ptr + 160)
  initReportKey mData cData (ix.ptr + 192)
  storeU64 cData CfgOff.marketId (← loadU64 mData MktOff.marketId)
  storeU64 cData CfgOff.lambdaBps lam
  storeU64 cData CfgOff.kinkBps kink
  storeU64 cData CfgOff.utilMaxBps util
  storeU64 cData CfgOff.spreadBps spread
  storeU64 cData CfgOff.lLaunch launch
  storeU64 cData CfgOff.lTier lTier
  storeU64 cData CfgOff.thr0 t0
  storeU64 cData CfgOff.thr1 t1
  storeU64 cData CfgOff.thr2 t2
  storeU64 cData CfgOff.lev1 l1
  storeU64 cData CfgOff.lev2 l2
  storeU64 cData CfgOff.lev3 l3
  storeU64 cData CfgOff.epochSlots ep
  storeU64 cData CfgOff.minAgeSlots (← loadU64 ix.ptr 104)
  storeU64 cData CfgOff.t0Slot now
  storeU64 cData CfgOff.ceilX100 launch
  storeU64 cData CfgOff.ceilSlot now
  storeU64 cData CfgOff.bufferSeen (← loadU64 mData MktOff.buffer)
  storeU64 cData CfgOff.reportTtl (← loadU64 ix.ptr 112)
  storeU64 cData CfgOff.nFloorAtoms (← loadU64 ix.ptr 120)
  storeU64 cData CfgOff.lastTarget launch
  storeU64 cData CfgOff.padBps pad
  log64 EVT_INIT now lTier launch lam

/-! ### Coverage records
  Creation never needs more than one CPI per instruction (lean-svm TraceSpillSafe): `Trade` creates a fresh record
  with ONE `CreateAccount` after the Core fill; an address someone pre-funded is initialised by `InitRec`
  (op 7) in two single-CPI steps (Allocate, then Assign), so pre-funding cannot block a portfolio. -/

/-- Validate an existing record of `(rcfg, takerPfl)`. -/
def checkRec (rec : AccountView) (cfgKey pflKey progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) RErr.recMismatch
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  SolanaM.require ((← loadU8 rData RecOff.version) == REC_VERSION) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) cfgKey RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) pflKey RErr.recMismatch

/-- Write the record header (after the account became ours). -/
def initRecData (rData : Ptr) (cfgKey pflKey : Ptr) (bump : UInt64) : SolanaM Unit := do
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_REC
  storeU8  rData RecOff.bump bump.toUInt8
  storeU8  rData RecOff.version REC_VERSION
  pubkeyCopy (rData + RecOff.rcfg) cfgKey
  pubkeyCopy (rData + RecOff.pfl) pflKey

/-- Replace a record `(rL, rM)` by `(nL, nM)` in the cfg aggregates (saturating: never reverts). Its own function (v8, lean-svm
    24dcb46 strict replay). -/
@[noinline] def updateAgg (cData : Ptr) (rL : Bool) (rM : UInt64) (nL : Bool) (nM : UInt64) : SolanaM Unit := do
  let rcL ← loadU64 cData CfgOff.rcLong
  let rcS ← loadU64 cData CfgOff.rcShort
  let oL := if rL then rM else 0
  let oS := if rL then 0 else rM
  let l1 := if rcL >= oL then rcL - oL else 0
  let s1 := if rcS >= oS then rcS - oS else 0
  let l2 := satAdd l1 (if nL then nM else 0)
  let s2 := satAdd s1 (if nL then 0 else nM)
  storeU64 cData CfgOff.rcLong l2
  storeU64 cData CfgOff.rcShort s2

/-- v8h (option B, PROD-044) pure guard of the LP lock: the LP's principal and a σ lowering are refused (`RErr.recordsOpen`) exactly while the
    cfg has an open holder record (`rcLong ≠ 0 ∨ rcShort ≠ 0`) AND the bound market is ACTIVE. Flat cfg, WINDDOWN, RESOLVED and TOMBSTONED
    release it; a CLOSED bound market never reaches it (`lpWithdrawClosed`, flat-portfolio branch). Why it exists:
    docs/risk-spec-2.11.md "The LP lock while records are open (v8h)". Pure `Bool` of `(rcLong, rcShort, status)`, same shape as
    LongTailVault `rcLockOk`; handleLpWithdraw and handleSetDials call it verbatim. -/
@[inline] def lpWdUnlocked (rcLong rcShort : UInt64) (status : UInt8) : Bool :=
  (rcLong == 0 && rcShort == 0) || status != STATUS_ACTIVE

theorem lpWdUnlocked_refuses (l s : UInt64) (st : UInt8) (h : l ≠ 0 ∨ s ≠ 0) (hst : st = STATUS_ACTIVE) :
    lpWdUnlocked l s st = false := by
  unfold lpWdUnlocked
  have e : (l == 0 && s == 0) = false := by
    rcases h with h | h <;> simp [h]
  simp [e, hst]

theorem lpWdUnlocked_flat (st : UInt8) : lpWdUnlocked 0 0 st = true := by simp [lpWdUnlocked]

theorem lpWdUnlocked_released (l s : UInt64) (st : UInt8) (h : st ≠ STATUS_ACTIVE) : lpWdUnlocked l s st = true := by
  simp [lpWdUnlocked, h]

theorem lpWdUnlocked_iff (l s : UInt64) (st : UInt8) :
    lpWdUnlocked l s st = true ↔ ((l = 0 ∧ s = 0) ∨ st ≠ STATUS_ACTIVE) := by
  simp [lpWdUnlocked]

/-- v8b stress kernel (pure, ≤ 5 arguments; `CapitalV8.stressImFee_ok`): Core's buyer requirement on `w` effective units at the
    stressed mark `pS` = Core `computeMarginWithAdlFloor` (K:282) with the WORST-CASE ADL dust margin `⌊(w − 1)/2e6⌋ + 1`
    (K:269 with `oi < raw`, so it does not depend on the side's live `(oi, raw)`) and the minMm floor, plus the buyer fee
    `computeMarginReq w pS fee` (K:1102); 0 for `w = 0`. -/
@[noinline] def stressImFee (w pS im minMm feeBps : UInt64) : SolanaM UInt64 := do
  let notional ← mulDiv64Ceil w pS POS_SCALE
  let r0 ← mulDiv64Ceil notional im BPS_DEN
  let r := satAdd r0 ((w - 1) / 2000000 + 1)
  let imW := if r < minMm then minMm else r
  let fee ← mulDiv64Ceil notional feeBps BPS_DEN
  return (if w == 0 then 0 else satAdd imW fee)

/-- v8b stress requirement of the LP lock (owner decision PROD-016): with `up = ⌈mark·σ/1e4⌉` and `pS = mark + up`,
    `stressImFee w pS` + `⌈l·up/1e6⌉` on the loss leg `l` (= L*, see `lpCovers`); saturating (a wrapped term can only refuse a
    gated action). Nat model: `CapitalV8.stressReqN`. What a lock that holds buys is stated only in
    docs/risk-spec-2.11.md ("The risk window"); `CapitalV8.window_path` is the theorem (old Core, model only). Nothing here restates it. -/
@[noinline] def stressReq (mData : Ptr) (w l sigma : UInt64) : SolanaM UInt64 := do
  let mark ← loadU64 mData MktOff.markPrice
  let up ← mulDiv64Ceil mark sigma BPS_DEN
  let imf ← stressImFee w (← checkedAdd64 mark up) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.minMm) (← loadU64 mData MktOff.tradeFeeBps)
  let loss ← mulDiv64Ceil l up POS_SCALE
  return (if w == 0 then 0 else satAdd imf loss)

/-- v8 LP lock decision (the handlers call it verbatim): the LP's settled equity covers the requirement on BOTH worst-case sides. -/
def lpLockOk (reqL reqS eq : UInt64) : Bool := reqL <= eq && reqS <= eq

/-- The LP lock: `stressReq` on W = max(wL, wS) and L* = max(wL + rcL, wS + rcS), at the cfg's `padBps`, is within the LP's settled
    equity (`freshEquity`). `wL = s + rcL` and `wS = rcS - s` (at least 0), with `s` the LP's signed position and the records at the
    live ratio. Which calls run it and what it buys: docs/risk-spec-2.11.md ("The anchor", "The risk window"). Why L*:
    `CapitalV8.Path.path_drain`, `tv_le_lstar` (old Core, model only). -/
@[noinline] def lpCovers (cData mData lpData : Ptr) (mid : UInt64) (lpLong : Bool) (m rcLraw rcSraw : UInt64) :
    SolanaM Bool := do
  let pad ← loadU64 cData CfgOff.padBps
  let aL ← sideEff mData true rcLraw
  let aS ← sideEff mData false rcSraw
  let wL := if lpLong then satAdd m aL else (if aL >= m then aL - m else 0)
  let wS := if lpLong then (if aS >= m then aS - m else 0) else satAdd aS m
  let lL := satAdd wL aL
  let lS := satAdd wS aS
  let req ← stressReq mData (if wL < wS then wS else wL) (if lL < lS then lS else lL) pad
  return lpLockOk req req (← freshEquity mData lpData mid)

/-- Core `computeMarginWithAdlFloor` (K:282) of `eff` effective units on side `long` at `imr` bps (the taker requirement of
    `postFillGate`, G:361). Its own function (v8): inlined into `postFillGate` it hit a lean-svm forwardOpt validator
    incompleteness (two add-offset facts for one register, step #4), see logs/optdiag.log. -/
@[noinline] def sideMarginAdl (mData : Ptr) (long : Bool) (eff mark imr : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  let minMm ← loadU64 mData MktOff.minMm
  -- = `computeMarginWithAdlFloor eff oi raw mark imr minMm` (K:282) without its `eff == 0` early return (as `bookReq`)
  let r0 ← mulDiv64Ceil (← mulDiv64Ceil eff mark POS_SCALE) imr BPS_DEN
  let r ← checkedAdd64 r0 (OldKernels.adlDustMargin eff oi raw)
  return (if eff == 0 then 0 else if r < minMm then minMm else r)

/-- `Leg.cachedIm` of `pflData`'s leg on `mid` (the slot `findLegLoop` finds; read as before at that slot). Its own function (v8,
    lean-svm 24dcb46 strict replay). -/
@[noinline] def legCachedIm (pflData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  loadU64 (OldKernels.legPtrAt pflData slot) LegOff.cachedIm

/-! ### Trade

One order goes through stages that pass their numbers in a buffer (`sim`), because lean-svm's certifier follows many small functions
more easily than one with many joins. -/

/-! Where each number stands in the buffer. "Units" are `Leg.rawBasis`, everything else is contracts. `0/1` are flags. -/
namespace Sim
  def recL    : UInt64 := 0    -- u8 0/1: the record after the fill is long
  def recM    : UInt64 := 8    -- the record after the fill, units
  def tbL     : UInt64 := 16   -- u8 0/1: the taker is long before
  def tbR     : UInt64 := 24   -- the taker's units before
  def tbM     : UInt64 := 32   -- the taker's position before
  def lbL     : UInt64 := 40   -- u8 0/1: the LP is long before
  def lbM     : UInt64 := 48   -- the LP's position before
  def wb      : UInt64 := 56   -- W before
  def rL      : UInt64 := 64   -- u8 0/1: the record before is long
  def rM      : UInt64 := 72   -- the record before, units
  def qtyIn   : UInt64 := 80
  def limitPx : UInt64 := 88
  def flags   : UInt64 := 96   -- 1 the taker buys, 2 reduce-only, 4 the record existed, 8 the order goes against the taker's position
  def capT    : UInt64 := 104  -- what the taker's position is worth if the order goes against it, else 0
  def qty     : UInt64 := 112  -- what is sent to Core
  def burn    : UInt64 := 120  -- units the taker gives up if the order stays within `capT`, else the largest number
  def mid     : UInt64 := 128
  def now     : UInt64 := 136
  def opening : UInt64 := 144  -- units opened by the fill
  def unc     : UInt64 := 152  -- units reduced that no record covers
  def cov     : UInt64 := 160  -- units reduced that the record covers
  def taL     : UInt64 := 168  -- 0/1: the taker is long after
  def taR     : UInt64 := 176  -- the taker's units after
  def laL     : UInt64 := 184  -- 0/1: the LP is long after
  def laM     : UInt64 := 192  -- the LP's position after
  def c       : UInt64 := 200  -- the LP's settled equity after
  def n0      : UInt64 := 208  -- N before the LevGuard report
  def mark    : UInt64 := 216
  def n       : UInt64 := 224  -- N with the LevGuard report
  def users   : UInt64 := 232  -- everybody but the LP on the taker's side
  def taM     : UInt64 := 240  -- the taker's position after
  def crowd   : UInt64 := 248  -- 0/1: the opening part makes the LP's position larger
  def size    : UInt64 := 256
end Sim

/-- The record after the fill replaces the one before in the cfg's sums, and is handed on. `taLc` is `taL` as 0/1. -/
@[noinline] def recUpdate (cData sim : Ptr) (taLc nM : UInt64) : SolanaM Unit := do
  let rL := (← loadU8 sim Sim.rL) == 1
  let rR ← loadU64 sim Sim.rM
  let nL := taLc == 1 && nM != 0
  updateAgg cData rL rR nL nM
  storeU8  sim Sim.recL (if nL then 1 else 0)
  storeU64 sim Sim.recM nM

/-- The fill needs the gates: the taker's on an opening part, the LP's on anything that is not a pure covered exit. -/
def gated (opening unc : UInt64) : Bool := opening != 0 || unc != 0

/-- After the fill, 1: split what the taker's position did, in units, into the covered reduction, the uncovered one and the opening
    part (models `redN`, `openN`, `covN`, `recNextN`), and update the record. -/
@[noinline] def pfgRec (cData takerData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim Sim.mid
  let tbL := (← loadU8 sim Sim.tbL) == 1
  let tbR ← loadU64 sim Sim.tbR
  let rL := (← loadU8 sim Sim.rL) == 1
  let rR ← loadU64 sim Sim.rM
  let taL ← legLong takerData mid
  let taR ← legRawMag takerData mid
  let same := taR != 0 && tbR != 0 && taL == tbL
  let red := if tbR == 0 then 0 else if same then (if taR < tbR then tbR - taR else 0) else tbR
  let opening := if taR == 0 then 0 else if same then (if taR > tbR then taR - tbR else 0) else taR
  let rValid := rR != 0 && tbR != 0 && rL == tbL
  let cov := if rValid then (if red < rR then red else rR) else 0
  let unc := red - cov
  -- what is left of the record on the reduced side, plus the opening part; never more than the live position
  let r1 := if rValid then rR - cov else 0
  let r2 := if opening > 0 then (if same then satAdd r1 opening else opening) else r1
  let nM := if taR == 0 then 0 else if r2 < taR then r2 else taR
  let taLc : UInt64 := if taL then 1 else 0
  recUpdate cData sim taLc nM
  storeU64 sim Sim.opening opening
  storeU64 sim Sim.unc unc
  storeU64 sim Sim.cov cov
  storeU64 sim Sim.taL taLc
  storeU64 sim Sim.taR taR

/-- After the fill, 0: the LP's position. -/
@[noinline] def pfgLp (mData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim Sim.mid
  storeU64 sim Sim.laM (← legPosMag lpData mData mid)
  let laL ← legLong lpData mid
  storeU64 sim Sim.laL (if laL then 1 else 0)

/-- After the fill, 2 (opening part only): the age of the pool, the size limit, and whether the opening part made the LP's position
    larger (`crowd`). -/
@[noinline] def pfgCap (cData mData sim : Ptr) : SolanaM Unit := do
  let now ← loadU64 sim Sim.now
  let tbL := (← loadU8 sim Sim.tbL) == 1
  let tbM ← loadU64 sim Sim.tbM
  let lbL := (← loadU8 sim Sim.lbL) == 1
  let lbM ← loadU64 sim Sim.lbM
  let taL := (← loadU64 sim Sim.taL) == 1
  let taR ← loadU64 sim Sim.taR
  let laL := (← loadU64 sim Sim.laL) == 1
  let laM ← loadU64 sim Sim.laM
  let n0 ← loadU64 sim Sim.n0
  let mark ← loadU64 sim Sim.mark
  -- LevGuard: no opens before t0 + minAge
  SolanaM.require (satAdd (← loadU64 cData CfgOff.t0Slot) (← loadU64 cData CfgOff.minAgeSlots) <= now) RErr.tooYoung
  let n ← nEff cData n0 mark now
  let users ← usersSide mData taL laL laM
  SolanaM.require (n > 0 && users <= n) RErr.capacityFull
  let taM ← sideEff mData taL taR
  -- crowd: the LP's position after the taker's reducing part, against the one after the whole fill
  let tReduce := tbM != 0 && taL == tbL && taM <= tbM
  let flip := tbM != 0 && taL != tbL
  -- signed values biased by 2^62 (|x| ≤ 1e16 here)
  let B : UInt64 := 0x4000000000000000
  let sb := if tbL then B + tbM else B - tbM
  let sa := if taL then B + taM else B - taM
  let lb := if lbL then B + lbM else B - lbM
  let la := if laL then B + laM else B - laM
  let mid' := if tReduce then lb + sb - sa else if flip then lb + sb - B else lb
  let absMid := if mid' >= B then mid' - B else B - mid'
  let absLa := if la >= B then la - B else B - la
  storeU64 sim Sim.n n
  storeU64 sim Sim.users users
  storeU64 sim Sim.taM taM
  storeU64 sim Sim.crowd (if absLa > absMid then 1 else 0)

/-- After the fill, 3 (opening part only): the taker's own money covers all initial margins, with this position at the rate in force.
    Only paid money counts, as in Core. -/
@[noinline] def pfgReq (cData mData takerData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim Sim.mid
  let now ← loadU64 sim Sim.now
  let taL := (← loadU64 sim Sim.taL) == 1
  let c ← loadU64 sim Sim.c
  let mark ← loadU64 sim Sim.mark
  let n ← loadU64 sim Sim.n
  let users ← loadU64 sim Sim.users
  let taM ← loadU64 sim Sim.taM
  let crowd := (← loadU64 sim Sim.crowd) == 1
  let target ← liveTarget cData mData c now
  let l ← lInForce cData target now
  let im ← loadU64 mData MktOff.imBps
  let base := baseImr im l
  let kink ← loadU64 cData CfgOff.kinkBps
  let imr ← if crowd then dynImr users n base kink else pure base
  let cachedIm ← legCachedIm takerData mid
  let dyn0 ← sideMarginAdl mData taL taM mark imr
  let dyn := if dyn0 < cachedIm then cachedIm else dyn0
  let totIm ← loadU64 takerData PflOff.totalIm
  let req ← checkedAdd64 (if totIm >= cachedIm then totIm - cachedIm else 0) dyn
  let eq ← checkedAdd64 (← loadU64 takerData PflOff.capital) (← loadU64 takerData PflOff.totalLockedMm)
  SolanaM.require (eq >= req) RErr.leverage

/-- After the fill, 4 (every gated fill): the LP's side. An opening fill may grow W up to N on an ACTIVE market, a fill with an uncovered
    reduction may not grow it at all (`wGateOk`); then the LP lock. -/
@[noinline] def pfgLpGate (cData mData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim Sim.mid
  let rcL' ← loadU64 cData CfgOff.rcLong
  let rcS' ← loadU64 cData CfgOff.rcShort
  let n0 ← loadU64 sim Sim.n0
  let laL ← legLong lpData mid
  let laM ← loadU64 sim Sim.laM
  let wb ← loadU64 sim Sim.wb
  let unc ← loadU64 sim Sim.unc
  let active := (← loadU8 mData MktOff.status) == STATUS_ACTIVE
  let wa ← wLive mData laL laM rcL' rcS'
  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity
  SolanaM.require (← lpCovers cData mData lpData mid laL laM rcL' rcS') RErr.lpLock
  log64 EVT_FILL wa n0 rcL' rcS'

/-- After the fill: update the record; a pure covered exit is done then. Any other fill passes the gates above. -/
@[noinline] def postFillGate (cData mData lpData takerData sim : Ptr) : SolanaM Unit := do
  pfgLp mData lpData sim
  pfgRec cData takerData sim
  let rcL' ← loadU64 cData CfgOff.rcLong
  let rcS' ← loadU64 cData CfgOff.rcShort
  -- `!gated opening unc` as one word test (an inlined `||` returns a Bool from two exits, which the certifier's replay rejects)
  if ((← loadU64 sim Sim.opening) ||| (← loadU64 sim Sim.unc)) == 0 then
    log64 EVT_FILL 0 (← loadU64 sim Sim.cov) rcL' rcS'
    return ()
  let mid ← loadU64 sim Sim.mid
  let mark ← loadU64 mData MktOff.markPrice
  let c ← freshEquity mData lpData mid
  let n0 ← sideMost cData mData c mark
  storeU64 sim Sim.c c
  storeU64 sim Sim.n0 n0
  storeU64 sim Sim.mark mark
  if (← loadU64 sim Sim.opening) > 0 then
    pfgCap cData mData sim
    pfgReq cData mData takerData sim
  pfgLpGate cData mData lpData sim

/-- Trade flags: bit 0 reduce-only; every other bit is refused. -/
def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0

/-! ### The open gate (docs/risk-spec-2.11.md, "The open gate")
    The mark follows its public source by limited steps, so after a jump it is behind for a while. Whoever then opens at the mark takes the
    difference from the LP. So every fill that is not a covered exit needs a ticket of this slot from FeedCheck (Op 9): the source is young
    and the mark is no further from it than the pool's own spread. Then the LP never sells below the public price and never buys above it
    (`OpenGateVerify`). A covered exit needs none of it.
    A market with `maxMoveBps = 90` is a market of a user on a PushFeed feed (Core never changes the number; FeedRelay gives such a source
    to exactly these markets). There the source is the pushers' price before its limit, and after the fill the open interest is worth no
    more than the feed's `capUsd`. -/
/-- The oldest price that lets somebody open: PushFeed counts slots, Pyth seconds. -/
def FEED_AGE      : UInt64 := 100
def PYTH_AGE_SECS : UInt64 := 40
def TICKET_SLOT_MAX : UInt64 := 0xFFFFFFFFF  -- 2^36 - 1
/-- The mark may be as far from the source as the pool's spread, and never further than this. A wider spread protects against who sees the
    price before the source does; the gate does not give that away. -/
def GAP_MAX_BPS   : UInt64 := 30
def TICKET_USD    : UInt64 := 0x7FFFFFF      -- 2^27 - 1, above `PushFeed.CAP_MAX` in dollars

/-- How far the mark may be from the source: bps of the mark. -/
def gapBps (spread : UInt64) : UInt64 := if spread < GAP_MAX_BPS then spread else GAP_MAX_BPS

/-- There is a price, the mark is within `gapBps` of it on both sides, and the ticket can hold the numbers.
    (One comparison at a time: the certifier does not follow a longer condition here.) -/
@[noinline] def feedNumbers (raw mark spread now cap : UInt64) : SolanaM Unit := do
  SolanaM.require (raw != 0) RErr.feedGate
  SolanaM.require (raw <= MAX_PRICE) RErr.feedGate
  SolanaM.require (mark <= MAX_PRICE) RErr.feedGate
  SolanaM.require (spread <= BPS_DEN) RErr.feedGate -- a pool from before `dialsOk` bounded it
  let d := mark * gapBps spread / BPS_DEN
  SolanaM.require (raw <= mark + d) RErr.feedGate
  SolanaM.require (mark <= raw + d) RErr.feedGate
  SolanaM.require (now <= TICKET_SLOT_MAX) RErr.feedGate
  SolanaM.require (cap <= PushFeed.CAP_MAX) RErr.feedGate

/-- What a ticket of slot `now` starts with: the slot, and whether the mark already had its one step of this slot (`last` =
    `lastOracleSlot`; Core takes one price a slot). So a price update between the check and the order makes the ticket worthless. -/
def ticketHead (now last : UInt64) : UInt64 := (now <<< 1) ||| (if last == now then 1 else 0)
/-- The ticket: its head, and the cap in whole dollars, rounded down (0 in a market on a Pyth feed). -/
def ticket (now last cap : UInt64) : UInt64 := (ticketHead now last <<< 27) ||| (cap / 1_000_000)
/-- The cap that a ticket holds, in atoms. -/
def ticketCap (t : UInt64) : UInt64 := (t &&& TICKET_USD) * 1_000_000
/-- After the fill, never for a covered exit: the ticket of this slot and this mark; in a user market also the open interest inside its cap. -/
@[noinline] def feedGate (cData mData : Ptr) (now exitQ : UInt64) : SolanaM Unit := do
  if exitQ != 1 then
    let t ← loadU64 cData CfgOff.lastTarget
    let last ← loadU64 mData MktOff.lastOracleSlot
    SolanaM.require (t >>> 27 == ticketHead now last) RErr.feedGate
    let mv ← loadU64 mData MktOff.maxMoveBps
    if mv == USER_MOVE_BPS then
      let mark ← loadU64 mData MktOff.markPrice
      let usdL ← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.oiLong) mark POS_SCALE
      let usdS ← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.oiShort) mark POS_SCALE
      SolanaM.require (usdL <= ticketCap t) RErr.feedGate
      SolanaM.require (usdS <= ticketCap t) RErr.feedGate

/-- What a position of `units` on side `long` is worth in contracts, rounded down: all that Core lets its holder trade away. -/
@[noinline] def sideWorth (mData : Ptr) (long : Bool) (units : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  OldKernels.worth units oi raw

/-- The units that Core takes from a position when `qty` of the `capT > 0` contracts that it is worth go (`TradeSides.move`): all of
    them with the last contract, otherwise the share rounded up. -/
@[noinline] def burnOf (mData : Ptr) (long : Bool) (units capT qty : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  if qty == capT || oi == 0 then return units
  if oi == raw then return qty
  mulDiv64Ceil qty raw oi

/-- Before the fill, 1: the taker's position (units and contracts) and the LP's. -/
@[noinline] def tradePreLegs (mData tData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim Sim.mid
  let tbL ← legLong tData mid
  storeU8  sim Sim.tbL (if tbL then 1 else 0)
  storeU64 sim Sim.tbR (← legRawMag tData mid)
  storeU64 sim Sim.tbM (← legPosMag tData mData mid)
  let lbL ← legLong lpData mid
  storeU8  sim Sim.lbL (if lbL then 1 else 0)
  storeU64 sim Sim.lbM (← legPosMag lpData mData mid)

/-- Before the fill, 2: W. -/
@[noinline] def tradePreW (cData mData sim : Ptr) : SolanaM Unit := do
  let lbL := (← loadU8 sim Sim.lbL) == 1
  let lbM ← loadU64 sim Sim.lbM
  storeU64 sim Sim.wb (← wLive mData lbL lbM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort))

/-- Before the fill, 3: how much is sent to Core. Reduce-only is cut to what the position is worth, so "close all" is any large
    number; it is refused if the order would not reduce, or if the position is worth nothing (Core Op 13 clears that one). -/
@[noinline] def tradeQty (mData sim : Ptr) : SolanaM Unit := do
  let tbL := (← loadU8 sim Sim.tbL) == 1
  let tbR ← loadU64 sim Sim.tbR
  let qtyIn ← loadU64 sim Sim.qtyIn
  let fl ← loadU64 sim Sim.flags
  let buys := (fl &&& 1) != 0
  let ro := (fl &&& 2) != 0
  let reducing := tbR != 0 && tbL != buys
  SolanaM.require (!ro || reducing) RErr.badParams
  let worthT ← sideWorth mData tbL tbR
  let capT := if reducing then worthT else 0
  let qty := if ro && qtyIn > capT then capT else qtyIn
  SolanaM.require (qty > 0) RErr.badParams
  let burn ← if qty <= capT then burnOf mData tbL tbR capT qty else pure 0xFFFFFFFFFFFFFFFF
  storeU64 sim Sim.flags (if reducing then fl ||| 8 else fl)
  storeU64 sim Sim.capT capT
  storeU64 sim Sim.qty qty
  storeU64 sim Sim.burn burn

/-- Before the fill, 4: 1 if the order is a covered exit: it stays within the taker's position and the record covers the units that
    go. It trades at exactly the mark, so in Core the taker pays nothing and needs neither margin nor a young price. -/
@[noinline] def quoteExit (sim : Ptr) : SolanaM UInt64 := do
  let tbL := (← loadU8 sim Sim.tbL) == 1
  let tbR ← loadU64 sim Sim.tbR
  let rL := (← loadU8 sim Sim.rL) == 1
  let rM ← loadU64 sim Sim.rM
  let bound := ((← loadU64 sim Sim.flags) &&& 4) != 0
  let capT ← loadU64 sim Sim.capT
  let qty ← loadU64 sim Sim.qty
  let burn ← loadU64 sim Sim.burn
  let rValid := bound && rM != 0 && rL == tbL && qty <= capT
  let exitQuote := rValid && (rM >= tbR || burn <= rM)
  return (if exitQuote then 1 else 0)

/-- Before the fill, 5: the fee for a crowded side, bps of this order: only for its opening part, spread over the whole and rounded up.
    `most`: a limit on the side from outside the pool, in contracts (a priced order: the depth of the token's own market). -/
@[noinline] def quoteFee (cData mData lpData sim : Ptr) (most : UInt64) : SolanaM UInt64 := do
  let tbL := (← loadU8 sim Sim.tbL) == 1
  let tbM ← loadU64 sim Sim.tbM
  let lbL := (← loadU8 sim Sim.lbL) == 1
  let lbM ← loadU64 sim Sim.lbM
  let buys := ((← loadU64 sim Sim.flags) &&& 1) != 0
  let qty ← loadU64 sim Sim.qty
  let mid ← loadU64 sim Sim.mid
  let now ← loadU64 sim Sim.now
  let sameDir := tbM == 0 || tbL == buys
  let opening := if sameDir then qty else (if qty > tbM then qty - tbM else 0)
  if opening == 0 then return 0
  let mark ← loadU64 mData MktOff.markPrice
  let c ← freshEquity mData lpData mid
  let n0 ← sideMost cData mData c mark
  let nPool ← nEff cData n0 mark now
  let nPre := if most < nPool then most else nPool
  let usersPre ← usersSide mData buys lbL lbM
  let usersEst ← checkedAdd64 usersPre opening
  let uf ← utilFee usersEst nPre (← loadU64 cData CfgOff.kinkBps) (← loadU64 cData CfgOff.utilMaxBps)
  if uf == 0 then return 0
  mulDiv64Ceil uf opening qty

/-- Before the fill, 6: the price: the mark for a covered exit, else the mark ± (spread + crowd fee), kept inside Core's band around the
    mark (`⌊mark · (im - mm) / 10000⌋`, `TradeFill.fill`); then the taker's limit. -/
@[noinline] def quotePx (cData mData sim : Ptr) (exitQ ufFill : UInt64) : SolanaM UInt64 := do
  let buys := ((← loadU64 sim Sim.flags) &&& 1) != 0
  let limitPx ← loadU64 sim Sim.limitPx
  let mark ← loadU64 mData MktOff.markPrice
  let feeBps := (← loadU64 cData CfgOff.spreadBps) + ufFill
  let px0 ← if buys then mulDiv64Ceil mark (BPS_DEN + feeBps) BPS_DEN
            else mulDiv64 mark (BPS_DEN - feeBps) BPS_DEN
  let im0 ← loadU64 mData MktOff.imBps
  let mm0 ← loadU64 mData MktOff.mmBps
  let slip ← mulDiv64 mark (if im0 > mm0 then im0 - mm0 else 0) BPS_DEN
  let px := if exitQ == 1 then mark
            else if buys then (if px0 > mark + slip then mark + slip else px0)
            else (if px0 + slip < mark then mark - slip else px0)
  if limitPx != 0 then
    SolanaM.require (if buys then px <= limitPx else px >= limitPx) RErr.limitPrice
  return px

/-- Op 1 `Trade`: the taker against the LP, one Core trade in one market. -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && n <= 18 && ix.len >= 24) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let lp         ← AccountView.nextCursor mkt
  let rcPda      ← AccountView.nextCursor lp
  let takerPfl   ← AccountView.nextCursor rcPda
  let takerOwner ← AccountView.nextCursor takerPfl
  let takerRec   ← AccountView.nextCursor takerOwner
  let sysProg    ← AccountView.nextCursor takerRec
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lp; requireNonDup rcPda; requireNonDup takerPfl
  requireNonDup takerOwner; requireNonDup takerRec; requireNonDup sysProg
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkLp lp cData
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr rcPda) RErr.badPda
  SolanaM.require (← AccountView.isSigner takerOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  requireFunded takerPfl
  let takerBuys ← loadU8 ix.ptr 1
  SolanaM.require (takerBuys <= 1) RErr.badParams
  let pos ← loadU8 ix.ptr 2
  let flags ← loadU8 ix.ptr 3
  SolanaM.require (flagsOk flags) RErr.badParams
  let ro := (flags &&& 1) == 1
  let qtyIn ← loadU64 ix.ptr 8
  let limitPx ← loadU64 ix.ptr 16
  SolanaM.require (qtyIn > 0) RErr.badParams
  -- the record: bound, or created after the fill (first fill of this portfolio)
  let cfgKey := AccountView.keyPtr rcfg
  let pflKey := AccountView.keyPtr takerPfl
  let fresh ← pubkeyEq (AccountView.ownerPtr takerRec) progId
  let newBump ← if fresh then do
      checkRec takerRec cfgKey pflKey progId
      pure 256
    else do
      checkSystemProg sysProg
      SolanaM.require ((← AccountView.lamports takerRec) == 0) RErr.recMismatch -- pre-funded: InitRec (op 7) first
      canonBump TAG_REC cfgKey pflKey progId (AccountView.keyPtr takerRec) RErr.recMismatch
  let rData := AccountView.dataPtr takerRec
  let rLb ← if newBump == 256 then loadU8 rData RecOff.isLong else pure 0
  let rM ← if newBump == 256 then loadU64 rData RecOff.mag else pure 0
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr takerPfl
  let now ← OldKernels.getClockSlot
  noteBadDebt cData mData now
  let sim ← stackAlloc 256
  storeU64 sim Sim.mid (← loadU64 cData CfgOff.marketId)
  storeU64 sim Sim.now now
  tradePreLegs mData tData lpData sim
  tradePreW cData mData sim
  storeU8  sim Sim.rL (if rLb == 1 then 1 else 0)
  storeU64 sim Sim.rM rM
  storeU64 sim Sim.qtyIn qtyIn
  storeU64 sim Sim.limitPx limitPx
  storeU64 sim Sim.flags ((if takerBuys == 1 then 1 else 0) ||| (if ro then 2 else 0) ||| (if newBump == 256 then 4 else 0))
  tradeQty mData sim
  let exitQ ← quoteExit sim
  let ufFill ← quoteFee cData mData lpData sim 0xFFFFFFFFFFFFFFFF
  let px ← quotePx cData mData sim exitQ ufFill
  let qty ← loadU64 sim Sim.qty
  let others ← if n > 10 then AccountView.nextCursor sysProg else pure 0
  cpiTrade percProg dex mkt takerPfl takerOwner lp rcPda (takerBuys == 1) (flags &&& 1) qty px others (n - 10) pos.toUInt64 cfgKey
    (← loadU8 cData CfgOff.bump)
  log64 EVT_ROUTE exitQ qty (← loadU64 sim Sim.capT) (← loadU64 sim Sim.burn)
  postFillGate cData mData lpData tData sim
  feedGate cData mData now exitQ
  -- move the leverage ceiling towards its target (best effort)
  let c' ← freshEquity mData lpData (← loadU64 sim Sim.mid)
  let tgt ← liveTarget cData mData c' now
  ratchetTouch cData tgt now
  if newBump != 256 then
    pdaSystemCpi sysProg takerOwner takerRec TAG_REC cfgKey pflKey progId newBump RecOff.size REC_RENT 0
    initRecData rData cfgKey pflKey newBump
  storeU8  rData RecOff.isLong (← loadU8 sim Sim.recL)
  storeU64 rData RecOff.mag (← loadU64 sim Sim.recM)
  log64 EVT_FILL qty px ufFill (if takerBuys == 1 then 1 else 0)

/-- FeedCheck, a feed of our PushFeed program, still under the pushers that the relay `rl` was set up with (a closed feed's address can be used
    again under others): the price they agree on, before its limit, at most `FEED_AGE` slots old; and the cap. -/
@[noinline] def pushSource (rl : Ptr) (feed : AccountView) (now : UInt64) : SolanaM (UInt64 × UInt64) := do
  SolanaM.require ((← AccountView.dataLen feed) == PushFeed.FeedOff.size) RErr.feedProof
  let fd := AccountView.dataPtr feed
  requireKeyEq (fd + PushFeed.FeedOff.set) (rl + FeedRelay.CfgOff.sourceFeedId) RErr.feedProof
  let pub ← loadU64 fd OracleAdapter.FeedOff.publishSlot
  SolanaM.require (pub <= now) RErr.feedGate
  SolanaM.require (now - pub <= FEED_AGE) RErr.feedGate
  let raw ← loadU64 fd OracleAdapter.FeedOff.price
  let cap ← loadU64 fd PushFeed.FeedOff.capUsd
  return (raw, cap)

/-- FeedCheck, a Pyth price: at most `PYTH_AGE_SECS` old (the relay's own limit may be longer) and as sure as the relay wants it. -/
@[noinline] def pythYoung (rl feed : Ptr) (raw conf ts : UInt64) : SolanaM Unit := do
  let pub ← loadU64 feed OracleAdapter.PythOff.publishTime
  SolanaM.require (ts <= pub + PYTH_AGE_SECS) RErr.feedGate
  let most ← mulDiv64 raw (← loadU64 rl FeedRelay.CfgOff.maxConfBps) BPS_DEN
  SolanaM.require (conf <= most) RErr.feedGate

/-- Op 9 `FeedCheck` `[rcfg(W), mkt, relayCfg, feed]` (anybody): checks the mark against the market's source and leaves the ticket for this slot.
    The market names the relay's address, which is made from the relay account's key and its owner program, and the relay account names the
    feed: so nobody can bring another feed. A market whose price does not come from a relay of this form gets no ticket. -/
def handleFeedCheck (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let mkt   ← AccountView.nextCursor rcfg
  let relay ← AccountView.nextCursor mkt
  let feed  ← AccountView.nextCursor relay
  requireNonDup rcfg; requireNonDup mkt; requireNonDup relay; requireNonDup feed
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly -- a pool of priced orders takes no tickets
  checkBoundMkt mkt cData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) RErr.feedProof
  let rl := AccountView.dataPtr relay
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rl FeedRelay.CfgOff.pdaBump) (AccountView.ownerPtr relay)
    (mData + MktOff.oracleAuth) RErr.feedProof
  requireKeyEq (rl + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) RErr.feedProof
  requireKeyEq (AccountView.keyPtr feed) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedProof
  requireKeyEq (AccountView.ownerPtr feed) (rl + FeedRelay.CfgOff.sourceOwner) RErr.feedProof
  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate
  let srcType ← loadU8 rl FeedRelay.CfgOff.sourceType
  let mv ← loadU64 mData MktOff.maxMoveBps
  let (now, ts) ← FeedRelay.getClock
  let (raw, cap) ← if mv == USER_MOVE_BPS then do
      SolanaM.require (srcType == FeedRelay.SRC_PUSH) RErr.feedProof
      pushSource rl feed now
    else do
      SolanaM.require (srcType == OracleAdapter.FEED_PYTH_V2) RErr.feedProof
      let (p, c) ← FeedRelay.readSource rl feed true now ts
      pythYoung rl (AccountView.dataPtr feed) p c ts
      pure (p, 0)
  let mark ← loadU64 mData MktOff.markPrice
  feedNumbers raw mark (← loadU64 cData CfgOff.spreadBps) now cap
  storeU64 cData CfgOff.lastTarget (ticket now (← loadU64 mData MktOff.lastOracleSlot) cap)
  log64 EVT_FEED raw mark cap (← loadU64 cData CfgOff.spreadBps)

/-- Op 2 `Crank` `[rcfg(W), mkt, lp]` (permissionless): stress snapshot + ratchet toward the live target. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  let mkt ← AccountView.nextCursor rcfg
  let lp  ← AccountView.nextCursor mkt
  requireNonDup rcfg; requireNonDup mkt; requireNonDup lp
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkLp lp cData
  let mData := AccountView.dataPtr mkt
  let now ← OldKernels.getClockSlot
  noteBadDebt cData mData now
  let c ← freshEquity mData (AccountView.dataPtr lp) (← loadU64 cData CfgOff.marketId)
  let tgt ← liveTarget cData mData c now
  ratchetTouch cData tgt now
  let st ← stressOf cData mData now
  log64 EVT_CRANK tgt (← loadU64 cData CfgOff.ceilX100) st c

/-- Op 3 `Report` (risk key): LevGuard REPORT subset (LG:117-134, W:50243-50269). -/
def handleReport (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let key ← AccountView.nextCursor rcfg
  requireNonDup rcfg; requireNonDup key
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require (!(← OldKernels.pubkeyIsZero (cData + CfgOff.riskKey))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr key) (cData + CfgOff.riskKey) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner key) Err.missingRequiredSignature
  let lCap ← loadU64 ix.ptr 8
  let nMult ← loadU64 ix.ptr 16
  SolanaM.require (nMult <= BPS_DEN && lCap <= 0xFFFF) RErr.badParams
  let now ← OldKernels.getClockSlot
  storeU64 cData CfgOff.repLCap lCap
  storeU64 cData CfgOff.repNMult nMult
  storeU64 cData CfgOff.repDepth (← loadU64 ix.ptr 24)
  storeU64 cData CfgOff.repSlot (if now == 0 then 1 else now)
  log64 EVT_REPORT lCap nMult (← loadU64 ix.ptr 24) now

/-- Op 4 `SetDials` (risk authority): v2.2 tag 93 V22Tiers semantics; the stored ceiling is untouched. A σ raise
    (`padBps` @80 above the stored one) also takes `lp` and runs `lpCovers` at the new σ; why: docs/risk-spec-2.11.md "The anchor". -/
def handleSetDials (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 80) Err.invalidInstructionData
  let auth ← AccountView.nextCursor rcfg
  let mkt  ← AccountView.nextCursor auth
  requireNonDup rcfg; requireNonDup auth; requireNonDup mkt
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  SolanaM.require (!(← OldKernels.pubkeyIsZero (cData + CfgOff.riskAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr auth) (cData + CfgOff.riskAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner auth) Err.missingRequiredSignature
  let mData := AccountView.dataPtr mkt
  let lam ← loadU64 ix.ptr 8
  let kink ← loadU64 ix.ptr 16
  let util ← loadU64 ix.ptr 24
  let t0 ← loadU64 ix.ptr 32
  let t1 ← loadU64 ix.ptr 40
  let t2 ← loadU64 ix.ptr 48
  let l1 ← loadU64 ix.ptr 56
  let l2 ← loadU64 ix.ptr 64
  let l3 ← loadU64 ix.ptr 72
  SolanaM.require (dialsOk lam kink util (← loadU64 cData CfgOff.spreadBps) (← loadU64 mData MktOff.imBps)
    (← loadU64 mData MktOff.mmBps) (← loadU64 mData MktOff.tradeFeeBps) (← loadU64 cData CfgOff.lLaunch) (← loadU64 cData CfgOff.lTier)
    t0 t1 t2 l1 l2 l3) RErr.badParams
  userSpread (← loadU64 mData MktOff.maxMoveBps) (← loadU64 cData CfgOff.spreadBps)
  storeU64 cData CfgOff.lambdaBps lam
  storeU64 cData CfgOff.kinkBps kink
  storeU64 cData CfgOff.utilMaxBps util
  storeU64 cData CfgOff.thr0 t0
  storeU64 cData CfgOff.thr1 t1
  storeU64 cData CfgOff.thr2 t2
  storeU64 cData CfgOff.lev1 l1
  storeU64 cData CfgOff.lev2 l2
  storeU64 cData CfgOff.lev3 l3
  -- optional stress pad of the LP lock @80
  if ix.len >= 88 then
    let pad ← loadU64 ix.ptr 80
    SolanaM.require (padOk pad) RErr.badParams
    let oldPad ← loadU64 cData CfgOff.padBps
    -- v8h (option B, v8e pre-review HIGH-2): a σ lowering narrows the band the open holders were given, so it waits for the records
    -- to close (or a non-ACTIVE market). A refusal reverts the whole instruction.
    if pad < oldPad then
      SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← loadU8 mData MktOff.status))
        RErr.recordsOpen
    storeU64 cData CfgOff.padBps pad
    -- A raise of σ runs `lpCovers` at the new σ (1035); a lowering or the same σ runs no check and takes no accounts.
    -- Why: docs/risk-spec-2.11.md "The anchor" (σ row).
    if oldPad < pad then
      SolanaM.require (n >= 4) RErr.lpLock
      let lp  ← AccountView.nextCursor mkt
      requireNonDup lp
      checkLp lp cData
      let lpData := AccountView.dataPtr lp
      let mid ← loadU64 cData CfgOff.marketId
      let lL ← legLong lpData mid
      let lM ← legPosMag lpData mData mid
      SolanaM.require (← lpCovers cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort))
        RErr.lpLock
  log64 EVT_DIALS lam kink util (← loadU64 cData CfgOff.padBps)

/-- LpWithdraw after the bound market was closed (`boundMktClosed`): no market is read; Core refuses unless every position is flat. -/
@[noinline] def lpWithdrawClosed (percProg dex pfl rcPda destTok mint vaultPda tokProg mkt : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  cpiWithdraw percProg dex pfl rcPda destTok mint vaultPda tokProg mkt 0 amount cfgKeyPtr bump
  log64 EVT_LPWD_CLOSED amount 0 0 0

/-- Op 5 `LpWithdraw` (the LP authority): Core Op 7 from the LP. Refused with 1036 while holders have records on an ACTIVE market
    (`lpWdUnlocked`, docs/risk-spec-2.11.md "The LP lock while records are open"); after it `W ≤ N` and the LP lock must hold (1029).
    P2P positions never enter W, and a stale record is cleared by anybody with `SyncRec`. If `mkt` is at the cfg's market key but is no
    longer the bound market, `lpWithdrawClosed` runs instead. -/
def handleLpWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let lp       ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor lp
  let lpAuth   ← AccountView.nextCursor rcPda
  let destTok  ← AccountView.nextCursor lpAuth
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup lp
  requireNonDup rcPda; requireNonDup lpAuth; requireNonDup destTok; requireNonDup mint
  requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  let closed ← boundMktClosed mkt cData
  if !closed then checkBoundMkt mkt cData
  checkLp lp cData
  SolanaM.require (!(← OldKernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr lpAuth) (cData + CfgOff.lpAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner lpAuth) Err.missingRequiredSignature
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  -- byte 1 chose a receiver in v8; there are none any more
  SolanaM.require ((← loadU8 ix.ptr 1) == 0) RErr.badParams
  let amount ← loadU64 ix.ptr 8
  let mData := AccountView.dataPtr mkt
  let mid ← loadU64 cData CfgOff.marketId
  if closed then
    lpWithdrawClosed percProg dex lp rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
  else
    -- before the Core call, so a refusal moves nothing
    SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← loadU8 mData MktOff.status))
      RErr.recordsOpen
    let lpData := AccountView.dataPtr lp
    let units ← legRawMag lpData mid
    cpiWithdraw percProg dex lp rcPda destTok mint vaultPda tokProg mkt (if units == 0 then 0 else 1) amount (AccountView.keyPtr rcfg) bump
    let lL ← legLong lpData mid
    let lM ← legPosMag lpData mData mid
    let rcLraw ← loadU64 cData CfgOff.rcLong
    let rcSraw ← loadU64 cData CfgOff.rcShort
    let w ← wLive mData lL lM rcLraw rcSraw
    let c ← freshEquity mData lpData mid
    let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← loadU64 mData MktOff.markPrice)
    SolanaM.require (w <= nc) RErr.oiLock
    SolanaM.require (← lpCovers cData mData lpData mid lL lM rcLraw rcSraw) RErr.oiLock
    log64 EVT_LPWD amount c nc w

/-- Op 6 `SyncRec` (permissionless): clamp a record to its portfolio's live RAW leg on the cfg's market
    (`r ≤ rawBasis`, same side, else 0). ADL never changes a leg's raw basis, so a sync after ADL changes nothing; it
    clears records of positions moved away P2P or liquidated. A record never grows here. A portfolio that is no longer a live Core
    portfolio of the cfg's dex counts as flat. -/
def handleSyncRec (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let rec      ← AccountView.nextCursor rcfg
  let takerPfl ← AccountView.nextCursor rec
  let mkt      ← AccountView.nextCursor takerPfl
  requireNonDup rcfg; requireNonDup rec; requireNonDup takerPfl; requireNonDup mkt
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) RErr.recMismatch
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  SolanaM.require ((← loadU8 rData RecOff.version) == REC_VERSION) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) (AccountView.keyPtr rcfg) RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) (AccountView.keyPtr takerPfl) RErr.recMismatch
  let live := (← pubkeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg)) &&
    (← AccountView.dataLen takerPfl) == PflOff.size
  let mid ← loadU64 cData CfgOff.marketId
  let pM ← if live then do
      -- market numbers count per dex, and an owner can close a portfolio and make it again at the same key in another dex
      if (← loadU32 (AccountView.dataPtr takerPfl) 0) == MAGIC_PORTFOLIO &&
         (← pubkeyEq (AccountView.dataPtr takerPfl + PflOff.dex) (cData + CfgOff.dex)) then
        legRawMag (AccountView.dataPtr takerPfl) mid
      else pure 0
    else pure 0
  let pL ← if pM == 0 then pure false else legLong (AccountView.dataPtr takerPfl) mid
  let rL := (← loadU8 rData RecOff.isLong) == 1
  let rM ← loadU64 rData RecOff.mag
  let nM := if pM == 0 || pL != rL then 0 else if rM < pM then rM else pM
  let nL := rL && nM != 0
  updateAgg cData rL rM nL nM
  let l2 ← loadU64 cData CfgOff.rcLong
  let s2 ← loadU64 cData CfgOff.rcShort
  storeU8  rData RecOff.isLong (if nL then 1 else 0)
  storeU64 rData RecOff.mag nM
  log64 EVT_SYNC rM nM l2 s2

/-- Op 7 `InitRec` `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]` (anyone may pay): create the record of a
    Core portfolio ahead of its first RC fill. One system CPI per call: fresh address → CreateAccount; an address
    someone pre-funded → Allocate (the caller tops it up to the rent minimum in the same tx), then a second call
    Assigns it to this program and writes the header. An existing record is left as it is. -/
def handleInitRec (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor rcfg
  let takerPfl ← AccountView.nextCursor payer
  let rec      ← AccountView.nextCursor takerPfl
  let sysProg  ← AccountView.nextCursor rec
  requireNonDup rcfg; requireNonDup payer; requireNonDup takerPfl; requireNonDup rec; requireNonDup sysProg
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  requireFunded takerPfl
  let cfgKey := AccountView.keyPtr rcfg
  let pflKey := AccountView.keyPtr takerPfl
  if (← pubkeyEq (AccountView.ownerPtr rec) progId) then
    checkRec rec cfgKey pflKey progId
    return ()
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
  let bump ← canonBump TAG_REC cfgKey pflKey progId (AccountView.keyPtr rec) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  if (← AccountView.lamports rec) == 0 then
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    pdaSystemCpi sysProg payer rec TAG_REC cfgKey pflKey progId bump RecOff.size REC_RENT 0
    initRecData rData cfgKey pflKey bump
  else if (← AccountView.dataLen rec) == 0 then
    pdaSystemCpi sysProg payer rec TAG_REC cfgKey pflKey progId bump RecOff.size REC_RENT 8
  else
    SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
    pdaSystemCpi sysProg payer rec TAG_REC cfgKey pflKey progId bump RecOff.size REC_RENT 1
    initRecData rData cfgKey pflKey bump

/-- Op 8 `PrepareCfg` `[rcfg(W), mkt, creator, systemProgram]` (anybody): one step towards the empty account that InitRisk wants at
    `["plrk", mkt, creator]`: Allocate, or then Assign, or nothing if it is ours already. One CPI per call, so a client sends the rent and
    this twice before InitRisk, always the same three instructions: lamports sent there by others, or a call by others, change nothing.
    `mkt` and `creator` are only names here; InitRisk checks who they are. -/
def handlePrepareCfg (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let mkt     ← AccountView.nextCursor rcfg
  let creator ← AccountView.nextCursor mkt
  let sysProg ← AccountView.nextCursor creator
  requireNonDup rcfg; requireNonDup mkt; requireNonDup creator; requireNonDup sysProg
  stepToEmpty sysProg rcfg TAG_CFG (AccountView.keyPtr mkt) (AccountView.keyPtr creator) progId CfgOff.size RErr.badPda

/-- Core Op 0 `InitDex` `[dex(W,S), payer(W,S), mint, vault(W), token program, System program]`, data `[0, 3]`: a closed dex, and its mint may
    have a freeze authority, as USDC has. The dex signs here, the payer signed the outer transaction. -/
@[noinline] def cpiInitDex (percProg dex payer mint vault tokProg sysProg : AccountView) (bump : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 576
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 472
  storeU8 data 0 IxOp.initDex
  storeU8 data 1 3
  writeMeta metas        dex     1 1
  writeMeta (metas + 16) payer   1 1
  writeMeta (metas + 32) mint    0 0
  writeMeta (metas + 48) vault   1 0
  writeMeta (metas + 64) tokProg 0 0
  writeMeta (metas + 80) sysProg 0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  payer
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) vault
  writeAccountInfo (infos + 224) tokProg
  writeAccountInfo (infos + 280) sysProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 6 data 2
  let signersArr ← writePdaSigner4 (buf + 480) TAG_DEX (AccountView.keyPtr percProg) (AccountView.keyPtr mint) bump.toUInt8
  let rc ← sysInvokeSignedC buf infos 6 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Op 26 `MakeDex` `[dex(W), payer(S,W), percProg, mint, vault(W), token program, System program]` (anybody): one step towards the closed dex of
    this Core program and mint, at `["pldx", percProg, mint]`: Allocate, then Assign to Core, then Core's InitDex. Before it somebody sends the
    rent of 80 bytes. Nothing of the result is up to the caller, so it does not matter who calls first. -/
def handleMakeDex (input : Ptr) : SolanaM Unit := do
  let (n, dex, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor dex
  let percProg ← AccountView.nextCursor payer
  let mint     ← AccountView.nextCursor percProg
  let vault    ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vault
  let sysProg  ← AccountView.nextCursor tokProg
  requireNonDup dex; requireNonDup payer; requireNonDup percProg; requireNonDup mint; requireNonDup vault; requireNonDup tokProg
  requireNonDup sysProg
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) RErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch
  let core := AccountView.keyPtr percProg
  let key := AccountView.keyPtr mint
  let bump ← canonBump TAG_DEX core key progId (AccountView.keyPtr dex) RErr.badPda
  checkSystemProg sysProg
  if (← pubkeyEq (AccountView.ownerPtr dex) core) then cpiInitDex percProg dex payer mint vault tokProg sysProg bump
  else if (← AccountView.dataLen dex) == 0 then pdaSystemCpi sysProg dex dex TAG_DEX core key core bump DexOff.size 0 8
  else pdaSystemCpi sysProg dex dex TAG_DEX core key core bump DexOff.size 0 1

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleTrade input
  else if op == 2 then handleCrank input
  else if op == 3 then handleReport input
  else if op == 4 then handleSetDials input
  else if op == 5 then handleLpWithdraw input
  else if op == 6 then handleSyncRec input
  else if op == 7 then handleInitRec input
  else if op == 8 then handlePrepareCfg input
  else if op == 9 then handleFeedCheck input
  else if op == 26 then handleMakeDex input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

/-! ## The decisions about an exit -/

namespace ExitV7

/-- Only reduce-only (bit 0) is admitted. -/
theorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 2 = false ∧ flagsOk 4 = false ∧
    flagsOk 5 = false := by decide

/-- A pure covered exit (no opening part, no uncovered reduction) passes no gate of this program. -/
theorem covered_exit_ungated : gated 0 0 = false := rfl

/-- Every fill with an opening part or an uncovered reduction is gated. -/
theorem open_gated (opening unc : UInt64) (h : opening ≠ 0 ∨ unc ≠ 0) : gated opening unc = true := by
  unfold gated; rcases h with h | h <;> simp [h]

end ExitV7

/-! ## v7b (r8 narrow round): settled equity, pad floor (kept in v8) -/
namespace ExitV7b

/-! ### Nat model of the per-book rule (`bookReq`) and of Core's hand-off requirement on the receiving book -/
def cdivN (a b : Nat) : Nat := (a + b - 1) / b
/-- Core `computeMarginReq` (K:273). -/
def mReqN (w p bps : Nat) : Nat := if w = 0 then 0 else cdivN (cdivN (w * p) 1000000 * bps) 10000
/-- Core `adlDustMargin` (K:269). -/
def dustN (w oi raw : Nat) : Nat := if raw = 0 ∨ raw ≤ oi ∨ w = 0 then 0 else (w - 1) / 2000000 + 1
/-- Core `computeMarginWithAdlFloor` (K:282) with the minMm floor `bookReq` applies. -/
def imN (w oi raw p im minMm : Nat) : Nat := if w = 0 then 0 else max (mReqN w p im + dustN w oi raw) minMm
/-- `bookReq` (RC): IM + buyer fee + pad on `w`. -/
def bookReqN (w oi raw p im minMm fee pad : Nat) : Nat := imN w oi raw p im minMm + mReqN w p fee + mReqN w p pad
/-- Core's hand-off requirement on the receiving book (K:1096-1110): the fee on the handed qty `q` out of free capital, then
    `requirePortfolioIm` on its whole new leg `w`. -/
def handReqN (w q oi raw p im minMm fee : Nat) : Nat := imN w oi raw p im minMm + mReqN q p fee
/-- Core `effQtyCeil` (K:238). -/
def effN (r oi raw : Nat) : Nat := if raw = 0 then 0 else if raw ≤ oi then r else cdivN (r * oi) raw

theorem cdivN_mono {a b d : Nat} (h : a ≤ b) : cdivN a d ≤ cdivN b d := by
  unfold cdivN; exact Nat.div_le_div_right (by omega)

theorem le_mul_cdivN (x d : Nat) (hd : 0 < d) : x ≤ d * cdivN x d := by
  unfold cdivN
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.mod_lt (x + d - 1) hd
  omega

theorem cdivN_add_le (x y d : Nat) (hd : 0 < d) : cdivN (x + y) d ≤ cdivN x d + cdivN y d := by
  have hx := le_mul_cdivN x d hd
  have hy := le_mul_cdivN y d hd
  unfold cdivN
  apply (Nat.div_le_iff_le_mul_add_pred hd).2
  rw [Nat.mul_add]
  unfold cdivN at hx hy
  omega

theorem mReqN_mono {w w' : Nat} (p bps : Nat) (h : w ≤ w') : mReqN w p bps ≤ mReqN w' p bps := by
  unfold mReqN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    simp only [hw, hw', ite_false]
    exact cdivN_mono (Nat.mul_le_mul_right _ (cdivN_mono (Nat.mul_le_mul_right _ h)))

theorem dustN_mono {w w' : Nat} (oi raw : Nat) (h : w ≤ w') : dustN w oi raw ≤ dustN w' oi raw := by
  unfold dustN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    by_cases hc : raw = 0 ∨ raw ≤ oi
    · have h1 : raw = 0 ∨ raw ≤ oi ∨ w = 0 := by rcases hc with hc | hc <;> simp [hc]
      have h2 : raw = 0 ∨ raw ≤ oi ∨ w' = 0 := by rcases hc with hc | hc <;> simp [hc]
      simp only [h1, h2, ite_true]; exact Nat.le_refl 0
    · have h1 : ¬ (raw = 0 ∨ raw ≤ oi ∨ w = 0) := by omega
      have h2 : ¬ (raw = 0 ∨ raw ≤ oi ∨ w' = 0) := by omega
      simp only [h1, h2, ite_false]
      exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

theorem imN_mono {w w' : Nat} (oi raw p im minMm : Nat) (h : w ≤ w') : imN w oi raw p im minMm ≤ imN w' oi raw p im minMm := by
  unfold imN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    simp only [hw, hw', ite_false]
    have := mReqN_mono p im h; have := dustN_mono oi raw h
    omega

theorem effN_mono {r r' : Nat} (oi raw : Nat) (h : r ≤ r') : effN r oi raw ≤ effN r' oi raw := by
  unfold effN
  by_cases h0 : raw = 0
  · simp [h0]
  · by_cases h1 : raw ≤ oi
    · simp [h0, h1, h]
    · simp only [h0, h1, ite_false]; exact cdivN_mono (Nat.mul_le_mul_right _ h)

theorem effN_add_le (a b oi raw : Nat) : effN (a + b) oi raw ≤ effN a oi raw + effN b oi raw := by
  unfold effN
  by_cases h0 : raw = 0
  · simp [h0]
  · by_cases h1 : raw ≤ oi
    · simp [h0, h1]
    · simp only [h0, h1, ite_false]; rw [Nat.add_mul]; exact cdivN_add_le _ _ _ (by omega)

/-- (r8 #1, the core lemma) If a book passes the RC's per-book rule for `w = eff(own raw) + eff(records on its side)` within
    its settled equity `c`, then the hand-off of ANY covered holder on that side (her raw `rH ≤` the side's records, handed qty
    `q ≤ eff(rH)`) meets Core's requirement on the receiving book: IM on its whole new leg `eff(rB + rH)` plus the fee on `q`. -/
theorem handoff_covered (rB rH rc q oi raw p im minMm fee pad c : Nat)
    (hrH : rH ≤ rc) (hq : q ≤ effN rH oi raw)
    (hok : bookReqN (effN rB oi raw + effN rc oi raw) oi raw p im minMm fee pad ≤ c) :
    handReqN (effN (rB + rH) oi raw) q oi raw p im minMm fee ≤ c := by
  unfold bookReqN at hok; unfold handReqN
  have hw : effN (rB + rH) oi raw ≤ effN rB oi raw + effN rc oi raw :=
    Nat.le_trans (effN_add_le rB rH oi raw) (Nat.add_le_add_left (effN_mono oi raw hrH) _)
  have hi := imN_mono oi raw p im minMm hw
  have hq' : q ≤ effN rB oi raw + effN rc oi raw :=
    Nat.le_trans hq (Nat.le_trans (effN_mono oi raw hrH) (Nat.le_add_left _ _))
  have hf := mReqN_mono p fee hq'
  omega

/-- The pad never lowers the requirement (the no-pad rule is weaker). -/
theorem mReqN_zero_bps (w p : Nat) : mReqN w p 0 = 0 := by
  unfold mReqN cdivN; split
  · rfl
  · simp

theorem bookReqN_pad_mono (w oi raw p im minMm fee pad : Nat) :
    bookReqN w oi raw p im minMm fee 0 ≤ bookReqN w oi raw p im minMm fee pad := by
  unfold bookReqN; rw [mReqN_zero_bps]; omega

theorem netOf_toNat (loss pp : UInt64) :
    (if loss > pp then loss - pp else (0 : UInt64)).toNat = loss.toNat - pp.toNat := by
  split
  · next h => rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
  · next h =>
    have : ¬ pp.toNat < loss.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp; omega

/-- (r8 #2) The RC's settled equity is exactly Core's post-settle `capital + lockedMm` on the loss side: `eq − (loss − posPnl)`,
    truncated at 0 (`settleFirewallLoss` burns posPnl, then free capital, then the leg's lockedMm). -/
theorem settledEq_toNat (eq loss pp : UInt64) :
    (settledEq eq loss pp).toNat = eq.toNat - (loss.toNat - pp.toNat) := by
  have hn := netOf_toNat loss pp
  unfold settledEq; dsimp only
  generalize (if loss > pp then loss - pp else (0 : UInt64)) = net at hn ⊢
  split
  · next h => have := UInt64.le_iff_toNat_le.mp h; simp; omega
  · next h =>
    have h' : ¬ eq.toNat ≤ net.toNat := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

/-- (r8 #2) The bad debt the same settle leaves: `(loss − posPnl) − eq`, truncated. -/
theorem settledDebt_toNat (eq loss pp : UInt64) :
    (settledDebt eq loss pp).toNat = (loss.toNat - pp.toNat) - eq.toNat := by
  have hn := netOf_toNat loss pp
  unfold settledDebt; dsimp only
  generalize (if loss > pp then loss - pp else (0 : UInt64)) = net at hn ⊢
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]; omega
  · next h => have : ¬ eq.toNat < net.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); simp; omega

/-- (r8 #2) Settled equity never exceeds the stored equity (a pending gain is not counted), and equity + net loss balances
    stored equity + debt exactly. -/
theorem settledEq_le (eq loss pp : UInt64) : (settledEq eq loss pp).toNat ≤ eq.toNat := by
  rw [settledEq_toNat]; omega
theorem settled_balance (eq loss pp : UInt64) :
    (settledEq eq loss pp).toNat + (loss.toNat - pp.toNat) = eq.toNat + (settledDebt eq loss pp).toNat := by
  rw [settledEq_toNat, settledDebt_toNat]; omega


theorem umin_le_right (x y : UInt64) : (if x < y then x else y) ≤ y := by
  split
  · next h => exact UInt64.le_of_lt h
  · exact UInt64.le_refl _
theorem umin_le_left (x y : UInt64) : (if x < y then x else y) ≤ x := by
  split
  · exact UInt64.le_refl _
  · next h => exact UInt64.not_lt.mp h

/-- (v8b, PROD-016) The stress floor: every admitted σ is in [PAD_MIN, PAD_MAX] = [2000, 5000] bps. -/
theorem padOk_bounds (pad : UInt64) (h : padOk pad = true) : 2000 ≤ pad.toNat ∧ pad.toNat ≤ 5000 := by
  unfold padOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨UInt64.le_iff_toNat_le.mp h1, UInt64.le_iff_toNat_le.mp h2⟩

end ExitV7b

end Companions.RiskController
