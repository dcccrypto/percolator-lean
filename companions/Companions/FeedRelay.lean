/-
  Companions.FeedRelay
    Halt lever + long-tail spot source for Toly's `OracleAdapter` (unmodified): a companion over the rewritten Core (`rw/devnet-core`).
    Spec: docs/feed-relay-spec.md.
    Instructions (1-byte opcode): 0 `InitRelay`, 1 `Push`, 2 `SetHalt`, 3 `Crank`, 4 `InitRoot`, 5 `RegisterSource`, 6 `RetireSource`; accounts and data at each handler.
    8 `SetControl`: the registrar names the RiskController. `Crank` of a user's market with positions takes two accounts more, the pool's config and portfolio.
    7 `SetPush`: the registrar names the PushFeed program and the pusher set whose feeds new relays may read (source type 4, mode 1 only).
    Mode 0: `Push` writes a Custom `FEED` owned by this program, read by Toly's adapter. Mode 1: this program is the market's `oracleAuth` (`Crank`).
    Theorems: spec §Theorems; named rows: spec §Named-row facts.
-/
import LeanSVM
import Percolator.Layout
import Companions.CoreCompat
import Companions.OldOracle
import Companions.PushFeed
import Companions.PoolBook

namespace Companions.FeedRelay

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_FRLY : UInt32 := 0x594C5246
def TAG_FRLY   : UInt32 := 0x796C7266
def EVT_PUSH     : UInt64 := 121
def EVT_HALT     : UInt64 := 122
def EVT_CRANK    : UInt64 := 123
def EVT_HOLD     : UInt64 := 127

namespace RErr
  def progMismatch   : UInt64 := 960
  def halted         : UInt64 := 961
  def notGuardian    : UInt64 := 962
  def badParams      : UInt64 := 963
  def sourceMismatch : UInt64 := 964
  def wideConf       : UInt64 := 965
  def feedMismatch   : UInt64 := 966
  def badPda         : UInt64 := 967
  def cfgMismatch    : UInt64 := 968
  def marketMismatch : UInt64 := 969
  def wrongMode      : UInt64 := 970
  def tooSoon        : UInt64 := 971
  def notActive      : UInt64 := 972
  def badSource      : UInt64 := 973
  -- fix round 3: source identity (relay root)
  def notRegistrar   : UInt64 := 974 -- RegisterSource / RetireSource not signed by the root's registrar
  def badRoot        : UInt64 := 975 -- not THE relay root / root full / duplicate source / bad index / bad source format
  def notRegistered  : UInt64 := 976 -- the cfg's root entry is not this source (account, owner, type, Pyth feed id)
  def sourceRetired  : UInt64 := 977 -- the source's root entry was retired
  def sourceDrift    : UInt64 := 978 -- the source's controller changed since registration (owner, format, Pyth feed id,
                                      --  Chainlink owner/writer, Switchboard authority/feed_hash)
  def notPushFeed    : UInt64 := 979 -- RegisterSource: a Pyth account that is not the push-oracle PDA of its feed id
  def notUpgradeAuth : UInt64 := 980 -- InitRoot not signed by this program's upgrade authority
  def notPinnable    : UInt64 := 981 -- fix round 4: a Chainlink / Switchboard source (launcher v8: only a Pyth push feed can be pinned)
  def userTerms      : UInt64 := 982 -- source type 4 without the user-market terms (`userTermsU`), or a Pyth market that has their marker
  def oiCap          : UInt64 := 983 -- the market's maxOi at the feed's price is over the feed's capUsd
  def noPool         : UInt64 := 984 -- Crank of a user's market in which there are positions: the accounts of its pool are missing or are not its own
end RErr

def MAGIC_FRRT : UInt32 := 0x54525246
def TAG_FRRT   : UInt32 := 0x74727266
def RELAY_VERSION : UInt8 := 3        -- cfg version (2 = identity-pinned source, fix round 3; 3 = Pyth-only, fix round 5: r3-era cfgs are refused)
def EVT_ROOT     : UInt64 := 124
def EVT_REGISTER : UInt64 := 125
def EVT_RETIRE   : UInt64 := 126
def EVT_SETPUSH  : UInt64 := 128
def EVT_WAIT     : UInt64 := 129 -- [129, the feed's limited price, 0, 0, 0]: the mark waits for the closes of a pool at its stop

/-! ### Source type 4: a feed of our PushFeed program, for tokens without a Pyth feed ("user markets") -/
def SRC_PUSH : UInt8 := 4
/-- A market has this `maxMoveBps` if and only if its price comes from PushFeed. Core never changes the number after `CreateMarket`, so the
    RiskController knows from the market alone that an opening order needs the feed (`RiskController.USER_MOVE_BPS`). -/
def USER_MOVE_BPS     : UInt64 := 90
def USER_MIN_IM_BPS   : UInt64 := 2_000
def USER_MIN_MM_BPS   : UInt64 := 1_000
def USER_MIN_STALE    : UInt64 := 1_500
def USER_MAX_STALE    : UInt64 := 9_000
def USER_MAX_FUND_8H  : UInt64 := 5     -- per 10,000 of a position in 8 hours
def USER_MAX_FADE     : UInt64 := 3_600 -- slots
def USER_MAX_MIN_MM   : UInt64 := 1_000 -- collateral atoms ($0.001)
def USER_MAX_LIQ_FEE  : UInt64 := 100   -- bps of the position
def USER_MAX_MM_BPS   : UInt64 := 1_000 -- bps of the position; with `USER_MIN_MM_BPS`: exactly this
def USER_SOURCE_AGE   : UInt64 := 150  -- slots
def USER_CONF_BPS     : UInt64 := 200

/-- The only market terms that a PushFeed relay accepts. -/
def userTermsU (mv im mm ms fundingCfg : UInt64) : Bool :=
  mv == USER_MOVE_BPS && im >= USER_MIN_IM_BPS && mm >= USER_MIN_MM_BPS && ms >= USER_MIN_STALE && ms <= USER_MAX_STALE &&
  ((fundingCfg >>> 32) &&& 0xFFFF) <= USER_MAX_FUND_8H

/-- The relay's own numbers with a PushFeed source: a market only, its price unsmoothed (the feed limits the move itself), fixed age and
    confidence, at most twice the usual funding strength. -/
def userRelayU (mode : UInt8) (alphaBps maxDevBps maxSourceAge maxConfBps multBps : UInt64) : Bool :=
  mode == 1 && alphaBps == 0 && maxDevBps == 0 && maxSourceAge == USER_SOURCE_AGE && maxConfBps == USER_CONF_BPS && multBps <= 20_000

theorem userTermsU_iff (mv im mm ms f : UInt64) : userTermsU mv im mm ms f = true ↔
    mv = 90 ∧ 2000 ≤ im.toNat ∧ 1000 ≤ mm.toNat ∧ 1500 ≤ ms.toNat ∧ ms.toNat ≤ 9000 ∧ ((f >>> 32) &&& 0xFFFF).toNat ≤ 5 := by
  simp only [userTermsU, USER_MOVE_BPS, USER_MIN_IM_BPS, USER_MIN_MM_BPS, USER_MIN_STALE, USER_MAX_STALE, USER_MAX_FUND_8H, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, and_assoc]
  exact Iff.rfl

-- Relay root (`["frrt"]` PDA, one per program): a 192 B header and `ROOT_MAX` entries of 176 B.
namespace RootOff
  def size        : UInt64 := 10_048 -- 192 + 56 * 176 (≤ 10 KiB: one system CPI may create it)
  def magic       : UInt64 := 0   -- u32 "FRRT"
  def version     : UInt64 := 4   -- u8 (1)
  def bump        : UInt64 := 5   -- u8 (canonical bump of ["frrt"])
  def count       : UInt64 := 8   -- u64 (entries in use)
  def registrar   : UInt64 := 16  -- Pubkey (registrar: registers / retires sources; production: protocol Squads vault)
  def pythPushProg : UInt64 := 48 -- Pubkey (Pyth push-oracle program; zero = no Pyth source can be registered)
  def ownerPyth   : UInt64 := 80  -- Pubkey (owner program of a Pyth source: the Pyth receiver; zero = Pyth off)
  def ownerChainlink : UInt64 := 112 -- Pubkey (never read for Chainlink: that type is refused)
  def pushProg  : UInt64 := 112   -- Pubkey (our PushFeed program; zero = no source type 4). `InitRoot` or `SetPush` writes it
  def ownerSwitchboard : UInt64 := 144 -- Pubkey (never read for Switchboard: that type is refused)
  def pushSet   : UInt64 := 144   -- Pubkey (the pusher set whose feeds a new relay may read)
  def entries     : UInt64 := 192
  def control     : UInt64 := 9872 -- Pubkey (our RiskController: the owner of the pools that `Crank` looks at), behind the last entry
end RootOff
def ROOT_MAX  : UInt64 := 55
/-- Rent-exempt minimum of the root: `(128 + size) · 3480 · 2` lamports (Rent::default). -/
def ROOT_RENT : UInt64 := 70_824_960

-- One registered source (same layout and meaning as `Launcher.EntOff`, launcher v8; checked by ci/check-identity-rule).
namespace EntOff
  def size        : UInt64 := 176
  def feedAccount : UInt64 := 0   -- Pubkey (the exact source account)
  def feedOwner   : UInt64 := 32  -- Pubkey (its owner program at registration = the root's owner for its type)
  def feedId      : UInt64 := 64  -- [u8;32] (Pyth feed id; zero otherwise)
  def ctl1        : UInt64 := 96  -- Pubkey (Chainlink owner / Switchboard authority; zero for Pyth)
  def ctl2        : UInt64 := 128 -- [u8;32] (Chainlink writer / Switchboard feed_hash; zero for Pyth)
  def feedType    : UInt64 := 160 -- u8 (OracleAdapter enum: 1 Pyth V2, 2 Chainlink, 3 Switchboard)
  def status      : UInt64 := 161 -- u8 (1 = live, 2 = retired; retired is final)
  def shard       : UInt64 := 162 -- u16 (Pyth push-oracle shard)
  def regSlot     : UInt64 := 168 -- u64
end EntOff

def CL_OWNER     : UInt64 := 10
def CL_WRITER    : UInt64 := 74
def SB_AUTHORITY : UInt64 := 2056
def SB_FEEDHASH  : UInt64 := 2120

/-! ### Exact byte offsets: `RelayCfg` (352 B) and the `InitRelay` instruction data -/

namespace CfgOff
  def size          : UInt64 := 352
  def magic         : UInt64 := 0   -- u32 "FRLY"
  def version       : UInt64 := 4   -- u8 (`RELAY_VERSION`)
  def sourceType    : UInt64 := 5   -- u8 (1 Pyth V2, 4 PushFeed)
  def mode          : UInt64 := 6   -- u8 (0 = FEED publisher, 1 = oracleAuth/Crank)
  def halt          : UInt64 := 7   -- u8 (written by SetHalt)
  def percProg      : UInt64 := 8   -- Pubkey (info; mode 1: checked on every Crank)
  def feed          : UInt64 := 40  -- Pubkey (mode 0: the FEED this program owns and writes)
  def dex           : UInt64 := 40  -- Pubkey (mode 1: the market's dex, for which `InitRelay` looked at its terms; zero in a relay from before)
  def sourceAccount : UInt64 := 72
  def sourceOwner   : UInt64 := 104
  def sourceFeedId  : UInt64 := 136 -- [u8;32] (Pyth feed id; PushFeed: the pusher set)
  def guardian      : UInt64 := 168 -- Pubkey (Squads vault PDA in production)
  def maxSourceAge  : UInt64 := 200 -- u64 (Pyth: seconds; Switchboard: slots)
  def maxConfBps    : UInt64 := 208 -- u64
  def lastPushSlot  : UInt64 := 216 -- u64 (mode 0)
  def pushCount     : UInt64 := 224 -- u64 (mode 0)
  def paceSlot      : UInt64 := 216 -- u64 (mode 1, source type 4: the slot of the crank that paid last, `paidNow`)
  def paceLeft      : UInt64 := 224 -- u64 (mode 1, source type 4: what was left of the payments then, `restU`)
  def market        : UInt64 := 232 -- Pubkey (mode 1)
  def marketId      : UInt64 := 264 -- u64 (mode 1: binds this Core market instance)
  def pdaBump       : UInt64 := 272 -- u8  (mode 1: bump of PDA ["frly", cfg])
  def hadPool       : UInt64 := 273 -- u8  (mode 1, source type 4: 1 = the market has had positions, so its pool has a loss book)
  def paceAgg       : UInt64 := 276 -- u32 (mode 1, source type 4: which agreement was paid last, the low 32 bits of the feed's `aggCount`)
  def ewmaAlphaBps  : UInt64 := 280 -- u64 (mode 1: Toly's `ewmaBlendU64` weight; 0 = pass-through)
  def ewmaMaxDevBps : UInt64 := 288 -- u64 (mode 1)
  def ewmaPrice     : UInt64 := 296 -- u64 (mode 1: current smoothed source price)
  def multBps       : UInt64 := 304
  def minFundDt     : UInt64 := 312 -- u64 (mode 1: min slots between price-unchanged cranks)
  def crankCount    : UInt64 := 320 -- u64
  def cumFundK      : UInt64 := 328 -- u64 (total funding sent, K units; before percolator-lean#406's relay fix: price units)
  def fundCarry     : UInt64 := 336
  def carrySign     : UInt64 := 344
  def rootIdx       : UInt64 := 346 -- u8 (v2: index of the source's entry in the relay root)
  def ewmaTag       : UInt64 := 348 -- u32 (low 32 bits of `slot + 1` of the slot whose crank last blended the EWMA; 0 = none)
end CfgOff

-- `InitRelay` instruction data (96 B; v2 adds `rootIdx`).
namespace InitIx
  def size          : UInt64 := 96
  def sourceType    : UInt64 := 1
  def mode          : UInt64 := 2
  def pdaBump       : UInt64 := 3
  def maxSourceAge  : UInt64 := 8
  def maxConfBps    : UInt64 := 16
  def feedId        : UInt64 := 24  -- 32 B
  def ewmaAlphaBps  : UInt64 := 56
  def ewmaMaxDevBps : UInt64 := 64
  def multBps       : UInt64 := 72
  def minFundDt     : UInt64 := 80
  def rootIdx       : UInt64 := 88  -- u8 (v2)
end InitIx

theorem relay_layout_sizes_valid :
    CfgOff.cumFundK + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.fundCarry = CfgOff.cumFundK + 8 ∧ CfgOff.carrySign = CfgOff.fundCarry + 8 ∧
    CfgOff.carrySign + 1 ≤ CfgOff.rootIdx ∧ CfgOff.rootIdx + 1 ≤ CfgOff.size ∧
    CfgOff.pdaBump + 1 ≤ CfgOff.ewmaAlphaBps ∧
    CfgOff.marketId + 8 ≤ CfgOff.pdaBump ∧
    InitIx.minFundDt + 8 = InitIx.rootIdx ∧ InitIx.rootIdx + 1 ≤ InitIx.size ∧ ROOT_MAX ≤ 255 ∧
    RootOff.entries + ROOT_MAX * EntOff.size = RootOff.control ∧ RootOff.control + 32 ≤ RootOff.size ∧ RootOff.size ≤ 10_240 ∧
    RootOff.ownerSwitchboard + 32 ≤ RootOff.entries ∧ EntOff.regSlot + 8 = EntOff.size ∧
    ROOT_RENT = (128 + RootOff.size) * 6960 ∧
    InitIx.feedId + 32 ≤ InitIx.ewmaAlphaBps := by
  decide

/-! ### Pure model of the halt gate -/

structure RelayModel where
  halt  : Bool
  price : Nat
  conf  : Nat
  slot  : Nat

inductive RelayOp where
  | push (p c s : Nat)
  | setHalt (h : Bool)

def step (m : RelayModel) : RelayOp → RelayModel
  | .push p c s => if m.halt then m else { m with price := p, conf := c, slot := s }
  | .setHalt h  => { m with halt := h }

def run (m : RelayModel) (ops : List RelayOp) : RelayModel := ops.foldl step m

/-- **PH1 (`push_halted_noop`)**: the statement is the signature below. -/
theorem push_halted_noop (m : RelayModel) (p c s : Nat) (h : m.halt = true) :
    step m (.push p c s) = m := by
  simp [step, h]

/-- **PH2 (`push_writes_source`)**: the statement is the signature below. -/
theorem push_writes_source (m : RelayModel) (p c s : Nat) (h : m.halt = false) :
    (step m (.push p c s)).price = p ∧ (step m (.push p c s)).conf = c ∧
    (step m (.push p c s)).slot = s := by
  simp [step, h]

/-- **PH3/PH4 (`setHalt_preserves_feed`)**: the statement is the signature below. -/
theorem setHalt_preserves_feed (m : RelayModel) (b : Bool) :
    (step m (.setHalt b)).price = m.price ∧ (step m (.setHalt b)).conf = m.conf ∧
    (step m (.setHalt b)).slot = m.slot ∧ (step m (.setHalt b)).halt = b := by
  simp [step]

/-- `pushes_halted_noop`: the statement is the signature below. -/
theorem pushes_halted_noop (m : RelayModel) (ops : List RelayOp)
    (hp : ∀ o ∈ ops, ∃ p c s, o = RelayOp.push p c s) (h : m.halt = true) :
    run m ops = m := by
  induction ops generalizing m with
  | nil => rfl
  | cons o tl ih =>
    obtain ⟨p, c, s, rfl⟩ := hp o (List.mem_cons_self ..)
    have h1 : step m (.push p c s) = m := push_halted_noop m p c s h
    unfold run at ih ⊢
    simp only [List.foldl_cons, h1]
    exact ih m (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) h

/-- **PROV (`price_provenance`)**: the statement is the signature below. -/
theorem price_provenance (m : RelayModel) (ops : List RelayOp) :
    (run m ops).price = m.price ∨ ∃ p c s, RelayOp.push p c s ∈ ops ∧ (run m ops).price = p := by
  induction ops generalizing m with
  | nil => left; rfl
  | cons o tl ih =>
    have key : (run (step m o) tl).price = (step m o).price ∨
        ∃ p c s, RelayOp.push p c s ∈ tl ∧ (run (step m o) tl).price = p := ih (step m o)
    have hrun : run m (o :: tl) = run (step m o) tl := rfl
    rw [hrun]
    rcases key with k | ⟨p, c, s, hm, hp⟩
    · cases o with
      | push p c s =>
        by_cases hh : m.halt = true
        · left; rw [k]; simp [step, hh]
        · right
          refine ⟨p, c, s, List.mem_cons_self .., ?_⟩
          rw [k]; simp [step, hh]
      | setHalt b => left; rw [k]; simp [step]
    · right; exact ⟨p, c, s, List.mem_cons_of_mem _ hm, hp⟩


/-! ### Pure funding model (mode 1) -/

def SLOTS_8H_NAT : Nat := 72_000
def POS_SCALE_NAT : Nat := 1_000_000
def K_SCALE_NAT : Nat := 10_000 -- Core counts funding in K units: 1/10,000 of a price unit
def coreMaxFundDelta (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
  else oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT)

def coreFundCap (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  min (coreMaxFundDelta oldP maxFundE6 dt remBudget) (remBudget * K_SCALE_NAT)

def relayRate (premPos : Bool) (premAbs dead mult base cap : Nat) : Bool × Nat :=
  let mag := (premAbs - dead) * mult / 10_000
  if premPos then (true, min (mag + base) cap)
  else if base ≥ mag then (true, min (base - mag) cap)
  else (false, min (mag - base) cap)

def relayFund (empty off : Bool) (oldP rate dt capCore : Nat) : Nat :=
  if empty ∨ off ∨ rate = 0 then 0
  else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT)) capCore

/-- **F4 (`relay_rate_bounded`)**: the statement is the signature below. -/
theorem relay_rate_bounded (premPos : Bool) (premAbs dead mult base cap : Nat) :
    (relayRate premPos premAbs dead mult base cap).2 ≤ cap := by
  unfold relayRate
  dsimp only
  split
  · exact Nat.min_le_right _ _
  · split
    · exact Nat.min_le_right _ _
    · exact Nat.min_le_right _ _

/-- **F1 (`relay_fund_le_cap`)**: the statement is the signature below. -/
theorem relay_fund_le_cap (empty off : Bool) (oldP rate dt capCore : Nat) :
    relayFund empty off oldP rate dt capCore ≤ capCore := by
  unfold relayFund
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-- **F3 (`relay_fund_zero_when_empty`)**: the statement is the signature below. -/
theorem relay_fund_zero_when_empty (off : Bool) (oldP rate dt capCore : Nat) :
    relayFund true off oldP rate dt capCore = 0 := by
  simp [relayFund]

theorem relay_fund_zero_when_off (empty : Bool) (oldP rate dt capCore : Nat) :
    relayFund empty true oldP rate dt capCore = 0 := by
  simp [relayFund]

theorem relay_fund_zero_when_rate_zero (empty off : Bool) (oldP dt capCore : Nat) :
    relayFund empty off oldP 0 dt capCore = 0 := by
  simp [relayFund]

/-- **F2a (`relay_sign_pos`)**: the statement is the signature below. -/
theorem relay_sign_pos (premAbs dead mult base cap : Nat) :
    (relayRate true premAbs dead mult base cap).1 = true := by
  simp [relayRate]

/-- **F2b (`relay_sign_neg`)**: the statement is the signature below. -/
theorem relay_sign_neg (premAbs dead mult base cap : Nat)
    (h : base < (premAbs - dead) * mult / 10_000) :
    (relayRate false premAbs dead mult base cap).1 = false := by
  unfold relayRate
  dsimp only
  have : ¬ (base ≥ (premAbs - dead) * mult / 10_000) := by omega
  simp [this]

/-- **F5a (`relay_rate_mono`)**: the statement is the signature below. -/
theorem relay_rate_mono (a1 a2 dead mult base cap : Nat) (h : a1 ≤ a2) :
    (relayRate true a1 dead mult base cap).2 ≤ (relayRate true a2 dead mult base cap).2 := by
  simp only [relayRate, ↓reduceIte]
  have h1 : (a1 - dead) * mult / 10_000 ≤ (a2 - dead) * mult / 10_000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right mult (Nat.sub_le_sub_right h dead))
  omega

/-- **F5b (`relay_fund_mono`)**: the statement is the signature below. -/
theorem relay_fund_mono (empty off : Bool) (oldP r1 r2 dt capCore : Nat) (h : r1 ≤ r2) :
    relayFund empty off oldP r1 dt capCore ≤ relayFund empty off oldP r2 dt capCore := by
  unfold relayFund
  by_cases h1 : empty = true ∨ off = true ∨ r1 = 0
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  · have h2 : ¬ (empty = true ∨ off = true ∨ r2 = 0) := by
      intro hh; apply h1; rcases hh with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (by omega))
    simp only [h1, h2, ↓reduceIte]
    have hd : oldP * (r1 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT) ≤
        oldP * (r2 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left oldP (Nat.mul_le_mul_right _ h))
    omega

/-- **F1' (`relay_fund_core_cap_not_binding`)**: the statement is the signature below. -/
theorem relay_fund_core_cap_not_binding (oldP maxFundE6 rate dt remBudget : Nat)
    (hr : rate ≤ maxFundE6) (hne : rate ≠ 0) :
    relayFund false false oldP rate dt (coreFundCap oldP maxFundE6 dt remBudget) =
    if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
    else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT)) (remBudget * K_SCALE_NAT) := by
  unfold relayFund coreFundCap coreMaxFundDelta
  have hrate : ¬ (false = true ∨ false = true ∨ rate = 0) := by simp [hne]
  simp only [hrate, ↓reduceIte]
  by_cases hz : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0
  · simp only [hz, ↓reduceIte]
    have : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 := hz
    rcases this with a | a
    · simp [a]
    · simp [a]
  · simp only [hz, ↓reduceIte]
    have hraw : oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT) ≤
        oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left oldP (Nat.mul_le_mul_right _ hr))
    omega

/-! ### Funding carry, crank gate and premium average -/

def FUND_DEN_NAT : Nat := POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT

theorem fund_den_eq : FUND_DEN_NAT = 7_200_000 := by decide

def sgnAmt (longsPay : Bool) (x : Nat) : Int := if longsPay then (x : Int) else -(x : Int)

def netOwed (cd : Bool) (c : Nat) (ad : Bool) (a : Nat) : Bool × Nat :=
  if cd = ad then (ad, c + a) else if a ≤ c then (cd, c - a) else (ad, a - c)

/-- **N1 (`netOwed_exact`)**: the statement is the signature below. -/
theorem netOwed_exact (cd ad : Bool) (c a : Nat) :
    sgnAmt (netOwed cd c ad a).1 (netOwed cd c ad a).2 = sgnAmt cd c + sgnAmt ad a := by
  unfold netOwed sgnAmt
  by_cases h : a ≤ c <;> cases cd <;> cases ad <;> simp [h] <;> omega

def fundStep (o capCore bound : Nat) : Nat × Nat :=
  let p := min (o / FUND_DEN_NAT) capCore
  let rest := o - p * FUND_DEN_NAT
  (p, if rest / FUND_DEN_NAT ≤ bound then rest else bound * FUND_DEN_NAT + rest % FUND_DEN_NAT)

/-- **K1 (`fundStep_le_cap`)**: the statement is the signature below. -/
theorem fundStep_le_cap (o capCore bound : Nat) : (fundStep o capCore bound).1 ≤ capCore := by
  simp only [fundStep]; exact Nat.min_le_right _ _

/-- **K2 (`fundStep_carry_lt`)**: the statement is the signature below. -/
theorem fundStep_carry_lt (o capCore bound : Nat) :
    (fundStep o capCore bound).2 < (bound + 1) * FUND_DEN_NAT := by
  simp only [fundStep]; rw [fund_den_eq]; split <;> omega

/-- **K3 (`fundStep_exact_residual`)**: the statement is the signature below. -/
theorem fundStep_exact_residual (o capCore bound : Nat) :
    (fundStep o capCore bound).1 * FUND_DEN_NAT + (fundStep o capCore bound).2 +
      ((o - (fundStep o capCore bound).1 * FUND_DEN_NAT) / FUND_DEN_NAT - bound) * FUND_DEN_NAT = o := by
  simp only [fundStep]; rw [fund_den_eq]
  have hp : min (o / 7200000) capCore ≤ o / 7200000 := Nat.min_le_left _ _
  generalize min (o / 7200000) capCore = p at *
  split <;> omega

/-- **K4 (`fundStep_binding_cap_carries`)**: the statement is the signature below. -/
theorem fundStep_binding_cap_carries (o capCore bound : Nat) (hb : capCore < o / FUND_DEN_NAT)
    (hk : (o - capCore * FUND_DEN_NAT) / FUND_DEN_NAT ≤ bound) :
    (fundStep o capCore bound).1 = capCore ∧
    (fundStep o capCore bound).1 * FUND_DEN_NAT + (fundStep o capCore bound).2 = o := by
  have hm : min (o / FUND_DEN_NAT) capCore = capCore := Nat.min_eq_right (Nat.le_of_lt hb)
  simp only [fundStep, hm, hk, ↓reduceIte]; rw [fund_den_eq] at *
  refine ⟨by simp, ?_⟩; omega

/-- **K5 (`fundStep_cap_slack`)**: the statement is the signature below. -/
theorem fundStep_cap_slack (o capCore bound : Nat) (h : o / FUND_DEN_NAT ≤ capCore) :
    (fundStep o capCore bound).1 = o / FUND_DEN_NAT ∧ (fundStep o capCore bound).2 = o % FUND_DEN_NAT := by
  have hm : min (o / FUND_DEN_NAT) capCore = o / FUND_DEN_NAT := Nat.min_eq_left h
  simp only [fundStep, hm]; rw [fund_den_eq] at *
  have h1 : (o - o / 7200000 * 7200000) / 7200000 = 0 := by omega
  simp only [h1, Nat.zero_le, ↓reduceIte]
  refine ⟨by simp, ?_⟩; omega

/-- **K6 (`fundStep_whole_nonincreasing`)**: the statement is the signature below. -/
theorem fundStep_whole_nonincreasing (o c capCore bound : Nat)
    (hn : o / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ capCore) :
    (fundStep o capCore bound).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  simp only [fundStep]; rw [fund_den_eq] at *
  have hp1 : min (o / 7200000) capCore ≤ o / 7200000 := Nat.min_le_left _ _
  have hp2 : o / 7200000 - c / 7200000 ≤ min (o / 7200000) capCore := by omega
  generalize min (o / 7200000) capCore = p at *
  split <;> omega

def fundRun (c : Nat) : List Nat → Nat × Nat
  | [] => (0, c)
  | a :: tl => ((c + a) / FUND_DEN_NAT + (fundRun ((c + a) % FUND_DEN_NAT) tl).1, (fundRun ((c + a) % FUND_DEN_NAT) tl).2)

/-- **K7 (`fundRun_total`)**: the statement is the signature below. -/
theorem fundRun_total (l : List Nat) : ∀ c : Nat, c < FUND_DEN_NAT →
    fundRun c l = ((c + l.sum) / FUND_DEN_NAT, (c + l.sum) % FUND_DEN_NAT) := by
  induction l with
  | nil => intro c hc; rw [fund_den_eq] at *; simp [fundRun]; omega
  | cons a tl ih =>
    intro c hc
    have h1 : (c + a) % FUND_DEN_NAT < FUND_DEN_NAT := by rw [fund_den_eq]; omega
    simp only [fundRun, ih _ h1, List.sum_cons]
    rw [fund_den_eq]; ext <;> simp <;> omega

/-- **K8 (`fundRun_frequency_independent`)**: the statement is the signature below. -/
theorem fundRun_frequency_independent (l : List Nat) (c : Nat) (hc : c < FUND_DEN_NAT) :
    (fundRun c l).1 = (fundRun c [l.sum]).1 := by
  rw [fundRun_total l c hc, fundRun_total [l.sum] c hc]; simp

def dropOf (o capCore bound : Nat) : Nat := (o - (fundStep o capCore bound).1 * FUND_DEN_NAT) / FUND_DEN_NAT - bound

/-- **K3' (`fundStep_conserve`)**: the statement is the signature below. -/
theorem fundStep_conserve (o k bound : Nat) :
    (fundStep o k bound).1 * FUND_DEN_NAT + (fundStep o k bound).2 + dropOf o k bound * FUND_DEN_NAT = o :=
  fundStep_exact_residual o k bound

/-- **K2' (`fundStep_carry_whole_le`)**: the statement is the signature below. -/
theorem fundStep_carry_whole_le (o k bound : Nat) : (fundStep o k bound).2 / FUND_DEN_NAT ≤ bound := by
  have h := fundStep_carry_lt o k bound
  rw [fund_den_eq] at *; omega

/-- **K6' (`fundStep_gated`)**: the statement is the signature below. -/
theorem fundStep_gated (c a k bound : Nat) (hn : (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k)
    (hb : c / FUND_DEN_NAT ≤ bound) :
    dropOf (c + a) k bound = 0 ∧ (fundStep (c + a) k bound).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  simp only [dropOf, fundStep]; rw [fund_den_eq] at *
  have hp1 : min ((c + a) / 7200000) k ≤ (c + a) / 7200000 := Nat.min_le_left _ _
  have hp2 : (c + a) / 7200000 - c / 7200000 ≤ min ((c + a) / 7200000) k := by omega
  generalize min ((c + a) / 7200000) k = p at *
  constructor
  · omega
  · split <;> omega

/-- **K14 (`drop_needs_exempt`)**: the statement is the signature below. -/
theorem drop_needs_exempt (c a k bound : Nat) (hb : c / FUND_DEN_NAT ≤ bound) (hd : 0 < dropOf (c + a) k bound) :
    ¬ ((c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k) := fun hn => by
  have := (fundStep_gated c a k bound hn hb).1; omega

/-- **K14' (`drop_needs_exempt_or_shrunk`)**: the statement is the signature below. -/
theorem drop_needs_exempt_or_shrunk (c a k bound : Nat) (hd : 0 < dropOf (c + a) k bound) :
    ¬ ((c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k) ∨ bound < c / FUND_DEN_NAT := by
  by_cases hb : c / FUND_DEN_NAT ≤ bound
  · left; exact drop_needs_exempt c a k bound hb hd
  · right; omega

def HOLD_UNITS_NAT : Nat := 256

def gateExempt (dt holdDt pCap remBudget capHold : Nat) (trackLim fits : Bool) : Bool :=
  decide (holdDt ≤ dt) || decide (remBudget = 0) || decide (remBudget < pCap) || decide (capHold = 0) ||
  trackLim || !fits || decide (HOLD_UNITS_NAT ≤ pCap)

def gatedRun (bound c : Nat) : List (Nat × Nat × Bool) → Option (Nat × Nat × Nat)
  | [] => some (0, c, 0)
  | (a, k, ex) :: tl =>
    if ex = true ∨ (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k then
      match gatedRun bound (fundStep (c + a) k bound).2 tl with
      | some r => some ((fundStep (c + a) k bound).1 + r.1, r.2.1, dropOf (c + a) k bound + r.2.2)
      | none => none
    else none

/-- **K9a (`gatedRun_conserve`)**: the statement is the signature below. -/
theorem gatedRun_conserve (bound : Nat) (l : List (Nat × Nat × Bool)) : ∀ c P r D : Nat,
    gatedRun bound c l = some (P, r, D) → P * FUND_DEN_NAT + r + D * FUND_DEN_NAT = c + (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    intro c P r D h; simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons x tl ih =>
    obtain ⟨a, k, ex⟩ := x
    intro c P r D h
    unfold gatedRun at h
    split at h
    · split at h
      · rename_i r' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨r1, r2, r3⟩ := r'
        have h1 := ih _ r1 r2 r3 hr
        have h2 := fundStep_conserve (c + a) k bound
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.map_cons, List.sum_cons, Nat.add_mul] at h1 h2 ⊢
        omega
      · simp at h
    · simp at h

/-- **K9b (`gatedRun_gated_no_drop`)**: the statement is the signature below. -/
theorem gatedRun_gated_no_drop (bound : Nat) (l : List (Nat × Nat × Bool)) : ∀ c P r D : Nat,
    (∀ x ∈ l, x.2.2 = false) → c / FUND_DEN_NAT ≤ bound → gatedRun bound c l = some (P, r, D) →
    D = 0 ∧ r / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  induction l with
  | nil =>
    intro c P r D _ _ h; simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons x tl ih =>
    obtain ⟨a, k, ex⟩ := x
    intro c P r D hex hb h
    have hx : ex = false := hex (a, k, ex) (List.mem_cons_self ..)
    unfold gatedRun at h
    split at h
    · rename_i hg
      have hn : (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k := by
        rcases hg with h' | h'
        · rw [hx] at h'; exact absurd h' (by decide)
        · exact h'
      have hs := fundStep_gated c a k bound hn hb
      split at h
      · rename_i r' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨r1, r2, r3⟩ := r'
        have hi := ih _ r1 r2 r3 (fun y hy => hex y (List.mem_cons_of_mem _ hy)) (Nat.le_trans hs.2 hb) hr
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [hs.1, hi.1], Nat.le_trans hi.2 hs.2⟩
      · simp at h
    · simp at h

/-- **K9c (`gatedRun_gated_pays`)**: the statement is the signature below. -/
theorem gatedRun_gated_pays (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat)
    (hex : ∀ x ∈ l, x.2.2 = false) (hb : c / FUND_DEN_NAT ≤ bound) (h : gatedRun bound c l = some (P, r, D)) :
    D = 0 ∧ P + r / FUND_DEN_NAT = (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ∧
      (c + (l.map Prod.fst).sum) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ P := by
  have h1 := gatedRun_conserve bound l c P r D h
  obtain ⟨hD, hr⟩ := gatedRun_gated_no_drop bound l c P r D hex hb h
  subst hD
  rw [fund_den_eq] at *
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- **K9 (`gatedRun_total`)**: the statement is the signature below. -/
theorem gatedRun_total (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat) (hc : c < FUND_DEN_NAT)
    (hex : ∀ x ∈ l, x.2.2 = false) (h : gatedRun bound c l = some (P, r, D)) :
    P = (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ∧ r = (c + (l.map Prod.fst).sum) % FUND_DEN_NAT ∧ D = 0 := by
  have hb : c / FUND_DEN_NAT ≤ bound := by rw [fund_den_eq] at *; omega
  have h1 := gatedRun_conserve bound l c P r D h
  obtain ⟨hD, hr⟩ := gatedRun_gated_no_drop bound l c P r D hex hb h
  subst hD
  rw [fund_den_eq] at *
  refine ⟨?_, ?_, rfl⟩ <;> omega

/-- **K9d (`gatedRun_drop_bound`)**: the statement is the signature below. -/
theorem gatedRun_drop_bound (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat) (hb : c / FUND_DEN_NAT ≤ bound)
    (h : gatedRun bound c l = some (P, r, D)) :
    r / FUND_DEN_NAT ≤ bound ∧ (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ≤ P + bound + D := by
  have h1 := gatedRun_conserve bound l c P r D h
  have hr : r / FUND_DEN_NAT ≤ bound := by
    cases l with
    | nil => simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _⟩ := h; exact hb
    | cons x tl =>
      have key : ∀ (l : List (Nat × Nat × Bool)) (c P r D : Nat), l ≠ [] → gatedRun bound c l = some (P, r, D) →
          r / FUND_DEN_NAT ≤ bound := by
        intro l
        induction l with
        | nil => intro _ _ _ _ hne; exact absurd rfl hne
        | cons y tl' ih =>
          obtain ⟨a, k, ex⟩ := y
          intro c P r D _ h
          unfold gatedRun at h
          split at h
          · split at h
            · rename_i r' hr'
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨r1, r2, r3⟩ := r'
              obtain ⟨_, rfl, _⟩ := h
              cases tl' with
              | nil => simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at hr'; obtain ⟨_, rfl, _⟩ := hr'
                       exact fundStep_carry_whole_le _ _ _
              | cons z tl'' => exact ih _ r1 r2 r3 (by simp) hr'
            · simp at h
          · simp at h
      exact key (x :: tl) c P r D (by simp) h
  refine ⟨hr, ?_⟩
  rw [fund_den_eq] at *; omega

def cappedRun (c : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, c)
  | (a, k) :: tl =>
    let p := min ((c + a) / FUND_DEN_NAT) k
    ((p + (cappedRun (c + a - p * FUND_DEN_NAT) tl).1), (cappedRun (c + a - p * FUND_DEN_NAT) tl).2)

/-- **K10 (`cappedRun_conserve`)**: the statement is the signature below. -/
theorem cappedRun_conserve (l : List (Nat × Nat)) : ∀ c : Nat,
    (cappedRun c l).1 * FUND_DEN_NAT + (cappedRun c l).2 = c + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro c; simp [cappedRun]
  | cons x tl ih =>
    obtain ⟨a, k⟩ := x
    intro c
    simp only [cappedRun, List.map_cons, List.sum_cons]
    have := ih (c + a - min ((c + a) / FUND_DEN_NAT) k * FUND_DEN_NAT)
    have hp : min ((c + a) / FUND_DEN_NAT) k ≤ (c + a) / FUND_DEN_NAT := Nat.min_le_left _ _
    have hq : min ((c + a) / FUND_DEN_NAT) k * FUND_DEN_NAT ≤ c + a :=
      Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.div_mul_le_self _ _)
    generalize min ((c + a) / FUND_DEN_NAT) k = p at *
    rw [Nat.add_mul]; generalize p * FUND_DEN_NAT = q at *; omega

/-- **K11 (`carry_split_eq`)**: the statement is the signature below. -/
theorem carry_split_eq (a c : Nat) (hc : c < FUND_DEN_NAT) :
    a / FUND_DEN_NAT + (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) = (c + a) / FUND_DEN_NAT ∧
    c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) - (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) * FUND_DEN_NAT
      = (c + a) % FUND_DEN_NAT := by
  rw [fund_den_eq] at *; split <;> constructor <;> omega

/-- **K12 (`pair_sub_eq`)**: the statement is the signature below. -/
theorem pair_sub_eq (hW hF lW lF : Nat) (hh : hF < FUND_DEN_NAT) (hl : lF < FUND_DEN_NAT)
    (hge : lW * FUND_DEN_NAT + lF ≤ hW * FUND_DEN_NAT + hF) :
    (if lF ≤ hF then (hW - lW) * FUND_DEN_NAT + (hF - lF) else (hW - lW - 1) * FUND_DEN_NAT + (hF + FUND_DEN_NAT - lF))
      = (hW * FUND_DEN_NAT + hF) - (lW * FUND_DEN_NAT + lF) := by
  rw [fund_den_eq] at *; split
  · rw [Nat.sub_mul]; omega
  · rw [Nat.sub_mul, Nat.sub_mul]; omega

/-- **K13 (`carry_exceeds_core_cap_by_one`)**: the statement is the signature below. -/
theorem carry_exceeds_core_cap_by_one (owed a b : Nat) (ho : owed < FUND_DEN_NAT) (hab : a ≤ b) :
    (owed + a) / FUND_DEN_NAT ≤ b / FUND_DEN_NAT + 1 := by
  rw [fund_den_eq] at *; omega


def growOf (c a k : Nat) : Nat := (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k

theorem fundStep_keep_drop_le (c a k b : Nat) :
    dropOf (c + a) k b + (fundStep (c + a) k b).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT + growOf c a k := by
  simp only [dropOf, fundStep, growOf]; rw [fund_den_eq]
  have hp : min ((c + a) / 7200000) k ≤ (c + a) / 7200000 := Nat.min_le_left _ _
  have hq : min ((c + a) / 7200000) k ≤ k := Nat.min_le_right _ _
  have hm : min ((c + a) / 7200000) k = (c + a) / 7200000 ∨ min ((c + a) / 7200000) k = k := by
    simp only [Nat.min_def]; split <;> simp
  generalize min ((c + a) / 7200000) k = p at *
  split <;> omega

def fundRunB (c : Nat) : List (Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => (0, c, 0, 0)
  | (a, k, b) :: tl =>
    let r := fundRunB (fundStep (c + a) k b).2 tl
    ((fundStep (c + a) k b).1 + r.1, r.2.1, dropOf (c + a) k b + r.2.2.1, growOf c a k + r.2.2.2)

/-- **R-CONS (`fundRunB_conserve`)**: statement and premises: spec §Theorems R-CONS. -/
theorem fundRunB_conserve (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (fundRunB c l).1 * FUND_DEN_NAT + (fundRunB c l).2.1 + (fundRunB c l).2.2.1 * FUND_DEN_NAT = c + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro c; simp [fundRunB]
  | cons x tl ih =>
    obtain ⟨a, k, b⟩ := x
    intro c
    have h1 := ih (fundStep (c + a) k b).2
    have h2 := fundStep_conserve (c + a) k b
    simp only [fundRunB, List.map_cons, List.sum_cons, Nat.add_mul] at h1 h2 ⊢
    omega

/-- **R-GAP (`fundRunB_gap_le`)**: statement and premises: spec §Theorems R-GAP. -/
theorem fundRunB_gap_le (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ≤ (fundRunB c l).1 + c / FUND_DEN_NAT + (fundRunB c l).2.2.2 := by
  induction l with
  | nil => intro c; simp [fundRunB]
  | cons x tl ih =>
    obtain ⟨a, k, b⟩ := x
    intro c
    have h1 := ih (fundStep (c + a) k b).2
    have h2 := fundStep_conserve (c + a) k b
    have h3 := fundStep_keep_drop_le c a k b
    simp only [fundRunB, List.map_cons, List.sum_cons]
    generalize (tl.map Prod.fst).sum = S at *
    generalize (fundStep (c + a) k b).1 = p at *
    generalize (fundStep (c + a) k b).2 = c' at *
    generalize dropOf (c + a) k b = d at *
    generalize growOf c a k = g at *
    rw [fund_den_eq] at *
    omega

/-- **R-NEED (`need_le_accr_add_one`)**: the statement is the signature below. -/
theorem need_le_accr_add_one (c a : Nat) :
    (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ a / FUND_DEN_NAT + 1 := by
  rw [fund_den_eq]; omega

/-- **R-GROW (`grow_le_one`)**: statement and premises: spec §Theorems R-GROW. -/
theorem grow_le_one (c a b k : Nat) (hab : a ≤ b) (hk : b / FUND_DEN_NAT ≤ k) :
    (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k ≤ 1 := by
  have := need_le_accr_add_one c a
  have h2 : a / FUND_DEN_NAT ≤ b / FUND_DEN_NAT := Nat.div_le_div_right hab
  omega

/-- **R-COUNT (`holdover_count_le`)**: the statement is the signature below. -/
theorem holdover_count_le (hd : Nat) (l : List Nat) (hl : ∀ x ∈ l, hd ≤ x) : hd * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    have h1 := hl x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]; omega

def gateRefuses (dt minFundDt holdDt : Nat) (priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : Nat) : Bool :=
  (decide (dt < minFundDt) && priceUnchanged) ||
  (decide (dt < holdDt) && priceUnchanged && decide (fundE6 = 0) && owes && decide (0 < capHold)) ||
  (decide (dt < holdDt) && !trackLim && fits && decide (pCap < HOLD_UNITS_NAT) && decide (0 < capHold) &&
    ((decide (0 < remBudget) && decide (pCap ≤ remBudget) && decide (pCap < need)) || (decide (fundE6 = 0) && owesW))) ||
  (halved && decide (dt < holdDt) && (decide (min pCap remBudget < need) || trackLim))

def minFundDtOkNat (minFundDt maxStal : Nat) : Bool := decide (1 ≤ minFundDt ∧ minFundDt ≤ maxStal / 2)

/-- **G0 (`minFundDtOk_eq_launcher`)**: the statement is the signature below. -/
theorem minFundDtOk_eq_launcher (m s : Nat) : minFundDtOkNat m s = decide (1 ≤ m ∧ m * 2 ≤ s) := by
  simp only [minFundDtOkNat, decide_eq_decide]; omega

/-- The hold window `holdDtNat`. -/
def holdDtNat (maxStal : Nat) : Nat := maxStal - max 1 (maxStal / 8)

/-- **G1 (`gate_open_after_hold`)**: the statement is the signature below. -/
theorem gate_open_after_hold (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pc rb nd ch fe : Nat)
    (h1 : minFundDt ≤ dt) (h2 : holdDt ≤ dt) :
    gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold gateRefuses; simp; omega

/-- **G2 (`relay_heartbeat_window`)**: the statement is the signature below. -/
theorem relay_heartbeat_window (minFundDt maxStal : Nat) (hb : minFundDtOkNat minFundDt maxStal = true) :
    minFundDt ≤ holdDtNat maxStal ∧ holdDtNat maxStal < maxStal ∧ max 1 (maxStal / 8) ≤ maxStal - holdDtNat maxStal ∧
    ∀ dt, holdDtNat maxStal ≤ dt → dt ≤ maxStal → ∀ pu ha tl ft ow owW pc rb nd ch fe,
      gateRefuses dt minFundDt (holdDtNat maxStal) pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold minFundDtOkNat at hb; simp at hb
  have hm : max 1 (maxStal / 8) = (if 1 ≤ maxStal / 8 then maxStal / 8 else 1) := by
    simp only [Nat.max_def]
  unfold holdDtNat; rw [hm]
  refine ⟨by split <;> omega, by split <;> omega, by split <;> omega,
    fun dt h1 _ pu ha tl ft ow owW pc rb nd ch fe => gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by split at h1 <;> omega) h1⟩

/-- **G2b (`relay_window_before_launcher_limit`)**: the statement is the signature below. -/
theorem relay_window_before_launcher_limit (ms : Nat) :
    holdDtNat ms + ms / 16 ≤ ms - ms / 16 ∧ (300 ≤ ms → 18 ≤ ms / 16) := by
  unfold holdDtNat
  refine ⟨?_, fun h => by omega⟩
  rcases Nat.lt_or_ge ms 8 with h | h
  · have : ms / 16 = 0 := by omega
    simp [this]
  · have h1 : 1 ≤ ms / 8 := by omega
    have : max 1 (ms / 8) = ms / 8 := Nat.max_eq_right h1
    rw [this]; omega


/-! #### Hold horizon -/

def HOLD_TOL_NAT : Nat := 300

def holdHznNat (maxStal : Nat) : Nat := maxStal - max (max 1 (maxStal / 8)) (min (maxStal / 2) HOLD_TOL_NAT)

/-- **G16 (`hold_tolerance`)**: statement and premises: spec §Theorems G16. -/
theorem hold_tolerance (ms : Nat) :
    holdHznNat ms ≤ holdDtNat ms ∧ min (ms / 2) HOLD_TOL_NAT ≤ ms - holdHznNat ms ∧ (1 ≤ ms → max 1 (ms / 8) ≤ ms - holdHznNat ms) ∧
    holdHznNat 300 = 150 ∧ holdHznNat 600 = 300 ∧ holdHznNat 1500 = 1200 := by
  unfold holdHznNat holdDtNat HOLD_TOL_NAT
  refine ⟨by omega, by omega, fun _ => by omega, by decide, by decide, by decide⟩

/-- **G2h (`relay_heartbeat_window_hzn`)**: the statement is the signature below. -/
theorem relay_heartbeat_window_hzn (minFundDt maxStal : Nat) (hb : minFundDtOkNat minFundDt maxStal = true) :
    minFundDt ≤ holdHznNat maxStal ∧ holdHznNat maxStal < maxStal ∧ min (maxStal / 2) HOLD_TOL_NAT ≤ maxStal - holdHznNat maxStal ∧
    ∀ dt, holdHznNat maxStal ≤ dt → dt ≤ maxStal → ∀ pu ha tl ft ow owW pc rb nd ch fe,
      gateRefuses dt minFundDt (holdHznNat maxStal) pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold minFundDtOkNat at hb; simp at hb
  unfold holdHznNat HOLD_TOL_NAT
  refine ⟨by omega, by omega, by omega,
    fun dt h1 _ pu ha tl ft ow owW pc rb nd ch fe => gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by omega) h1⟩

/-- **G3 (`gate_landed_pays_need`)**: the statement is the signature below. -/
theorem gate_landed_pays_need (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false)
    (hd : dt < holdDt) (hr : 0 < remBudget) (hpr : pCap ≤ remBudget) (hc : 0 < capHold)
    (htl : tl = false) (hft : ft = true) (hk : pCap < HOLD_UNITS_NAT) :
    need ≤ min pCap remBudget := by
  subst htl hft
  unfold gateRefuses at hg
  by_cases hn : need ≤ min pCap remBudget
  · exact hn
  · exfalso
    have hlt : pCap < need := by omega
    simp [hd, hr, hpr, hlt, hc, hk] at hg

/-- **G5 (`gate_land_cases`)**: the statement is the signature below. -/
theorem gate_land_cases (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false) :
    gateExempt dt holdDt pCap remBudget capHold tl ft = true ∨ need ≤ min pCap remBudget := by
  unfold gateExempt
  by_cases h1 : holdDt ≤ dt
  · left; simp [h1]
  by_cases h2 : remBudget = 0
  · left; simp [h2]
  by_cases h3 : remBudget < pCap
  · left; simp [h3]
  by_cases h4 : capHold = 0
  · left; simp [h4]
  cases tl
  · cases ft
    · left; simp
    · by_cases h5 : HOLD_UNITS_NAT ≤ pCap
      · left; simp [h5]
      right
      exact gate_landed_pays_need dt minFundDt holdDt pu ha false true ow owW pCap remBudget need capHold fe hg
        (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  · left; simp

/-- **G4 (`gate_hold_price_lag`)**: the statement is the signature below. -/
theorem gate_hold_price_lag (dt minFundDt holdDt : Nat) (ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt false ha tl ft ow owW pCap remBudget need capHold fe = true) :
    dt < holdDt ∧ (0 < remBudget ∨ fe = 0 ∨ ha = true) ∧ (tl = false ∨ ha = true) := by
  unfold gateRefuses at hg
  cases ha <;> cases tl <;> simp at hg ⊢ <;> omega

/-- **G6 (`halfClamp_gated`)**: the statement is the signature below. -/
theorem halfClamp_gated (dt minFundDt holdDt : Nat) (pu tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu true tl ft ow owW pCap remBudget need capHold fe = false) (hd : dt < holdDt) :
    need ≤ min pCap remBudget ∧ tl = false := by
  unfold gateRefuses at hg; cases tl <;> simp at hg ⊢ <;> omega

/-- **G7 (`gate_tracking_lands`)**: the statement is the signature below. -/
theorem gate_tracking_lands (dt minFundDt holdDt : Nat) (ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) :
    gateRefuses dt minFundDt holdDt false false true ft ow owW pCap remBudget need capHold fe = false := by
  simp [gateRefuses]

/-- **G8 (`gate_hold_fits`)**: the statement is the signature below. -/
theorem gate_hold_fits (dt minFundDt holdDt : Nat) (tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt false false tl ft ow owW pCap remBudget need capHold fe = true) :
    tl = false ∧ ft = true ∧ pCap < HOLD_UNITS_NAT ∧ dt < holdDt ∧ 0 < capHold ∧ (pCap < need ∨ (fe = 0 ∧ owW = true)) := by
  unfold gateRefuses at hg
  cases tl <;> cases ft <;> cases owW <;> simp at hg ⊢ <;> omega

/-- **G9 (`gate_noop_refused`)**: the statement is the signature below. -/
theorem gate_noop_refused (dt minFundDt holdDt : Nat) (ha tl ft owW : Bool) (pCap remBudget need capHold : Nat) (hd : dt < holdDt)
    (hc : 0 < capHold) :
    gateRefuses dt minFundDt holdDt true ha tl ft true owW pCap remBudget need capHold 0 = true := by
  simp [gateRefuses, hd, hc]

/-- **G9b (`gate_noop_owes_nothing`)**: the statement is the signature below. -/
theorem gate_noop_owes_nothing (dt minFundDt holdDt : Nat) (ha ft : Bool) (pCap remBudget capHold fe : Nat) (hm : minFundDt ≤ dt) :
    gateRefuses dt minFundDt holdDt true ha false ft false false pCap remBudget 0 capHold fe = false := by
  simp [gateRefuses]; omega

/-- **G9c (`gate_noop_unpayable_lands`)**: the statement is the signature below. -/
theorem gate_noop_unpayable_lands (dt minFundDt holdDt : Nat) (ha ft ow owW : Bool) (pCap remBudget need fe : Nat) (hm : minFundDt ≤ dt)
    (hn : min pCap remBudget < need → ha = false) :
    gateRefuses dt minFundDt holdDt true ha false ft ow owW pCap remBudget need 0 fe = false := by
  unfold gateRefuses; cases ha <;> simp at hn ⊢ <;> omega

/-- **G10 (`gate_halved_tracking_held`)**: statement and premises: spec §Theorems G10. -/
theorem gate_halved_tracking_held (dt minFundDt holdDt : Nat) (pu ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hd : dt < holdDt) :
    gateRefuses dt minFundDt holdDt pu true true ft ow owW pCap remBudget need capHold fe = true := by
  simp [gateRefuses, hd]

/-- **G11 (`gate_zero_pay_held`)**: the statement is the signature below. -/
theorem gate_zero_pay_held (dt minFundDt holdDt : Nat) (pu ha ow : Bool) (pCap remBudget need capHold : Nat)
    (hd : dt < holdDt) (hk : pCap < HOLD_UNITS_NAT) (hc : 0 < capHold) :
    gateRefuses dt minFundDt holdDt pu ha false true ow true pCap remBudget need capHold 0 = true := by
  simp [gateRefuses, hd, hk, hc]

/-- **G12 (`gate_land_before_hold`)**: the statement is the signature below. -/
theorem gate_land_before_hold (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false) (hd : dt < holdDt) :
    0 < fe ∨ owW = false ∨ (tl = true ∧ ha = false) ∨ ft = false ∨ HOLD_UNITS_NAT ≤ pCap ∨ capHold = 0 := by
  unfold gateRefuses at hg
  cases tl <;> cases ft <;> cases owW <;> cases ha <;> simp at hg ⊢ <;> omega

def pCapNat (oldP maxFundE6 dt : Nat) : Nat := oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / FUND_DEN_NAT

theorem pCap_mono (oldP mf d1 d2 : Nat) (h : d1 ≤ d2) : pCapNat oldP mf d1 ≤ pCapNat oldP mf d2 := by
  unfold pCapNat
  have hm : min d1 (SLOTS_8H_NAT * 10) ≤ min d2 (SLOTS_8H_NAT * 10) := by
    simp only [Nat.min_def]; split <;> split <;> omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))

/-- **B1 (`band_now_held`)**: the statement is the signature below. -/
theorem band_now_held (oldP mf holdDt : Nat) (hh : holdDt ≤ SLOTS_8H_NAT * 10) (hp : FUND_DEN_NAT ≤ oldP * (mf * holdDt)) :
    0 < pCapNat oldP mf holdDt := by
  unfold pCapNat
  rw [Nat.min_eq_left hh]
  exact Nat.div_pos hp (by rw [fund_den_eq]; decide)

/-- **B2 (`capHold_zero_no_pay`)**: the statement is the signature below. -/
theorem capHold_zero_no_pay (oldP mf holdDt : Nat) (h0 : pCapNat oldP mf holdDt = 0) :
    ∀ dt, dt ≤ holdDt → pCapNat oldP mf dt = 0 := fun dt hd => by
  have := pCap_mono oldP mf dt holdDt hd; omega

theorem capHold_zero_iff (oldP mf holdDt : Nat) (hh : holdDt ≤ SLOTS_8H_NAT * 10) :
    pCapNat oldP mf holdDt = 0 ↔ oldP * (mf * holdDt) < FUND_DEN_NAT := by
  unfold pCapNat; rw [Nat.min_eq_left hh, Nat.div_eq_zero_iff]; rw [fund_den_eq]; omega

/-! ### The funding reserve inside the price step -/

def distNat (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def stepNat (oldP target maxAllowed reserve : Nat) : Nat :=
  min (distNat oldP target) (maxAllowed - min reserve maxAllowed)

def fundCapNat (pCap maxAllowed step : Nat) : Nat :=
  let rem := (maxAllowed - step) * K_SCALE_NAT
  min (if rem = 0 then 0 else pCap) rem

/-- **V1 (`reserve_room`)**: the statement is the signature below. -/
theorem reserve_room (oldP target maxAllowed reserve : Nat) :
    min reserve maxAllowed ≤ maxAllowed - stepNat oldP target maxAllowed reserve := by
  unfold stepNat; omega

/-- **V2 (`reserve_lag_le`)**: the statement is the signature below. -/
theorem reserve_lag_le (oldP target maxAllowed reserve : Nat) :
    min (distNat oldP target) maxAllowed - stepNat oldP target maxAllowed reserve ≤ min reserve maxAllowed ∧
    stepNat oldP target maxAllowed reserve ≤ min (distNat oldP target) maxAllowed := by
  unfold stepNat; omega

/-- **V3 (`reserve_zero`)**: the statement is the signature below. -/
theorem reserve_zero (oldP target maxAllowed : Nat) :
    stepNat oldP target maxAllowed 0 = min (distNat oldP target) maxAllowed := by
  unfold stepNat; simp

def reserveOf (pCap oW maxAllowed : Nat) : Nat := min (min pCap oW) (maxAllowed / 2)
def ceilK (x : Nat) : Nat := (x + (K_SCALE_NAT - 1)) / K_SCALE_NAT
/-- **V3b (`reserveOf_eq`)**: the statement is the signature below. -/
theorem reserveOf_eq (pCap oW maxAllowed : Nat) (h : 2 * pCap ≤ maxAllowed) : reserveOf pCap oW maxAllowed = min pCap oW := by
  unfold reserveOf; omega

/-- **V3c (`reserve_progress`)**: the statement is the signature below. -/
theorem reserve_progress (oldP target maxAllowed pCap oW : Nat) :
    min (distNat oldP target) (maxAllowed - maxAllowed / 2) ≤ stepNat oldP target maxAllowed (reserveOf pCap oW maxAllowed) := by
  unfold stepNat reserveOf; omega

/-- **V4 (`reserve_pays`)**: the statement is the signature below. `ceilK`: price units that hold `x` K units. -/
theorem reserve_pays (pCap maxAllowed oW oldP target : Nat) (h : ceilK pCap ≤ maxAllowed) :
    min pCap oW ≤ fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min (ceilK pCap) (ceilK oW))) ∧
    fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min (ceilK pCap) (ceilK oW))) ≤ pCap := by
  have hr := reserve_room oldP target maxAllowed (min (ceilK pCap) (ceilK oW))
  unfold fundCapNat; unfold ceilK at *; unfold K_SCALE_NAT at *
  dsimp only
  constructor <;> split <;> omega

/-- **V5 (`reserve_pays_exact`)**: the statement is the signature below. -/
theorem reserve_pays_exact (pCap maxAllowed oW oldP target : Nat) (h : ceilK pCap ≤ maxAllowed) :
    min oW (fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min (ceilK pCap) (ceilK oW)))) = min oW pCap := by
  have := reserve_pays pCap maxAllowed oW oldP target h
  omega


/-- **V6 (`reserved_landing_grow`)**: the statement is the signature below. -/
theorem reserved_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hP : 2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed (stepNat oldP target maxAllowed (reserveOf (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed))) ≤ 1 := by
  have hr := reserveOf_eq (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed hP
  rw [hr]
  have hp := reserve_pays (b / FUND_DEN_NAT) maxAllowed ((c + a) / FUND_DEN_NAT) oldP target (by omega)
  have hn := need_le_accr_add_one c a
  have h2 : a / FUND_DEN_NAT ≤ b / FUND_DEN_NAT := Nat.div_le_div_right hab
  unfold growOf
  generalize fundCapNat (b / FUND_DEN_NAT) maxAllowed (stepNat oldP target maxAllowed (min (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)))) = k at *
  generalize b / FUND_DEN_NAT = pc at *
  rw [fund_den_eq] at *
  omega

/-! ### Gate lemmas (`trackLim`, `fits`, `HOLD_UNITS_NAT`, the no-op refusal) -/

/-- **R1 (`fits_next_reserve`)**: the statement is the signature below. -/
theorem fits_next_reserve (oldP mf dt oW maxAllowed : Nat) (hf : 2 * ceilK (pCapNat oldP mf (dt + 1)) ≤ maxAllowed) :
    reserveOf (ceilK (pCapNat oldP mf (dt + 1))) (ceilK oW) maxAllowed = min (ceilK (pCapNat oldP mf (dt + 1))) (ceilK oW) :=
  reserveOf_eq _ _ _ hf

/-- **R2 (`held_landing_grow`)**: statement and premises: spec §Theorems R2. -/
theorem held_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hf : 2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed
      (stepNat oldP target maxAllowed (reserveOf (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed))) ≤ 1 :=
  reserved_landing_grow c a b maxAllowed oldP target hab hf

/-- **R3 (`pCap_zero_below_G`)**: the statement is the signature below. -/
theorem pCap_zero_below_G (oldP mf dt : Nat) (h : dt * (oldP * mf) < FUND_DEN_NAT) : pCapNat oldP mf dt = 0 := by
  unfold pCapNat
  apply Nat.div_eq_of_lt
  have hm : min dt (SLOTS_8H_NAT * 10) ≤ dt := Nat.min_le_left _ _
  calc oldP * (mf * min dt (SLOTS_8H_NAT * 10)) ≤ oldP * (mf * dt) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = dt * (oldP * mf) := by rw [Nat.mul_comm mf dt, ← Nat.mul_assoc, Nat.mul_comm oldP dt, Nat.mul_assoc]
    _ < FUND_DEN_NAT := h

/-- **R4 (`pCap_unfundable`)**: the statement is the signature below. -/
theorem pCap_unfundable (oldP mf maxStal : Nat) (h : maxStal * (oldP * mf) < FUND_DEN_NAT) :
    ∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0 := fun dt hd =>
  pCap_zero_below_G oldP mf dt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) h)

/-! #### Run-level model of the mark (T1) -/

def moveToward (m x r : Nat) : Nat := if m ≤ x then m + min (x - m) r else m - min (m - x) r

theorem dist_moveToward (m x r : Nat) : distNat (moveToward m x r) x = distNat m x - min (distNat m x) r := by
  unfold moveToward distNat
  by_cases h : m ≤ x
  · simp only [h, ite_true]; split <;> omega
  · simp only [h, ite_false]; split <;> omega

structure TrkSlot where
  x : Nat
  rmH : Nat
  rmF : Nat
  wantHold : Bool

def trkStep (s : Nat × Bool) (sl : TrkSlot) : Nat × Bool :=
  if sl.wantHold && (s.2 || decide (distNat s.1 sl.x < sl.rmF)) then (s.1, false)
  else (moveToward s.1 sl.x (if s.2 then sl.rmH else sl.rmF), true)

def trkInv (C v xPrev : Nat) (s : Nat × Bool) : Prop := if s.2 then distNat s.1 xPrev ≤ C else distNat s.1 xPrev ≤ C + v

theorem distNat_tri (a b c : Nat) : distNat a c ≤ distNat a b + distNat b c := by unfold distNat; split <;> split <;> split <;> omega

theorem trk_step_inv (C v xPrev : Nat) (s : Nat × Bool) (sl : TrkSlot) (hi : trkInv C v xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hH : v ≤ sl.rmH) (hF : 2 * v ≤ sl.rmF) (hC : sl.rmF ≤ C) :
    trkInv C v sl.x (trkStep s sl) := by
  obtain ⟨m, lp⟩ := s
  have ht := distNat_tri m xPrev sl.x
  have hmv := dist_moveToward m sl.x sl.rmH
  have hmf := dist_moveToward m sl.x sl.rmF
  unfold trkInv at hi ⊢
  unfold trkStep
  cases lp <;> cases hw : sl.wantHold
  · simp [dist_moveToward] at hi ⊢; omega
  · by_cases hd : distNat m sl.x < sl.rmF
    · simp [hd] at hi ⊢; omega
    · simp [hd, dist_moveToward] at hi ⊢; omega
  · simp [dist_moveToward] at hi ⊢; omega
  · simp at hi ⊢; omega

def trkChain (v : Nat) : Nat → List TrkSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ trkChain v sl.x tl

def trkOk (C v : Nat) : Nat × Bool → List TrkSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (trkStep s sl).1 sl.x ≤ C + v ∧ trkOk C v (trkStep s sl) tl

/-- **T1 (`trk_run_bound`)**: statement and premises: spec §Theorems T1. -/
theorem trk_run_bound (C v : Nat) : ∀ (l : List TrkSlot) (xPrev : Nat) (s : Nat × Bool), trkInv C v xPrev s →
    trkChain v xPrev l → (∀ sl ∈ l, v ≤ sl.rmH ∧ 2 * v ≤ sl.rmF ∧ sl.rmF ≤ C) → trkOk C v s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := trk_step_inv C v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2
    refine ⟨?_, ih sl.x (trkStep s sl) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩
    unfold trkInv at hn; split at hn <;> omega


/-! ### Run model over the runtime gate (`GSlot`) -/

structure GSlot where
  x : Nat
  fH : Nat
  rsvH : Nat := 0
  lrH : Nat := 0
  rmF : Nat
  fF : Nat := rmF
  rsv : Nat := 0
  lr : Nat := 0
  hd : Nat
  farOk : Bool := false
  minFundDt : Nat
  holdDt : Nat
  fits : Bool
  owes : Bool
  owesW : Bool
  pCap : Nat
  remBudget : Nat
  need : Nat
  capHold : Nat
  fundE6 : Nat

def landX (f r l d : Nat) : Nat := if f + l < d then f else f - min (min r (f + l - d)) f

def landF (sl : GSlot) (d : Nat) : Nat := landX sl.fF sl.rsv sl.lr d

def landH (sl : GSlot) (d : Nat) : Nat := landX sl.fH sl.rsvH sl.lrH d

/-- `landX_post`: the statement is the signature below. -/
theorem landX_post (f r l d : Nat) : d - min d (landX f r l d) ≤ (if f + l < d then d - f else l) := by
  unfold landX; split <;> omega


def gRoom (s : Nat × Nat) (sl : GSlot) : Nat :=
  if s.2 = 0 then landH sl (distNat s.1 sl.x) else landF sl (distNat s.1 sl.x)

def gHeld (s : Nat × Nat) (sl : GSlot) : Bool :=
  let thr := if s.2 = 0 then landH sl (distNat s.1 sl.x) else sl.rmF
  (decide (distNat s.1 sl.x < sl.hd) || (decide (s.2 = 0) && sl.farOk && decide (sl.hd + sl.fF < distNat s.1 sl.x))) &&
  gateRefuses (s.2 + 1) sl.minFundDt sl.holdDt (decide (moveToward s.1 sl.x (gRoom s sl) = s.1)) (decide (s.2 = 0))
    (decide (thr ≤ distNat s.1 sl.x)) sl.fits sl.owes sl.owesW sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6

def gStep (s : Nat × Nat) (sl : GSlot) : Nat × Nat :=
  if gHeld s sl then (s.1, s.2 + 1) else (moveToward s.1 sl.x (gRoom s sl), 0)


def gInv (C v xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev + v ≤ C else distNat s.1 xPrev ≤ C

def gInv2 (A B xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev ≤ A else distNat s.1 xPrev ≤ B

theorem gInv_to_gInv2 (B v xPrev : Nat) (s : Nat × Nat) (hi : gInv B v xPrev s) (hvB : v ≤ B) : gInv2 (B - v) B xPrev s := by
  unfold gInv gInv2 at *; split at hi <;> simp_all <;> omega

theorem moveToward_ne (m x r : Nat) (hr : 0 < r) (hd : r ≤ distNat m x) : moveToward m x r ≠ m := by
  unfold moveToward distNat at *; split <;> split at hd <;> omega

/-- `gHeld_near` (run model): the statement is the signature below. -/
theorem gHeld_near (s : Nat × Nat) (sl : GSlot) (h : gHeld s sl = true) :
    distNat s.1 sl.x < sl.hd ∨ (s.2 = 0 ∧ sl.hd + sl.fF < distNat s.1 sl.x) := by
  unfold gHeld at h; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1.1.1, h1.2⟩

theorem gHeld_halved_track (m : Nat) (sl : GSlot) (hd : landH sl (distNat m sl.x) ≤ distNat m sl.x) (hn : distNat m sl.x < sl.hd)
    (hh : 2 ≤ sl.holdDt) : gHeld (m, 0) sl = true := by
  have := gate_halved_tracking_held 1 sl.minFundDt sl.holdDt (decide (moveToward m sl.x (gRoom (m, 0) sl) = m)) sl.fits sl.owes sl.owesW
    sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6 (by omega)
  have e2 : decide (landH sl (distNat m sl.x) ≤ distNat m sl.x) = true := by simpa using hd
  have e3 : decide (distNat m sl.x < sl.hd) = true := by simpa using hn
  simp only [gHeld, ite_true, e2, e3, Bool.true_and, Bool.true_or]; simpa using this

/-- G7 `gHeld_full_track` (run model): the statement is the signature below. -/
theorem gHeld_full_track (m k : Nat) (sl : GSlot) (hk : k ≠ 0) (hne : moveToward m sl.x (gRoom (m, k) sl) ≠ m)
    (hd : sl.rmF ≤ distNat m sl.x) : gHeld (m, k) sl = false := by
  have := gate_tracking_lands (k + 1) sl.minFundDt sl.holdDt sl.fits sl.owes sl.owesW sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6
  have e1 : decide (moveToward m sl.x (gRoom (m, k) sl) = m) = false := by simpa using hne
  have e2 : decide (sl.rmF ≤ distNat m sl.x) = true := by simpa using hd
  simp only [gHeld, hk, ite_false, e1, e2, Bool.and_eq_false_iff]; exact Or.inr this

theorem moveToward_eq_self (m x r : Nat) (h : moveToward m x r = m) : distNat m x = 0 ∨ r = 0 := by
  unfold moveToward distNat at *; split at h <;> split <;> omega

/-- `gStep_inv2`: internal step of `trk_gate_run_bound2` (spec §Theorems T1R). -/
theorem gStep_inv2 (A B v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : gInv2 A B xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hAB : A + v ≤ B) (hF : B + v ≤ sl.fF + A) (hT : sl.rmF ≤ B) (hR : sl.lr ≤ A) (hRH : sl.lrH ≤ A)
    (hHD : v ≤ sl.fH ∨ A + v < sl.hd) (hh : 2 ≤ sl.holdDt) :
    gInv2 A B sl.x (gStep s sl) ∧ distNat (gStep s sl).1 sl.x ≤ B := by
  obtain ⟨m, k⟩ := s
  have ht := distNat_tri m xPrev sl.x
  unfold gInv2 at hi
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true] at hi
    have hroom : gRoom (m, 0) sl = landH sl (distNat m sl.x) := by simp [gRoom]
    have hmH := dist_moveToward m sl.x (gRoom (m, 0) sl)
    have hpost := landX_post sl.fH sl.rsvH sl.lrH (distNat m sl.x)
    cases hg : gHeld (m, 0) sl
    ·
      simp only [gStep, gInv2, hg, Bool.false_eq_true, ite_false, ite_true]
      rw [hmH, hroom]
      rcases Nat.lt_or_ge (distNat m sl.x) (landH sl (distNat m sl.x)) with h | h
      · omega
      · have hfar : sl.hd ≤ distNat m sl.x := by
          rcases Nat.lt_or_ge (distNat m sl.x) sl.hd with h2 | h2
          · rw [gHeld_halved_track m sl h h2 hh] at hg; exact absurd hg (by simp)
          · exact h2
        have hvH : v ≤ sl.fH := by rcases hHD with h3 | h3; exact h3; omega
        unfold landH at h ⊢; split at hpost <;> omega
    · simp only [gStep, gInv2, hg]; simp; omega
  · simp only [hk, ite_false] at hi
    have hmF := dist_moveToward m sl.x (gRoom (m, k) sl)
    have hroom : gRoom (m, k) sl = landF sl (distNat m sl.x) := by simp [gRoom, hk]
    cases hg : gHeld (m, k) sl
    ·
      simp only [gStep, gInv2, hg, Bool.false_eq_true, ite_false, ite_true]
      rw [hmF, hroom]; unfold landF landX; split <;> omega
    ·
      have hnt : distNat m sl.x ≤ B := by
        rcases Nat.lt_or_ge (distNat m sl.x) sl.rmF with h | h
        · omega
        · by_cases hne : moveToward m sl.x (gRoom (m, k) sl) = m
          · rcases moveToward_eq_self m sl.x _ hne with h0 | h0
            · omega
            · rw [hroom] at h0; unfold landF landX at h0; split at h0 <;> omega
          · rw [gHeld_full_track m k sl hk hne h] at hg; exact absurd hg (by simp)
      simp only [gStep, gInv2, hg]; simp; omega

theorem gInv2_to_gInv (B v xPrev : Nat) (s : Nat × Nat) (hi : gInv2 (B - v) B xPrev s) (hvB : v ≤ B) : gInv B v xPrev s := by
  unfold gInv gInv2 at *; split at hi <;> simp_all <;> omega

/-- `gStep_inv`: helper for T1S `trk_raw_bound` (spec §Theorems T1S). -/
theorem gStep_inv (B v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : gInv B v xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hF : 2 * v ≤ sl.fF) (hT : sl.rmF ≤ B) (hR : sl.lr + v ≤ B) (hRH : sl.lrH + v ≤ B)
    (hHD : v ≤ sl.fH ∨ B < sl.hd) (hh : 2 ≤ sl.holdDt) :
    gInv B v sl.x (gStep s sl) ∧ distNat (gStep s sl).1 sl.x ≤ B := by
  have hvB : v ≤ B := by omega
  have := gStep_inv2 (B - v) B v xPrev s sl (gInv_to_gInv2 B v xPrev s hi hvB) hv (by omega) (by omega) hT (by omega) (by omega)
    (by rcases hHD with h1 | h1; exact Or.inl h1; exact Or.inr (by omega)) hh
  exact ⟨gInv2_to_gInv B v sl.x _ this.1 hvB, this.2⟩

def gChain (v : Nat) : Nat → List GSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ gChain v sl.x tl

def gOk (C : Nat) : Nat × Nat → List GSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (gStep s sl).1 sl.x ≤ C ∧ gOk C (gStep s sl) tl

/-- **T1R2 (`trk_gate_run_bound2`)**: the statement is the signature below. -/
theorem trk_gate_run_bound2 (A B v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), gInv2 A B xPrev s →
    gChain v xPrev l → (∀ sl ∈ l, A + v ≤ B ∧ B + v ≤ sl.fF + A ∧ sl.rmF ≤ B ∧ sl.lr ≤ A ∧ sl.lrH ≤ A ∧ (v ≤ sl.fH ∨ A + v < sl.hd) ∧
      2 ≤ sl.holdDt) → gOk B s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := gStep_inv2 A B v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    exact ⟨hn.2, ih sl.x (gStep s sl) hn.1 hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

/-- **T1R (`trk_gate_run_bound`)**: statement and premises: spec §Theorems T1R. -/
theorem trk_gate_run_bound (B v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv B v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ B ∧ sl.lr + v ≤ B ∧ sl.lrH + v ≤ B ∧ (v ≤ sl.fH ∨ B < sl.hd) ∧ 2 ≤ sl.holdDt) :
    gOk B s l := by
  cases l with
  | nil => trivial
  | cons sl0 tl =>
    have hvB : v ≤ B := by have := hr sl0 (List.mem_cons_self ..); omega
    exact trk_gate_run_bound2 (B - v) B v (sl0 :: tl) xPrev s (gInv_to_gInv2 B v xPrev s hi hvB) hch (fun sl h => by
      have := hr sl h
      refine ⟨by omega, by omega, this.2.1, by omega, by omega, by rcases this.2.2.2.2.1 with h1 | h1; exact Or.inl h1; exact Or.inr (by omega),
        this.2.2.2.2.2⟩)

/-- **T1R-C (`trk_gate_run_bound_C`)**: statement and premises: spec §Theorems T1R-C. -/
theorem trk_gate_run_bound_C (C v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv C v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.fF ≤ C ∧ sl.rmF ≤ sl.fF ∧ sl.lr ≤ sl.fF / 2 ∧ sl.lrH ≤ sl.fF / 2 ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧
      2 ≤ sl.holdDt) : gOk C s l :=
  trk_gate_run_bound C v l xPrev s hi hch (fun sl h => by
    have := hr sl h
    refine ⟨this.1, by omega, by omega, by omega, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩)

/-! #### T1H (`trk_hold_dist_bound`) and T1H-C (`relay_vs_core_alone`): spec §Theorems T1H, T1H-C -/

/-- `gStep_holdDist`: internal step of `trk_hold_dist_bound` (spec §Theorems T1H); see `tests/FeedRelaySA11.lean`. -/
theorem gStep_holdDist (H v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : distNat s.1 xPrev ≤ H) (hv : distNat xPrev sl.x ≤ v)
    (hvH : v ≤ sl.fH) (hvF : v ≤ sl.fF) (hl : sl.lr ≤ H) (hlH : sl.lrH ≤ H) (hdH : sl.hd ≤ H) (hfar : H + sl.fH ≤ sl.hd + sl.fF) :
    distNat (gStep s sl).1 sl.x ≤ H := by
  obtain ⟨m, k⟩ := s
  have hi' : distNat m xPrev ≤ H := hi
  have ht := distNat_tri m xPrev sl.x
  cases hg : gHeld (m, k) sl
  · have hmv := dist_moveToward m sl.x (gRoom (m, k) sl)
    simp only [gStep, hg, Bool.false_eq_true, ite_false]
    rw [hmv]
    by_cases hk : k = 0
    · subst hk
      have hroom : gRoom (m, 0) sl = landX sl.fH sl.rsvH sl.lrH (distNat m sl.x) := by simp [gRoom, landH]
      have hp := landX_post sl.fH sl.rsvH sl.lrH (distNat m sl.x)
      rw [hroom]; split at hp <;> omega
    · have hroom : gRoom (m, k) sl = landX sl.fF sl.rsv sl.lr (distNat m sl.x) := by simp [gRoom, landF, hk]
      have hp := landX_post sl.fF sl.rsv sl.lr (distNat m sl.x)
      rw [hroom]; split at hp <;> omega
  ·
    have h0 : distNat m sl.x < sl.hd := by
      rcases gHeld_near (m, k) sl hg with h0 | ⟨_, h0⟩
      · exact h0
      · have h0' : sl.hd + sl.fF < distNat m sl.x := h0
        omega
    simp only [gStep, hg, ite_true]; omega

/-- **T1H (`trk_hold_dist_bound`)**: statement and premises: spec §Theorems T1H. -/
theorem trk_hold_dist_bound (H v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    gChain v xPrev l → (∀ sl ∈ l, v ≤ sl.fH ∧ v ≤ sl.fF ∧ sl.lr ≤ H ∧ sl.lrH ≤ H ∧ sl.hd ≤ H ∧ H + sl.fH ≤ sl.hd + sl.fF) → gOk H s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := gStep_holdDist H v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    exact ⟨hn, ih sl.x (gStep s sl) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

theorem moveToward_reach (m x r : Nat) (h : distNat m x ≤ r) : moveToward m x r = x := by
  unfold moveToward distNat at *; split <;> split at h <;> omega

def jChain (v : Nat) : Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | xp, p :: tl => distNat xp p.1.x ≤ v ∧ jChain v p.1.x tl

def jOk (D : Nat) : Nat × Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | s, c, p :: tl => distNat (gStep s p.1).1 (moveToward c p.1.x p.2) ≤ D ∧ jOk D (gStep s p.1) (moveToward c p.1.x p.2) tl

/-- **T1H-C (`relay_vs_core_alone`)**: statement and premises: spec §Theorems T1H-C. -/
theorem relay_vs_core_alone (H v : Nat) : ∀ (l : List (GSlot × Nat)) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    jChain v xPrev l → (∀ p ∈ l, v ≤ p.2 ∧ v ≤ p.1.fH ∧ v ≤ p.1.fF ∧ p.1.lr ≤ H ∧ p.1.lrH ≤ H ∧ p.1.hd ≤ H ∧ H + p.1.fH ≤ p.1.hd + p.1.fF) →
    jOk H s xPrev l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons p tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr p (List.mem_cons_self ..)
    have hn := gStep_holdDist H v xPrev s p.1 hi hch.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    have hc : moveToward xPrev p.1.x p.2 = p.1.x := moveToward_reach _ _ _ (by have := hch.1; omega)
    refine ⟨by rw [hc]; exact hn, ?_⟩
    rw [hc]; exact ih p.1.x (gStep s p.1) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))

def gTrkCount : Nat × Nat → List GSlot → Nat
  | _, [] => 0
  | s, sl :: tl => (if s.2 ≠ 0 ∧ sl.rmF ≤ distNat s.1 sl.x ∧ gHeld s sl = false then 1 else 0) + gTrkCount (gStep s sl) tl

def gTV : Nat → List GSlot → Nat
  | _, [] => 0
  | xp, sl :: tl => distNat xp sl.x + gTV sl.x tl

/-- **T2 (`trk_count_bound`)**: statement and premises: spec §Theorems T2. -/
theorem trk_count_bound (rmin : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat),
    (∀ sl ∈ l, rmin ≤ sl.rmF ∧ sl.rmF ≤ sl.fF - min sl.rsv sl.fF) →
    gTrkCount s l * rmin ≤ distNat s.1 xPrev + gTV xPrev l := by
  intro l
  induction l with
  | nil => intros; simp [gTrkCount, gTV]
  | cons sl tl ih =>
    intro xPrev s hr
    have h1 := hr sl (List.mem_cons_self ..)
    have ih' := ih sl.x (gStep s sl) (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    obtain ⟨m, k⟩ := s
    have ht := distNat_tri m xPrev sl.x
    have hmF := dist_moveToward m sl.x (gRoom (m, k) sl)
    simp only [gTrkCount, gTV] at ih' ⊢
    unfold gStep at ih' ⊢
    cases hg : gHeld (m, k) sl
    · by_cases hk : k = 0
      · subst hk; simp [hg] at ih' ⊢; omega
      · have hroom : gRoom (m, k) sl = landF sl (distNat m sl.x) := by simp [gRoom, hk]
        by_cases ht2 : sl.rmF ≤ distNat m sl.x
        · simp [hg, hk, ht2] at ih' ⊢
          generalize gTrkCount (moveToward m sl.x (gRoom (m, k) sl), 0) tl = n at *
          have hl : sl.rmF ≤ gRoom (m, k) sl := by rw [hroom]; unfold landF landX; split <;> omega
          have e : (1 + n) * rmin = rmin + n * rmin := by rw [Nat.add_mul, Nat.one_mul]
          rw [e]; omega
        · simp [hg, hk, ht2] at ih' ⊢; omega
    · simp [hg] at ih' ⊢; omega


/-! #### The relay EWMA: `ewma_step` (spec §Theorems E1) and `trk_raw_bound` (spec §Theorems T1S) -/

/-- Toly's `ewmaBlendU64` (OracleAdapter.lean:386-399, d8dee78) on `Nat`. -/
def ewmaBlendNat (prev spot a : Nat) : Nat :=
  if prev = 0 ∨ a = 0 ∨ 10000 ≤ a then spot else moveToward prev spot ((distNat prev spot * a + 9999) / 10000)

theorem ewmaBlendU64_eq (prev spot a : UInt64) (hp : prev.toNat < 2 ^ 50) (hs : spot.toNat < 2 ^ 50) :
    (OracleAdapter.ewmaBlendU64 prev spot a).toNat = ewmaBlendNat prev.toNat spot.toNat a.toNat := by
  unfold OracleAdapter.ewmaBlendU64 ewmaBlendNat
  have hB : (Percolator.BPS_DEN : UInt64).toNat = 10000 := by decide
  have e0 : ((prev == 0 || a == 0 || a ≥ Percolator.BPS_DEN) = true) ↔ (prev.toNat = 0 ∨ a.toNat = 0 ∨ 10000 ≤ a.toNat) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hB]
    constructor
    · rintro ((h | h) | h)
      · left; simp [h]
      · right; left; simp [h]
      · right; right; exact h
    · rintro (h | h | h)
      · left; left; exact UInt64.toNat_inj.mp (by simpa using h)
      · left; right; exact UInt64.toNat_inj.mp (by simpa using h)
      · right; exact h
  by_cases h : (prev == 0 || a == 0 || a ≥ Percolator.BPS_DEN) = true
  · simp only [h, e0.mp h, ite_true]
  · simp only [h, ite_false, Bool.false_eq_true]
    have hn : ¬ (prev.toNat = 0 ∨ a.toNat = 0 ∨ 10000 ≤ a.toNat) := fun x => h (e0.mpr x)
    simp only [hn, ite_false]
    have ha : a.toNat < 10000 := by omega
    have hb1 : (Percolator.BPS_DEN - 1).toNat = 9999 := by decide
    unfold moveToward distNat
    by_cases hc : spot > prev
    · have hc' : prev.toNat < spot.toNat := UInt64.lt_iff_toNat_lt.mp hc
      simp only [hc, (by omega : prev.toNat ≤ spot.toNat), ite_true]
      have hd : (spot - prev).toNat = spot.toNat - prev.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hc)
      have hm : (spot.toNat - prev.toNat) * a.toNat < 2 ^ 50 * 10000 := by
        calc (spot.toNat - prev.toNat) * a.toNat ≤ (spot.toNat - prev.toNat) * 10000 := Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ 50 * 10000 := by omega
      have hst : (((spot - prev) * a + (Percolator.BPS_DEN - 1)) / Percolator.BPS_DEN).toNat
          = ((spot.toNat - prev.toNat) * a.toNat + 9999) / 10000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, hd, hb1, hB,
          Nat.mod_eq_of_lt (by omega : (spot.toNat - prev.toNat) * a.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (spot.toNat - prev.toNat) * a.toNat + 9999 < 2 ^ 64)]
      split
      · rename_i hl; have hl' := UInt64.lt_iff_toNat_lt.mp hl; rw [hst, hd] at hl'
        rw [UInt64.toNat_add, hst, Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i hl; have hl' : ¬ (_ < _) := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x); rw [hst, hd] at hl'
        rw [UInt64.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]; omega
    · have hc' : spot.toNat ≤ prev.toNat := by
        have : ¬ prev.toNat < spot.toNat := fun x => hc (UInt64.lt_iff_toNat_lt.mpr x)
        omega
      simp only [hc, ite_false]
      have hd : (prev - spot).toNat = prev.toNat - spot.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc')
      have hm : (prev.toNat - spot.toNat) * a.toNat < 2 ^ 50 * 10000 := by
        calc (prev.toNat - spot.toNat) * a.toNat ≤ (prev.toNat - spot.toNat) * 10000 := Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ 50 * 10000 := by omega
      have hst : (((prev - spot) * a + (Percolator.BPS_DEN - 1)) / Percolator.BPS_DEN).toNat
          = ((prev.toNat - spot.toNat) * a.toNat + 9999) / 10000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, hd, hb1, hB,
          Nat.mod_eq_of_lt (by omega : (prev.toNat - spot.toNat) * a.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (prev.toNat - spot.toNat) * a.toNat + 9999 < 2 ^ 64)]
      by_cases heq : prev.toNat = spot.toNat
      · simp only [(by omega : prev.toNat ≤ spot.toNat), ite_true]
        have : prev = spot := UInt64.toNat_inj.mp heq
        subst this; simp
      have hnl : ¬ prev.toNat ≤ spot.toNat := by omega
      simp only [hnl, ite_false]
      split
      · rename_i hl; have hl' := UInt64.lt_iff_toNat_lt.mp hl; rw [hst, hd] at hl'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hst]; omega)), hst]; omega
      · rename_i hl; have hl' : ¬ (_ < _) := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x); rw [hst, hd] at hl'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hd]; omega)), hd]; omega

theorem ewma_step (e r' a L v : Nat) (he : 0 < e) (hD : distNat e r' ≤ L + v) (hk : (10000 - a) * v ≤ a * L) (ha0 : 0 < a) :
    distNat (ewmaBlendNat e r' a) r' ≤ L ∧ distNat e (ewmaBlendNat e r' a) ≤ ((L + v) * a + 9999) / 10000 := by
  unfold ewmaBlendNat
  by_cases hs : e = 0 ∨ a = 0 ∨ 10000 ≤ a
  · simp only [hs, ite_true]
    have h0 : distNat r' r' = 0 := by unfold distNat; simp
    have ha : 10000 ≤ a := by omega
    refine ⟨by omega, ?_⟩
    have : (L + v) * 10000 ≤ (L + v) * a := Nat.mul_le_mul_left _ ha
    have : (L + v) * 10000 / 10000 ≤ ((L + v) * a + 9999) / 10000 := Nat.div_le_div_right (by omega)
    rw [Nat.mul_div_cancel _ (by decide)] at this; omega
  · simp only [hs, ite_false]
    have ha : a < 10000 := by omega
    generalize hd : distNat e r' = d at hD
    have hmv := dist_moveToward e r' ((d * a + 9999) / 10000)
    rw [hd] at hmv
    have hq := Nat.div_add_mod (d * a + 9999) 10000
    have hr := Nat.mod_lt (d * a + 9999) (show 0 < 10000 by decide)
    have hab : (10000 - a) + a = 10000 := by omega
    generalize hb : 10000 - a = b at hk hab
    have hLa : L * b + L * a = L * 10000 := by rw [← Nat.mul_add, hab]
    have hda : d * b + d * a = d * 10000 := by rw [← Nat.mul_add, hab]
    have hdb : d * b ≤ (L + v) * b := Nat.mul_le_mul_right _ hD
    have hda' : d * a ≤ (L + v) * a := Nat.mul_le_mul_right _ hD
    have hmono : (d * a + 9999) / 10000 ≤ ((L + v) * a + 9999) / 10000 := Nat.div_le_div_right (by omega)
    have hLv : (L + v) * b = L * b + v * b := Nat.add_mul _ _ _
    have hvb : v * b = b * v := Nat.mul_comm _ _
    have hLa2 : a * L = L * a := Nat.mul_comm _ _
    have hsym : distNat e (moveToward e r' ((d * a + 9999) / 10000)) = min d ((d * a + 9999) / 10000) := by
      rw [← hd]; unfold moveToward distNat; split <;> split <;> omega
    constructor
    · rw [hmv]; omega
    · rw [hsym]; omega

theorem ewma_pos (e r a : Nat) (he : 0 < e) (hr : 0 < r) : 0 < ewmaBlendNat e r a := by
  unfold ewmaBlendNat; split
  · exact hr
  · unfold moveToward distNat; split <;> omega


def rChain (a v : Nat) : Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | e, rp, p :: tl => 0 < p.2 ∧ distNat rp p.2 ≤ v ∧ p.1.x = ewmaBlendNat e p.2 a ∧ rChain a v p.1.x p.2 tl

def rOk (D : Nat) : Nat × Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | s, p :: tl => distNat (gStep s p.1).1 p.2 ≤ D ∧ rOk D (gStep s p.1) tl

/-- **T1S (`trk_raw_bound`)**: statement and premises: spec §Theorems T1S. -/
theorem trk_raw_bound (C L v a : Nat) (ha : 0 < a) (hk : (10000 - a) * v ≤ a * L) :
    ∀ (l : List (GSlot × Nat)) (e r : Nat) (s : Nat × Nat), 0 < e → distNat e r ≤ L →
      gInv C (((L + v) * a + 9999) / 10000) e s → rChain a v e r l →
      (∀ p ∈ l, 2 * (((L + v) * a + 9999) / 10000) ≤ p.1.fF ∧ p.1.rmF ≤ C ∧ p.1.lr + ((L + v) * a + 9999) / 10000 ≤ C ∧
        p.1.lrH + ((L + v) * a + 9999) / 10000 ≤ C ∧ (((L + v) * a + 9999) / 10000 ≤ p.1.fH ∨ C < p.1.hd) ∧
        2 ≤ p.1.holdDt) → rOk (C + L) s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons p tl ih =>
    intro e r s he hL hi hch hr
    obtain ⟨hp, hv, hx, hch'⟩ := hch
    have h1 := hr p (List.mem_cons_self ..)
    have ht := distNat_tri e r p.2
    have hst := ewma_step e p.2 a L v he (by omega) hk ha
    rw [← hx] at hst
    have hn := gStep_inv C (((L + v) * a + 9999) / 10000) e s p.1 hi hst.2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    have ht2 := distNat_tri (gStep s p.1).1 p.1.x p.2
    refine ⟨by omega, ih p.1.x p.2 (gStep s p.1) (by rw [hx]; exact ewma_pos e p.2 a he hp) hst.1 hn.1 hch'
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

/-- **T1S0 (`trk_raw_bound_alpha0`)**: statement and premises: spec §Theorems T1S0. -/
theorem trk_raw_bound_alpha0 (C v : Nat) (l : List GSlot) (r0 : Nat) (s : Nat × Nat) (hi : gInv C v r0 s) (hch : gChain v r0 l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ C ∧ sl.lr + v ≤ C ∧ sl.lrH + v ≤ C ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧ 2 ≤ sl.holdDt) : gOk C s l :=
  trk_gate_run_bound C v l r0 s hi hch hr

def avgPremAbs (p0 dt S : Nat) : Nat :=
  if S = 0 ∨ dt = 0 then p0
  else if dt ≤ S then p0 * (2 * S - dt) / (2 * S)
  else p0 * S / (2 * dt)

/-- **A1 (`avgPrem_le`)**: the statement is the signature below. -/
theorem avgPrem_le (p0 dt S : Nat) : avgPremAbs p0 dt S ≤ p0 := by
  unfold avgPremAbs
  split
  · exact Nat.le_refl _
  · split
    · apply Nat.div_le_of_le_mul
      calc p0 * (2 * S - dt) ≤ p0 * (2 * S) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * S * p0 := Nat.mul_comm _ _
    · rename_i h1 h2
      apply Nat.div_le_of_le_mul
      have : S ≤ 2 * dt := by omega
      calc p0 * S ≤ p0 * (2 * dt) := Nat.mul_le_mul_left _ this
        _ = 2 * dt * p0 := Nat.mul_comm _ _

/-- **A2 (`avgPrem_no_decay`)**: the statement is the signature below. -/
theorem avgPrem_no_decay (p0 dt : Nat) : avgPremAbs p0 dt 0 = p0 := by
  simp [avgPremAbs]

/-- **A3 (`avgPrem_mono`)**: the statement is the signature below. -/
theorem avgPrem_mono (p1 p2 dt S : Nat) (h : p1 ≤ p2) : avgPremAbs p1 dt S ≤ avgPremAbs p2 dt S := by
  unfold avgPremAbs
  split
  · exact h
  · split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-! ### Relay root model: `root_unsigned_noop`, `root_entry_stable`, `root_retired_final` -/

structure RootM where
  count : Nat
  key   : Nat → Nat
  live  : Nat → Bool

inductive RootOp where
  | register (signed fresh : Bool) (k : Nat)
  | retire (signed : Bool) (i : Nat)

def rootStep (m : RootM) : RootOp → RootM
  | .register s f k => if s && f then
      { count := m.count + 1, key := fun j => if j = m.count then k else m.key j,
        live := fun j => if j = m.count then true else m.live j } else m
  | .retire s i => if s && decide (i < m.count) then { m with live := fun j => if j = i then false else m.live j } else m

def rootRun (m : RootM) (ops : List RootOp) : RootM := ops.foldl rootStep m

def sourceOk (m : RootM) (i k : Nat) : Bool := decide (i < m.count) && decide (m.key i = k) && m.live i

/-- **I1 (`root_unsigned_noop`)**: the statement is the signature below. -/
theorem root_unsigned_noop (m : RootM) (f : Bool) (k i : Nat) :
    rootStep m (.register false f k) = m ∧ rootStep m (.retire false i) = m := by
  simp [rootStep]

/-- **I2 (`root_entry_stable`)**: the statement is the signature below. -/
theorem root_entry_stable (m : RootM) (ops : List RootOp) (i : Nat) (hi : i < m.count) :
    i < (rootRun m ops).count ∧ (rootRun m ops).key i = m.key i := by
  induction ops generalizing m with
  | nil => exact ⟨hi, rfl⟩
  | cons o tl ih =>
    have hs : i < (rootStep m o).count ∧ (rootStep m o).key i = m.key i := by
      cases o with
      | register s f k =>
        have hne : i ≠ m.count := by omega
        cases s <;> cases f <;> simp [rootStep, hne] <;> omega
      | retire s j =>
        cases s <;> simp [rootStep] <;> (try split) <;> simp [hi]
    have := ih (rootStep m o) hs.1
    exact ⟨this.1, this.2.trans hs.2⟩

/-- **I3 (`root_retired_final`)**: the statement is the signature below. -/
theorem root_retired_final (m : RootM) (ops : List RootOp) (i : Nat) (hi : i < m.count) (hr : m.live i = false) :
    (rootRun m ops).live i = false ∧ sourceOk (rootRun m ops) i ((rootRun m ops).key i) = false := by
  have key : ∀ (ops : List RootOp) (m : RootM), i < m.count → m.live i = false → (rootRun m ops).live i = false := by
    intro ops
    induction ops with
    | nil => intro m _ h; exact h
    | cons o tl ih =>
      intro m hi hr
      apply ih (rootStep m o)
      · exact (root_entry_stable m [o] i hi).1
      · have hne : i ≠ m.count := by omega
        cases o with
        | register s f k => cases s <;> cases f <;> simp [rootStep, hne, hr]
        | retire s j =>
          by_cases hij : i = j
          · subst hij; cases s <;> simp [rootStep, hr] <;> split <;> simp [hr]
          · cases s <;> simp [rootStep, hr] <;> split <;> simp [hij, hr]
  have h := key ops m hi hr
  exact ⟨h, by simp [sourceOk, h]⟩

/-! ### Runtime helpers (same shapes as `Companions.Launcher`) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClock : SolanaM (UInt64 × UInt64) := OldOracle.getClockSlotAndTs

-- repin: @[inline] (attribute only): inlined by lean-svm it left a dead error block that cleared strict-replay facts in handleCrank
@[inline] def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

def minFundDtOk (minFundDt maxStal : UInt64) : Bool := minFundDt >= 1 && minFundDt <= (maxStal >>> 1)

def CARRY_MAX_UNITS : UInt64 := 0x8000000 * K_SCALE -- K units

def FUND_DEN : UInt64 := OldOracle.FUND_DEN

/-! ### The runtime gate and funding split as pure functions -/

/-- The constant (in K units) of the crank gate `gateRefusesU` (its term `pCap < HOLD_UNITS`). -/
def HOLD_UNITS : UInt64 := 256

def gateRefusesU (dt minFundDt holdDt : UInt64) (priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : UInt64) : Bool :=
  (dt < minFundDt && priceUnchanged) ||
  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||
  (dt < holdDt && !trackLim && fits && pCap < HOLD_UNITS && capHold > 0 &&
    ((remBudget > 0 && pCap <= remBudget && pCap < need) || (fundE6 == 0 && owesW))) ||
  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need || trackLim))

/-- **L1 (`gateRefusesU_eq`)**: the statement is the signature below. -/
theorem gateRefusesU_eq (dt minFundDt holdDt : UInt64) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) :
    gateRefusesU dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe =
    gateRefuses dt.toNat minFundDt.toNat holdDt.toNat pu ha tl ft ow owW pCap.toNat remBudget.toNat need.toNat capHold.toNat fe.toNat := by
  unfold gateRefusesU gateRefuses
  have hmin : (if pCap < remBudget then pCap else remBudget).toNat = min pCap.toNat remBudget.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  have e1 : decide ((if pCap < remBudget then pCap else remBudget) < need) = decide (min pCap.toNat remBudget.toNat < need.toNat) := by
    rw [← hmin]; simp only [UInt64.lt_iff_toNat_lt]
  have e3 : (fe == 0) = decide (fe.toNat = 0) := by
    by_cases h : fe = 0
    · subst h; rfl
    · have : fe.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
      simp [h, this]
  rw [e1, e3]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_zero] at *
  simp only [show HOLD_UNITS.toNat = HOLD_UNITS_NAT from rfl]

/-- The funding split of one crank. -/
def fundSplitU (oW oF fundCap carryMaxW : UInt64) : UInt64 × UInt64 × UInt64 :=
  let fundE6 := if oW < fundCap then oW else fundCap
  let restW := oW - fundE6
  let keepW := if restW < carryMaxW then restW else carryMaxW
  (fundE6, keepW, keepW * FUND_DEN + oF)

/-- **L2 (`fundSplitU_eq`)**: the statement is the signature below. -/
theorem fundSplitU_eq (oW oF fundCap carryMaxW : UInt64) (hF : oF.toNat < FUND_DEN_NAT)
    (hb : carryMaxW.toNat ≤ 0x8000000 * 10000) :
    (fundSplitU oW oF fundCap carryMaxW).1.toNat = (fundStep (oW.toNat * FUND_DEN_NAT + oF.toNat) fundCap.toNat carryMaxW.toNat).1 ∧
    (fundSplitU oW oF fundCap carryMaxW).2.2.toNat = (fundStep (oW.toNat * FUND_DEN_NAT + oF.toNat) fundCap.toNat carryMaxW.toNat).2 := by
  have hD : FUND_DEN.toNat = 7200000 := by decide
  unfold fundSplitU fundStep
  rw [fund_den_eq] at *
  have hk : ∀ x : UInt64, x.toNat ≤ 0x8000000 * 10000 → (x * FUND_DEN).toNat = x.toNat * 7200000 := fun x hx => by
    rw [UInt64.toNat_mul, hD]; exact Nat.mod_eq_of_lt (by omega)
  have hlt1 : ∀ a b : UInt64, (if a < b then a else b).toNat = min a.toNat b.toNat := fun a b => by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  have hf := hlt1 oW fundCap
  have hdiv : (oW.toNat * 7200000 + oF.toNat) / 7200000 = oW.toNat := by omega
  simp only [hdiv]
  have hr : (oW - (if oW < fundCap then oW else fundCap)).toNat = oW.toNat - min oW.toNat fundCap.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hf]; omega), hf]
  have hkeep := hlt1 (oW - (if oW < fundCap then oW else fundCap)) carryMaxW
  rw [hr] at hkeep
  refine ⟨hf, ?_⟩
  show ((if oW - (if oW < fundCap then oW else fundCap) < carryMaxW then oW - (if oW < fundCap then oW else fundCap) else carryMaxW) * FUND_DEN + oF).toNat = _
  rw [UInt64.toNat_add, hk _ (by omega), hkeep]
  have := hf
  split <;> omega

/-- The price target of one crank with the funding reserve. -/
def reserveTargetU (oldP target maxAllowed reserve : UInt64) : UInt64 :=
  let room := if reserve < maxAllowed then maxAllowed - reserve else 0
  if target >= oldP then
    let raw := target - oldP
    oldP + (if raw < room then raw else room)
  else
    let raw := oldP - target
    let s := if raw < room then raw else room
    if oldP > s then oldP - s else 1

theorem ite_lt_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split
  · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega

/-- **L3 (`reserveTargetU_dist`)**: the statement is the signature below. -/
theorem reserveTargetU_dist (oldP target maxAllowed reserve : UInt64)
    (h1 : maxAllowed.toNat < oldP.toNat) (h2 : oldP.toNat + maxAllowed.toNat < 18446744073709551616) :
    distNat oldP.toNat (reserveTargetU oldP target maxAllowed reserve).toNat =
      stepNat oldP.toNat target.toNat maxAllowed.toNat reserve.toNat := by
  have hroom : (if reserve < maxAllowed then maxAllowed - reserve else 0).toNat = maxAllowed.toNat - min reserve.toNat maxAllowed.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
  unfold reserveTargetU stepNat distNat
  dsimp only
  generalize (if reserve < maxAllowed then maxAllowed - reserve else 0) = room at *
  have hro : room.toNat ≤ maxAllowed.toNat := by omega
  by_cases hg : oldP ≤ target
  · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
    have hge : target ≥ oldP := hg
    have hraw : (target - oldP).toNat = target.toNat - oldP.toNat := UInt64.toNat_sub_of_le _ _ hg
    have hm := ite_lt_toNat (target - oldP) room
    rw [hraw] at hm
    simp only [hge, ite_true]
    generalize (if target - oldP < room then target - oldP else room) = s at *
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have e1 : oldP.toNat ≤ oldP.toNat + s.toNat := by omega
    simp only [e1, hg', ite_true]
    omega
  · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
    have hge : ¬ (target ≥ oldP) := hg
    have hlt : target.toNat < oldP.toNat := by omega
    have hraw : (oldP - target).toNat = oldP.toNat - target.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hm := ite_lt_toNat (oldP - target) room
    rw [hraw] at hm
    simp only [hge, ite_false]
    generalize (if oldP - target < room then oldP - target else room) = s at *
    have hgt : s < oldP := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hgt' : oldP > s := hgt
    simp only [hgt', ite_true]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    simp only [hg', ite_false]
    split <;> omega
@[inline] def unitsCeil (k : UInt64) : UInt64 := k / K_SCALE + (if k % K_SCALE == 0 then 0 else 1) -- price units that hold `k` K units
def reserveOfU (pCap oW maxAllowed : UInt64) : UInt64 :=
  let r := if pCap < oW then pCap else oW
  let h := maxAllowed >>> 1
  if r < h then r else h

/-- **L4 (`reserveOfU_eq`)**: the statement is the signature below. -/
theorem reserveOfU_eq (pCap oW maxAllowed : UInt64) :
    (reserveOfU pCap oW maxAllowed).toNat = reserveOf pCap.toNat oW.toNat maxAllowed.toNat := by
  have hs : (maxAllowed >>> 1).toNat = maxAllowed.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h1 := ite_lt_toNat pCap oW
  unfold reserveOfU reserveOf
  dsimp only
  generalize (if pCap < oW then pCap else oW) = r at *
  have h2 := ite_lt_toNat r (maxAllowed >>> 1)
  rw [h2, hs, h1]

/-! ### The price plan and the dt = 0 hold: `pricePlanU`, `crankHoldsU`, `crank_same_slot_held` -/

/-- `HOLD_DIST_BPS`: G15 `crankHolds_near` (spec §Theorems G15); `nearU_eq`, `farTrackU_eq`. -/
def HOLD_DIST_BPS : UInt64 := 5

/-- The price side of one crank: returns `(reserve, target', trackLim)`; its `Nat` reading is `pricePlan` (L5 `pricePlanU_eq`). -/
def pricePlanU (oldP target maxAllowed pCap oW holdCap : UInt64) (halved isEmpty : Bool) : UInt64 × UInt64 × Bool :=
  let dist := if target >= oldP then target - oldP else oldP - target
  let half := maxAllowed >>> 1
  let lagCap := if holdCap < half then holdCap else half
  let r0 := reserveOfU pCap oW maxAllowed
  let reserve := if dist > maxAllowed + lagCap then 0 else (let b := maxAllowed + lagCap - dist; if r0 < b then r0 else b)
  let room := if reserve < maxAllowed then maxAllowed - reserve else 0
  let thr := if halved then room else (if holdCap < room then holdCap else room)
  let target' := if isEmpty || reserve == 0 then target else reserveTargetU oldP target maxAllowed reserve
  (reserve, target', dist >= thr)

def pricePlan (oldP target maxAllowed pCap oW holdCap : Nat) (halved : Bool) : Nat × Nat × Bool :=
  let d := distNat oldP target
  let lc := min holdCap (maxAllowed / 2)
  let r := if maxAllowed + lc < d then 0 else min (reserveOf pCap oW maxAllowed) (maxAllowed + lc - d)
  let room := maxAllowed - min r maxAllowed
  (r, stepNat oldP target maxAllowed r, decide ((if halved then room else min holdCap room) ≤ d))

/-- **P1 (`plan_post_le`)**: the statement is the signature below. -/
theorem plan_post_le (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) :
    distNat oldP target - (pricePlan oldP target maxAllowed pCap oW holdCap ha).2.1 ≤
      (if maxAllowed + min holdCap (maxAllowed / 2) < distNat oldP target then distNat oldP target - maxAllowed
       else min holdCap (maxAllowed / 2)) := by
  unfold pricePlan stepNat
  dsimp only
  split <;> omega

/-- **P2 (`plan_reserve_le`)**: the statement is the signature below. -/
theorem plan_reserve_le (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) :
    (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 ≤ maxAllowed / 2 ∧ (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 ≤ pCap := by
  unfold pricePlan reserveOf; dsimp only; split <;> omega

/-- **P2b (`plan_full_reserve`)**: the statement is the signature below. -/
theorem plan_full_reserve (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool)
    (h : distNat oldP target + reserveOf pCap oW maxAllowed ≤ maxAllowed + min holdCap (maxAllowed / 2)) :
    (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 = reserveOf pCap oW maxAllowed := by
  unfold pricePlan; dsimp only; split <;> omega

/-- **P3 (`plan_track_moves`)**: the statement is the signature below. -/
theorem plan_track_moves (oldP target maxAllowed pCap oW holdCap : Nat)
    (ht : (pricePlan oldP target maxAllowed pCap oW holdCap false).2.2 = true) :
    min holdCap (maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap false).1 maxAllowed) ≤
      (pricePlan oldP target maxAllowed pCap oW holdCap false).2.1 := by
  unfold pricePlan stepNat at *
  simp only [decide_eq_true_eq, Bool.false_eq_true, ite_false] at ht ⊢
  split at ht <;> split <;> omega

/-- **L7 (`plan_room_eq_landF`)**: the statement is the signature below. -/
theorem plan_room_eq_landF (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) (sl : GSlot) (hf : sl.fF = maxAllowed)
    (hl : sl.lr = min holdCap (maxAllowed / 2)) (hr : sl.rsv = reserveOf pCap oW maxAllowed) :
    maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 maxAllowed = landF sl (distNat oldP target) := by
  unfold pricePlan landF landX
  simp only [hf, hl, hr]
  split <;> simp

/-- **L7b (`plan_room_eq_landH`)**: the statement is the signature below. -/
theorem plan_room_eq_landH (oldP target maxAllowed pCap oW holdCap : Nat) (sl : GSlot) (hf : sl.fH = maxAllowed)
    (hl : sl.lrH = min holdCap (maxAllowed / 2)) (hr : sl.rsvH = reserveOf pCap oW maxAllowed) :
    maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap true).1 maxAllowed = landH sl (distNat oldP target) := by
  unfold pricePlan landH landX
  simp only [hf, hl, hr]
  split <;> simp

/-- **L5 (`pricePlanU_eq`)**: the statement is the signature below. -/
theorem pricePlanU_eq (oldP target maxAllowed pCap oW holdCap : UInt64) (ha : Bool)
    (h1 : maxAllowed.toNat < oldP.toNat) (h2 : oldP.toNat + maxAllowed.toNat < 18446744073709551616) :
    (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).1.toNat
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).1 ∧
    min (distNat oldP.toNat (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).2.1.toNat) maxAllowed.toNat
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).2.1 ∧
    (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).2.2
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).2.2 := by
  unfold pricePlanU pricePlan
  dsimp only
  have hdist : (if target >= oldP then target - oldP else oldP - target).toNat = distNat oldP.toNat target.toNat := by
    unfold distNat
    by_cases hg : oldP ≤ target
    · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
      have hge : target ≥ oldP := hg
      simp only [hge, ite_true, hg', UInt64.toNat_sub_of_le _ _ hg]
    · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
      have hge : ¬ (target ≥ oldP) := hg
      simp only [hge, ite_false, hg']
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  have hhalf : (maxAllowed >>> 1).toNat = maxAllowed.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hlc : (if holdCap < maxAllowed >>> 1 then holdCap else maxAllowed >>> 1).toNat = min holdCap.toNat (maxAllowed.toNat / 2) := by
    rw [ite_lt_toNat, hhalf]
  generalize (if holdCap < maxAllowed >>> 1 then holdCap else maxAllowed >>> 1) = lcU at *
  rw [← hlc]
  have hlcle : lcU.toNat ≤ maxAllowed.toNat / 2 := by omega
  have hsum : (maxAllowed + lcU).toNat = maxAllowed.toNat + lcU.toNat := by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hstep : ∀ r : Nat, stepNat oldP.toNat target.toNat maxAllowed.toNat r =
      min (if target >= oldP then target - oldP else oldP - target).toNat (maxAllowed.toNat - min r maxAllowed.toNat) := by
    intro r; unfold stepNat; rw [hdist]
  generalize (if target >= oldP then target - oldP else oldP - target) = dd at *
  rw [← hdist]
  have hres : (if dd > maxAllowed + lcU then 0 else
        (if reserveOfU pCap oW maxAllowed < maxAllowed + lcU - dd then reserveOfU pCap oW maxAllowed else maxAllowed + lcU - dd)).toNat
      = (if maxAllowed.toNat + lcU.toNat < dd.toNat then 0 else
          min (reserveOf pCap.toNat oW.toNat maxAllowed.toNat) (maxAllowed.toNat + lcU.toNat - dd.toNat)) := by
    by_cases hc : dd > maxAllowed + lcU
    · have hc' : maxAllowed.toNat + lcU.toNat < dd.toNat := by rw [← hsum]; exact UInt64.lt_iff_toNat_lt.mp hc
      simp only [hc, ite_true, hc', UInt64.toNat_zero]
    · have hc' : ¬ maxAllowed.toNat + lcU.toNat < dd.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr (by rw [hsum]; exact h))
      simp only [hc, ite_false, hc']
      rw [ite_lt_toNat, reserveOfU_eq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hsum]; omega)), hsum]
  generalize (if dd > maxAllowed + lcU then 0 else
        (if reserveOfU pCap oW maxAllowed < maxAllowed + lcU - dd then reserveOfU pCap oW maxAllowed else maxAllowed + lcU - dd)) = R at *
  generalize (if maxAllowed.toNat + lcU.toNat < dd.toNat then 0 else
          min (reserveOf pCap.toNat oW.toNat maxAllowed.toNat) (maxAllowed.toNat + lcU.toNat - dd.toNat)) = Rn at *
  subst hres
  have hroom : (if R < maxAllowed then maxAllowed - R else 0).toNat = maxAllowed.toNat - min R.toNat maxAllowed.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
  refine ⟨rfl, ?_, ?_⟩
  · rw [hstep]
    by_cases hz : R = 0
    · subst hz
      have e0 : ((false || (0 : UInt64) == 0) = true) := by decide
      simp only [e0, ite_true, UInt64.toNat_zero]
      rw [hdist]; omega
    · have hz' : (R == 0) = false := by simpa using hz
      simp only [Bool.false_or, hz', Bool.false_eq_true, ite_false]
      rw [reserveTargetU_dist oldP target maxAllowed R h1 h2, hstep]
      omega
  · generalize (if R < maxAllowed then maxAllowed - R else 0) = room at hroom
    cases ha
    · simp only [Bool.false_eq_true, ite_false]
      have hm := ite_lt_toNat holdCap room
      rw [hroom] at hm
      generalize (if holdCap < room then holdCap else room) = t at *
      rw [← hm]; simp only [ge_iff_le, UInt64.le_iff_toNat_le]
    · simp only [ite_true]
      rw [← hroom]; simp only [ge_iff_le, UInt64.le_iff_toNat_le]

def nearU (oldP target holdCap : UInt64) : Bool :=
  (if target >= oldP then target - oldP else oldP - target) < holdCap

/-- **L8 (`nearU_eq`)**: the statement is the signature below. -/
theorem nearU_eq (oldP target holdCap : UInt64) :
    nearU oldP target holdCap = decide (distNat oldP.toNat target.toNat < holdCap.toNat) := by
  unfold nearU distNat
  by_cases hg : oldP ≤ target
  · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
    have hge : target ≥ oldP := hg
    simp only [hge, ite_true, hg', UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hg]
  · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
    have hge : ¬ (target ≥ oldP) := hg
    simp only [hge, ite_false, hg', UInt64.lt_iff_toNat_lt]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

def farTrackU (halved trackLim : Bool) (oldP target maxAllowed maxFull holdCap : UInt64) : Bool :=
  let dist := if target >= oldP then target - oldP else oldP - target
  halved && trackLim && maxAllowed <= maxFull && maxAllowed < maxFull - maxAllowed && maxAllowed < holdCap &&
    holdCap < dist && maxFull < dist - holdCap

/-- **L10 (`farTrackU_eq`)**: the statement is the signature below. -/
theorem farTrackU_eq (halved trackLim : Bool) (oldP target a f h : UInt64) :
    farTrackU halved trackLim oldP target a f h = (halved && trackLim && decide (2 * a.toNat < f.toNat) && decide (a.toNat < h.toNat) &&
      decide (h.toNat + f.toNat < distNat oldP.toNat target.toNat)) := by
  have hd : (if target >= oldP then target - oldP else oldP - target).toNat = distNat oldP.toNat target.toNat := by
    unfold distNat
    by_cases hg : oldP ≤ target
    · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
      have hge : target ≥ oldP := hg
      simp only [hge, ite_true, hg', UInt64.toNat_sub_of_le _ _ hg]
    · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
      have hge : ¬ (target ≥ oldP) := hg
      simp only [hge, ite_false, hg']
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  unfold farTrackU
  generalize hD : (if target >= oldP then target - oldP else oldP - target) = D at hd ⊢
  rw [← hd, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hh, ht⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have h1' := UInt64.le_iff_toNat_le.mp h1
    have h4' := UInt64.lt_iff_toNat_lt.mp h4
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2'
    have h5' := UInt64.lt_iff_toNat_lt.mp h5
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h4'))] at h5'
    exact ⟨⟨⟨⟨hh, ht⟩, by omega⟩, UInt64.lt_iff_toNat_lt.mp h3⟩, by omega⟩
  · rintro ⟨⟨⟨⟨hh, ht⟩, h1⟩, h3⟩, h5⟩
    have hle : a ≤ f := UInt64.le_iff_toNat_le.mpr (by omega)
    have hlt' : h.toNat < D.toNat := by omega
    have hlt : h < D := UInt64.lt_iff_toNat_lt.mpr hlt'
    refine ⟨⟨⟨⟨⟨⟨hh, ht⟩, hle⟩, ?_⟩, UInt64.lt_iff_toNat_lt.mpr h3⟩, hlt⟩, ?_⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle]; omega
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt'))]; omega

def crankHoldsU (dt minFundDt holdDt : UInt64) (near priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : UInt64) : Bool :=
  dt == 0 || (near && gateRefusesU dt minFundDt holdDt priceUnchanged halved trackLim fits owes owesW pCap remBudget need capHold fundE6)

def crankHolds (dt minFundDt holdDt : Nat) (near priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : Nat) : Bool :=
  decide (dt = 0) || (near && gateRefuses dt minFundDt holdDt priceUnchanged halved trackLim fits owes owesW pCap remBudget need capHold fundE6)

/-- **L6 (`crankHoldsU_eq`)**: the statement is the signature below. -/
theorem crankHoldsU_eq (dt minFundDt holdDt : UInt64) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) :
    crankHoldsU dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe =
    crankHolds dt.toNat minFundDt.toNat holdDt.toNat nr pu ha tl ft ow owW pCap.toNat remBudget.toNat need.toNat capHold.toNat fe.toNat := by
  unfold crankHoldsU crankHolds
  rw [gateRefusesU_eq]
  have : (dt == 0) = decide (dt.toNat = 0) := by
    by_cases h : dt = 0
    · subst h; rfl
    · have : dt.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
      simp [h, this]
  rw [this]

/-- **G13 (`crank_same_slot_held`)**: the statement is the signature below. -/
theorem crank_same_slot_held (minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) :
    crankHolds 0 minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe = true := by
  simp [crankHolds]

/-- **G14 (`crankHolds_pos`)**: the statement is the signature below. -/
theorem crankHolds_pos (dt minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt) :
    crankHolds dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe =
    (nr && gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe) := by
  have : decide (dt = 0) = false := by simp; omega
  simp [crankHolds, this]

/-- **G15 (`crankHolds_near`)**: statement and premises: spec §Theorems G15. -/
theorem crankHolds_near (dt minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt)
    (hh : crankHolds dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe = true) : nr = true := by
  rw [crankHolds_pos dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe h] at hh
  simp only [Bool.and_eq_true] at hh; exact hh.1

/-- **G15b (`crankHolds_far_lands`)**: the statement is the signature below. -/
theorem crankHolds_far_lands (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt) :
    crankHolds dt minFundDt holdDt false pu ha tl ft ow owW pCap remBudget need capHold fe = false := by
  rw [crankHolds_pos dt minFundDt holdDt false pu ha tl ft ow owW pCap remBudget need capHold fe h]; simp

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_FRLY) PErr.invalidMagic
  -- a cfg whose version byte is not `RELAY_VERSION` is refused (`cfgMismatch` 968, e2e VER1)
  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == RELAY_VERSION) RErr.cfgMismatch

/-- The source types this relay registers and serves: Pyth only (`notPinnable`); `ci/check-identity-rule.sh` compares the launcher's accepted set. -/
def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2

/-- The source types `InitRelay` and `Crank` take: Pyth through the root's list, PushFeed through `readPush` and `checkPushPins`. -/
def relayServesType (t : UInt8) : Bool := relayAcceptsType t || t == SRC_PUSH

theorem relayAcceptsType_iff (t : UInt8) : relayAcceptsType t = true ↔ t = OracleAdapter.FEED_PYTH_V2 := by
  simp [relayAcceptsType]

/-- A source reading as Toly's own parser sees it (`OldOracle.parseOracleFeed`, unmodified). -/
def readSource (cData : Ptr) (source : AccountView) (allowStale : Bool) (curSlot curTs : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let st ← loadU8 cData CfgOff.sourceType
  -- Pyth only (`notPinnable`)
  SolanaM.require (relayAcceptsType st) RErr.notPinnable
  let pin := !(← keyIsZero (cData + CfgOff.sourceFeedId))
  OldOracle.parseOracleFeed source
    (cData + CfgOff.sourceAccount) (cData + CfgOff.sourceOwner) (cData + CfgOff.sourceFeedId)
    st pin allowStale (← loadU64 cData CfgOff.maxSourceAge) curSlot curTs

/-- The limited price of the PushFeed feed that this relay is bound to. The account must be the bound one, owned by the bound program, a live
    feed of the bound set. -/
@[noinline] def readPush (cData : Ptr) (source : AccountView) : SolanaM UInt64 := do
  requireKeyEq (AccountView.keyPtr source) (cData + CfgOff.sourceAccount) RErr.sourceMismatch
  requireKeyEq (AccountView.ownerPtr source) (cData + CfgOff.sourceOwner) RErr.sourceMismatch
  SolanaM.require ((← AccountView.dataLen source) == PushFeed.FeedOff.size) RErr.badSource
  let fd := AccountView.dataPtr source
  SolanaM.require ((← loadU32 fd OracleAdapter.FeedOff.magic) == PushFeed.MAGIC_PFR2) RErr.badSource
  SolanaM.require ((← loadU32 fd PushFeed.FeedOff.magic2) == PushFeed.MAGIC_PFDA) RErr.badSource
  requireKeyEq (fd + PushFeed.FeedOff.set) (cData + CfgOff.sourceFeedId) RErr.sourceDrift
  let lim ← loadU64 fd PushFeed.FeedOff.limPrice
  SolanaM.require (lim > 0 && lim <= MAX_PRICE) RErr.badSource
  return lim

/-- **Does the price of our pushers count?** The one place where this is decided, for the relay, which moves the mark on it, and for the controller, which closes
    seats at it. 0: yes. 1: there is none, 2: it is older than `age` slots or `age` seconds, 3: it is unsure. The seconds are those of the slot in which the pushers
    agreed (`PushFeed.aggregateFeed`): on 6 Feb 2024 mainnet stood still for five hours, and then a price from before was one slot old. -/
@[noinline] def pushState (cData fd curSlot curTs age : UInt64) : SolanaM UInt64 := do
  let raw ← loadU64 fd OracleAdapter.FeedOff.price
  let pub ← loadU64 fd OracleAdapter.FeedOff.publishSlot
  if raw == 0 then return 1
  if raw > MAX_PRICE then return 1
  if pub > curSlot then return 1
  if curSlot - pub > age then return 2
  if curTs > (← loadU64 fd PushFeed.FeedOff.aggTime) + age then return 2
  if (← loadU64 fd OracleAdapter.FeedOff.conf) > (← mulDiv64 raw (← loadU64 cData CfgOff.maxConfBps) BPS_DEN) then return 3
  return 0

/-- The error for each answer of `pushState`. -/
def stateErr (r : UInt64) : UInt64 := if r == 1 then RErr.badSource else if r == 2 then OracleAdapter.OErr.feedStale else RErr.wideConf

/-- The feed has a price that counts, at most `maxSourceAge` old. -/
@[noinline] def checkPushFresh (cData fd : Ptr) (curSlot curTs : UInt64) : SolanaM Unit := do
  let r ← pushState cData fd curSlot curTs (← loadU64 cData CfgOff.maxSourceAge)
  SolanaM.require (r == 0) (stateErr r)

/-- `InitRelay`: the feed belongs to the PushFeed program and the pusher set that the root names, and only the root's registrar can halt the
    relay. (A creator that could halt it could stop a falling price, and end the market at the old one.) The root knows the controller, else `Crank` could not
    ask whether a pool is at its stop. -/
@[noinline] def checkPushPins (cData root guardianKey : Ptr) : SolanaM Unit := do
  requireKeyEq guardianKey (root + RootOff.registrar) RErr.userTerms
  SolanaM.require (!(← keyIsZero (root + RootOff.pushProg)) && !(← keyIsZero (root + RootOff.pushSet))) RErr.notRegistered
  requireKeyEq (cData + CfgOff.sourceOwner) (root + RootOff.pushProg) RErr.notRegistered
  requireKeyEq (cData + CfgOff.sourceFeedId) (root + RootOff.pushSet) RErr.notRegistered
  SolanaM.require (!(← keyIsZero (root + RootOff.control))) RErr.notRegistered

/-- What the pool of a user's market can lose while the price stands still. Funding has no base rate, so only trades set it, it fades, and it has a low limit: with a base rate
    or a premium that stays, whoever holds the side that is paid takes money from the pool for ever, and the pool's loss book does not count it. And a position's least margin is small: a pool with less than
    that could not take over the last seats (`PoolOrders.carries`), and its money would stay in. Core never changes these terms. -/
@[noinline] def checkUserFunding (mData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 mData MktOff.minMm) <= USER_MAX_MIN_MM) RErr.userTerms
  let f ← loadU64 mData MktOff.fundingCfg
  if f == 0 then return ()
  let fade := f >>> 48
  SolanaM.require ((f &&& 0xFFFF) == 0 && fade >= 1 && fade <= USER_MAX_FADE) RErr.userTerms

/-- What op 22 may take from a seat that is under its margin, for the pool. Core's own bound is the least margin: with one of 97 % a fee of 88 % passed, and a seat that had lost 2.4 % of its position
    kept a tenth of its money (council of 30 Dec, F2). -/
@[noinline] def checkUserLiqFee (mData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 mData MktOff.liqFeeBps) <= USER_MAX_LIQ_FEE) RErr.userTerms

/-- And what a price far from the mark may take from it. Under the least margin at the mark op 22 closes a seat at the source's price, however far off that is, and at most at what the seat has left
    (`PoolOrders.isUnder`, `underNear`; from a day after the end of a locked pool on at most 1 % from the mark, `duePx`). That is less than the least margin, so this is the bound: with one of 97 % a seat lost half of its position to one price 50 % off (council of 31 Dec, N1). -/
@[noinline] def checkUserMm (mData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 mData MktOff.mmBps) <= USER_MAX_MM_BPS) RErr.userTerms

/-- The terms of a user's market. `InitRelay` asks for them, and so does the RiskController when it makes the pool (`userPool`): then no pool is born locked on a market whose relay
    is of an older version of this program and took other terms. -/
@[noinline] def checkUserTerms (mData : Ptr) : SolanaM Unit := do
  SolanaM.require (userTermsU (← loadU64 mData MktOff.maxMoveBps) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.mmBps)
    (← loadU64 mData MktOff.maxStaleness) (← loadU64 mData MktOff.fundingCfg)) RErr.userTerms
  checkUserLiqFee mData
  checkUserMm mData
  checkUserFunding mData

/-- `InitRelay`: the market has the user terms, and its open-interest limit at the price of now is inside the feed's `capUsd`. Neither the
    market's limit nor the feed's cap can be raised by the market's creator. -/
@[noinline] def checkUserMarket (mData fd : Ptr) (lim : UInt64) : SolanaM Unit := do
  checkUserTerms mData
  let most ← mulDiv64Ceil (← loadU64 mData MktOff.maxOi) lim POS_SCALE
  SolanaM.require (most <= (← loadU64 fd PushFeed.FeedOff.capUsd)) RErr.oiCap

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`: the 3-seed `[tag, key, bump]` PDA check
    (Toly's `RewardModule.verifyRewAuthPda` / `EwmaOracle.verifyEwoPda`). A digest comparison; the off-curve test is not done. -/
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

def holdDtOf (maxStal : UInt64) : UInt64 :=
  let w := maxStal >>> 3
  let w := if w < 1 then 1 else w
  if maxStal > w then maxStal - w else 0

def HOLD_TOL_SLOTS : UInt64 := 300

def holdHznOf (maxStal : UInt64) : UInt64 :=
  let w := maxStal >>> 3
  let w := if w < 1 then 1 else w
  let h := maxStal >>> 1
  let t := if h < HOLD_TOL_SLOTS then h else HOLD_TOL_SLOTS
  let w := if w < t then t else w
  if maxStal > w then maxStal - w else 0

theorem ite_lt_toNat_max (a b : UInt64) : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega

/-- **L9 (`holdHznOf_eq`)**: the statement is the signature below. -/
theorem holdHznOf_eq (ms : UInt64) : (holdHznOf ms).toNat = holdHznNat ms.toNat := by
  have h3 : (ms >>> 3).toNat = ms.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : (ms >>> 1).toNat = ms.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hT : HOLD_TOL_SLOTS.toNat = 300 := by decide
  have e1 := ite_lt_toNat_max (ms >>> 3) (1 : UInt64)
  have e2 := ite_lt_toNat (ms >>> 1) HOLD_TOL_SLOTS
  unfold holdHznOf holdHznNat HOLD_TOL_NAT
  dsimp only
  generalize (if ms >>> 3 < (1 : UInt64) then (1 : UInt64) else ms >>> 3) = w1 at *
  generalize (if ms >>> 1 < HOLD_TOL_SLOTS then ms >>> 1 else HOLD_TOL_SLOTS) = t at *
  have e3 := ite_lt_toNat_max w1 t
  generalize (if w1 < t then t else w1) = w2 at *
  simp only [UInt64.toNat_one] at e1
  rw [h3] at e1; rw [h1, hT] at e2
  split
  · rename_i h; have h' : w2.toNat < ms.toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  · rename_i h; have h' : ¬ w2.toNat < ms.toNat := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
    simp; omega

/-- THE relay root: owned by this program, `RootOff.size` bytes, magic "FRRT". -/
-- repin: @[noinline] (attribute only): inlined, its dead error block cleared the constant facts RetireSource's later compare needs
@[noinline] def checkRoot (root : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr root) progId) RErr.badRoot
  SolanaM.require ((← AccountView.dataLen root) == RootOff.size) RErr.badRoot
  let g := AccountView.dataPtr root
  SolanaM.require ((← loadU32 g RootOff.magic) == MAGIC_FRRT) RErr.badRoot
  return g

/-- Source identity state: 0 while the live source matches the identity its root entry `e` recorded, 1 otherwise (Launcher v8 `ctlState`).
    For Pyth it compares the owner, the discriminator / size and the feed id. -/
@[noinline] def ctlState (src : AccountView) (ftype : UInt8) (e : Ptr) : SolanaM UInt64 := do
  if !(← pubkeyEq (AccountView.ownerPtr src) (e + EntOff.feedOwner)) then return 1
  let dLen ← AccountView.dataLen src
  let fData := AccountView.dataPtr src
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    if dLen < OracleAdapter.PythOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_PYTH_V2 then return 1
    if !(← pubkeyEq (fData + OracleAdapter.PythOff.feedId) (e + EntOff.feedId)) then return 1
    return 0
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    if dLen < OracleAdapter.ChainlinkOff.headerTotal then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_CHAINLINK then return 1
    if !(← pubkeyEq (fData + CL_OWNER) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + CL_WRITER) (e + EntOff.ctl2)) then return 1
    return 0
  else
    if dLen < OracleAdapter.SwitchboardOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_SWITCHBOARD then return 1
    if !(← pubkeyEq (fData + SB_AUTHORITY) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + SB_FEEDHASH) (e + EntOff.ctl2)) then return 1
    return 0

/-- The cfg's source is root entry `cfg.rootIdx` (`notRegistered` 976); the entry is live (`sourceRetired` 977); the source's controller
    matches the registration (`sourceDrift` 978). `InitRelay`, `Push` and `Crank` call it. -/
@[noinline] def checkSourceIdentity (cData : Ptr) (source root : AccountView) (progId : Ptr) : SolanaM Unit := do
  let g ← checkRoot root progId
  let idx := (← loadU8 cData CfgOff.rootIdx).toUInt64
  SolanaM.require (idx < (← loadU64 g RootOff.count)) RErr.notRegistered
  let e := g + RootOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr source) (cData + CfgOff.sourceAccount) RErr.notRegistered
  requireKeyEq (e + EntOff.feedAccount) (cData + CfgOff.sourceAccount) RErr.notRegistered
  requireKeyEq (e + EntOff.feedOwner) (cData + CfgOff.sourceOwner) RErr.notRegistered
  let st ← loadU8 cData CfgOff.sourceType
  -- Pyth only (`notPinnable`)
  SolanaM.require (relayAcceptsType st) RErr.notPinnable
  SolanaM.require ((← loadU8 e EntOff.feedType) == st) RErr.notRegistered
  if st == OracleAdapter.FEED_PYTH_V2 then
    requireKeyEq (e + EntOff.feedId) (cData + CfgOff.sourceFeedId) RErr.notRegistered
  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.sourceRetired
  SolanaM.require ((← ctlState source st e) == 0) RErr.sourceDrift

/-- `*expectPtr` is the Pyth push-oracle price-feed PDA `[shard u16 LE, feedId, bump]` under `progPtr` (copy of Launcher v8
    `verifyPushPda`; Toly, percolator-cli src/lean/pyth.ts:62-66). A keypair `PriceUpdateV2` is refused (`notPushFeed` 979,
    e2e ID2.pyth-keypair-not-registrable). A digest comparison, like `verifyPda3`. -/
@[noinline] def verifyPushPda (shard : UInt16) (fidPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU16 buf 0  shard
  storeU8  buf 2  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  2
  storeU64 vec 16 fidPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 2); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) RErr.notPushFeed

/-- `p` holds the BPF upgradeable loader id (copy of Launcher v5). -/
def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

/-- `authority` signs and is the upgrade authority of THIS program (copy of Launcher v5 `requireUpgradeAuthority`). -/
def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) RErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) RErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) RErr.notUpgradeAuth
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) RErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) RErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen programData) >= 45) RErr.notUpgradeAuth
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) RErr.notUpgradeAuth
  SolanaM.require ((← loadU8 pd 12) == 1) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) RErr.notUpgradeAuth

/-- The canonical root PDA `["frrt"]` must equal `rootKey`; returns its bump. -/
-- repin: returns the canonical bump widened to UInt64 (was `SolanaM UInt8`; the caller narrows it back with `.toUInt8`, same byte):
-- lean-svm's strict replay has no 8-bit mask fact for a UInt8 that leaves a fallible helper, so `bump.toUInt64` in the caller was rejected
@[noinline] def rootCanonBump (progId rootKey : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 72
  storeU32 buf 0 TAG_FRRT
  let seeds := buf + 8
  storeU64 seeds 0 buf; storeU64 seeds 8 4
  let out := buf + 24
  let bumpPtr := buf + 56
  let rc ← tryFindProgramAddress seeds 1 progId out bumpPtr
  SolanaM.require (rc == 0) RErr.badRoot
  SolanaM.require (← pubkeyEq out rootKey) RErr.badRoot
  return (← loadU8 bumpPtr 0).toUInt64

/-- One system CPI on the root PDA, signed with `["frrt", bump]`: `kind` 0 = CreateAccount(payer → root, ROOT_RENT, RootOff.size,
    owner = this program), 8 = Allocate(RootOff.size), 1 = Assign(this program) (RiskController `recSystemCpi` shape). -/
@[noinline] def rootSystemCpi (sysProg payer root : AccountView) (progId : Ptr) (bump : UInt8) (kind : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 304
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 240
  let signersArr ← writePdaSigner2 sbuf TAG_FRRT bump
  if kind == 0 then
    storeU32 data 0 0
    storeU64 data 4 ROOT_RENT
    storeU64 data 12 RootOff.size
    pubkeyCopy (data + 20) progId
    writeMeta metas        payer 1 1
    writeMeta (metas + 16) root  1 1
    writeAccountInfo infos        payer
    writeAccountInfo (infos + 56) root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
    let rc ← sysInvokeSignedC buf infos 2 signersArr 1
    SolanaM.require (rc == 0) rc
  else
    if kind == 8 then
      storeU32 data 0 8
      storeU64 data 4 RootOff.size
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas root 1 1
    writeAccountInfo infos root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

/-- No entry `i ∈ [i0, count)` of the root at `g` lists the source account `keyPtr`. -/
def rootDupLoop (g keyPtr : Ptr) (count i : UInt64) : SolanaM Unit := do
  if h : i >= count then
    return ()
  else
    let e := g + RootOff.entries + i * EntOff.size
    SolanaM.require (!(← pubkeyEq (e + EntOff.feedAccount) keyPtr)) RErr.badRoot
    rootDupLoop g keyPtr count (i + 1)
termination_by (count - i).toNat
decreasing_by
  have hlt : i.toNat < count.toNat := by
    have : ¬ (i >= count) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (count - (i + 1)).toNat < (count - i).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-! ### Instructions -/

/-- `Crank`, source type 4: the limited price, only while the quorum price is fresh. -/
@[noinline] def crankPush (cData : Ptr) (source : AccountView) (curSlot curTs : UInt64) : SolanaM UInt64 := do
  let lim ← readPush cData source
  checkPushFresh cData (AccountView.dataPtr source) curSlot curTs
  return lim

/-! ### A user's market: the mark waits for the closes of its pool, and it never runs -/

/-- What the mark goes towards. While there are positions (`empty` = 0): the price `raw` that the pushers agree on, at the mark's own speed (`paceRoomU`). The feed's
    limited price `lim` goes on while the mark waits, so when the token has come back it is far away for minutes, and the mark would go there. In an empty market: the
    limited price, since the mark goes there in one step, but never past `raw`. A market without a mark takes the limited price as it is. -/
def aimU (mark lim raw empty : UInt64) : UInt64 :=
  if empty == 0 then raw
  else if mark == 0 then lim
  else
    let lo := if mark < raw then mark else raw
    let hi := if mark < raw then raw else mark
    if lim < lo then lo else if hi < lim then hi else lim

/-- `aimU` with the price of the feed `fd` that the pushers agree on. -/
@[noinline] def pushAim (fd : Ptr) (mark lim empty : UInt64) : SolanaM UInt64 := do
  return aimU mark lim (← loadU64 fd OracleAdapter.FeedOff.price) empty

/-- **Only an agreement of the pushers pays for a move of the mark**, each of them once (`paceAgg`). The crank that sees it pays a 1500th of the mark for each slot since the
    crank that paid before (`paceSlot`), 25 slots at most. Both ends are slots of cranks, not of posts: so in any time the mark is paid for no more slots than went by, and 25
    (`window_pays`). Counted from post to post, an old agreement and a new one three slots later paid 25 slots each (aw8-c43-b). What is not used stays only while the mark is
    still on its way (Core takes at most `maxMoveBps` a crank), 25 slots' worth at most;
    when the mark is where it should be the rest is lost. So there is nothing beside the mark that goes on while the mark stands: not in a quiet market, not while the pushers
    are silent or disagree, and after a wait it is 25 slots' worth at most as well. Why 25: with a pause before, and then a step in every slot of the 150 in which a keeper must
    come, a seat above its line (`lineBps`, 12.5 %) is not broke: 1.00067^150 * (1 + 25/1500) < 1.125. That counts one payment from before; the rest of a still earlier one, which
    no crank has used, comes on top if op 22 is sent before the crank, or while the mark waits, since a crank then spends nothing: 13.29 and 13.40 % in 150 slots at most were found
    (12.28 % if the look closes the winners and cranks first), and the rule allows 14.3 %: a whole rest and a whole payment. -/
def PAY_SLOTS : UInt64 := 25
def PACE_DIV  : UInt64 := 1500

/-- The slots that a new agreement pays for at a crank in slot `now`, when the crank that paid before was in slot `seen`. -/
def paidU (now seen : UInt64) : UInt64 :=
  if now <= seen then 0 else if now - seen < PAY_SLOTS then now - seen else PAY_SLOTS

/-- `paidU` if the pushers have agreed anew since the last payment, else nothing. -/
@[noinline] def paidNow (cData fd : Ptr) (now : UInt64) : SolanaM UInt64 := do
  if (← loadU64 fd PushFeed.FeedOff.aggCount).toUInt32 == (← loadU32 cData CfgOff.paceAgg) then return 0
  return paidU now (← loadU64 cData CfgOff.paceSlot)

/-- The feed's agreement is paid for in slot `now`. -/
@[noinline] def paceSeen (cData fd : Ptr) (now : UInt64) : SolanaM Unit := do
  storeU64 cData CfgOff.paceSlot now
  storeU32 cData CfgOff.paceAgg (← loadU64 fd PushFeed.FeedOff.aggCount).toUInt32

/-- How far the mark may go now, in 1500ths of a price unit: the rest of the payment before and the new one, together no more than one full payment. -/
def paceRoomU (mark left paid : UInt64) : UInt64 :=
  let most := mark * PAY_SLOTS + PACE_DIV
  if left < most then (if left + mark * paid < most then left + mark * paid else most) else most

/-- What stays of `room` when the mark has gone `went` units and is `gap` units from the agreed price: all while it is on its way; the part of one unit when it has arrived
    (0.05 % count as arrived, as for `HOLD_DIST_BPS`). Without that part a price of 300 units would never move. -/
def restU (room went gap np : UInt64) : UInt64 :=
  let rest := if went * PACE_DIV < room then room - went * PACE_DIV else 0
  if gap * 2000 <= np then rest % PACE_DIV else rest

/-- From `mark` towards `target`, by `room` at most. -/
def towardsU (mark target room : UInt64) : UInt64 :=
  if mark < target then (if target - mark < room then target else mark + room)
  else (if mark - target < room then target else mark - room)

/-- The room of now; `paid`: `paidNow`. -/
@[noinline] def paceRoom (cData : Ptr) (mark paid : UInt64) : SolanaM UInt64 := do
  return paceRoomU mark (← loadU64 cData CfgOff.paceLeft) paid

/-- The pool of the market: the controller's config, of the program that the root names, and the portfolio that it names. A market of our Launcher takes one config, its
    creator's, and in a closed dex only this program makes positions. The key alone does not say which market it is: a creator can close one and make another with the same
    key, and the pool of the first holds nothing in the second. So the dex and the number are compared as well (`checkBoundMkt`). Whoever leaves these accounts out names a market without a pool (`handleCrank` refuses that
    while there are positions). A pool from before the priced
    orders is refused: it has no loss book, so it would never wait. Answers whether the mark waits (`markWaits`). -/
@[noinline] def poolHolds (mkt root : AccountView) (progId : Ptr) (now target : UInt64) : SolanaM UInt64 := do
  let rcfg ← AccountView.nextCursor root
  let lp   ← AccountView.nextCursor rcfg
  let g ← checkRoot root progId
  let c := AccountView.dataPtr rcfg
  let m := AccountView.dataPtr mkt
  requireKeyEq (AccountView.ownerPtr rcfg) (g + RootOff.control) RErr.noPool
  SolanaM.require ((← AccountView.dataLen rcfg) == RiskController.CfgOff.size) RErr.noPool
  SolanaM.require ((← loadU32 c RiskController.CfgOff.magic) == RiskController.MAGIC_RCFG) RErr.noPool
  SolanaM.require ((← loadU8 c RiskController.CfgOff.version) == RiskController.CFG_ORDERS) RErr.noPool
  requireKeyEq (c + RiskController.CfgOff.market) (AccountView.keyPtr mkt) RErr.noPool
  requireKeyEq (c + RiskController.CfgOff.dex) (m + MktOff.dex) RErr.noPool
  SolanaM.require ((← loadU64 c RiskController.CfgOff.marketId) == (← loadU64 m MktOff.marketId)) RErr.noPool
  requireKeyEq (c + RiskController.CfgOff.lpPfl) (AccountView.keyPtr lp) RErr.noPool
  let mark ← loadU64 m MktOff.markPrice
  if target == mark then return 0
  PoolOrders.markWaits c m (AccountView.dataPtr lp) now (if mark < target then 1 else 0)

/-- What the pushers' price `target` becomes for a user's market: the mark itself while it waits (`waits` ≠ 0), else a price that is not further away than the mark may go.
    A crank during a wait writes nothing of the pace: the agreement stays unpaid, and the crank that comes when the wait is over is paid as after any quiet time, 25 slots at
    most. Until 27 Dec it used the agreement up: whoever cranked in every slot and let one atom go after each close kept the mark still for as long as the pool was past its stop
    (aw12-c48). The rest of `handleCrank` sees a slower source, nothing else. -/
@[noinline] def pacedTarget (cData : Ptr) (mark target waits paid : UInt64) : SolanaM UInt64 := do
  if waits != 0 then
    log64 EVT_WAIT target 0 0 0
    return mark
  return towardsU mark target ((← paceRoom cData mark paid) / PACE_DIV)

/-- The mark has gone from `mark` to `np` on its way to `aim`: what stays of the room. -/
@[noinline] def paceRest (cData : Ptr) (mark np aim paid : UInt64) : SolanaM Unit := do
  let room ← paceRoom cData mark paid
  storeU64 cData CfgOff.paceLeft (restU room (if mark < np then np - mark else mark - np) (if np < aim then aim - np else np - aim) np)

/-- The agreement will not pay again. An agreement that came after a crank in the same slot was not paid (`paid` = 0) and is not used up. -/
@[noinline] def paceSpend (cData fd : Ptr) (now paid : UInt64) : SolanaM Unit := do
  if paid != 0 then paceSeen cData fd now

/-- `InitRelay`, source type 4: the feed is one that the root allows, and it has a limited price. -/
@[noinline] def initPush (cData : Ptr) (source root guardian : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  let g ← checkRoot root progId
  checkPushPins cData g (AccountView.keyPtr guardian)
  readPush cData source

/-- `InitRelay`: `checkUserMarket` with a PushFeed source; any other source refuses a market that has the user markets' marker. -/
@[noinline] def checkMarketKind (mData fd : Ptr) (lim : UInt64) (srcType : UInt8) : SolanaM Unit := do
  if srcType == SRC_PUSH then checkUserMarket mData fd lim
  else SolanaM.require ((← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS) RErr.userTerms

/-- `Crank`: the market is on the dex of the one that `InitRelay` looked at. A key and a number alone can come back, on another dex and with
    other terms. A relay from before this rule has no dex and is taken as it is. -/
@[noinline] def checkDex (cData mData : Ptr) : SolanaM Unit := do
  if !(← keyIsZero (cData + CfgOff.dex)) then requireKeyEq (mData + MktOff.dex) (cData + CfgOff.dex) RErr.marketMismatch

/-- Op 0 (`InitRelay`). Accounts (6):
    `0. cfg (W, S)` fresh 352 B owned by this program, `1. percProg`, `2. source` (the pinned source
    feed account), `3. guardian`,
    `4.` mode 0: `feed (W, S)` fresh 32 B owned by this program (Toly's Custom FEED);
         mode 1: `market` (a Core market whose `oracleAuth` is already `PDA["frly", cfg, pdaBump]`),
    `5. root` (v2: THE relay root; the source must be its live entry `rootIdx`, `checkSourceIdentity`).
    Ix data (96 B, `InitIx`). -/
def handleInitRelay (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= InitIx.size) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor percProg
  let guardian ← AccountView.nextCursor source
  let slot4    ← AccountView.nextCursor guardian
  let root     ← AccountView.nextCursor slot4
  requireNonDup cfg; requireNonDup percProg; requireNonDup source; requireNonDup guardian
  requireNonDup slot4; requireNonDup root
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  OldOracle.requireFunded cfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == 0) Err.accountAlreadyInitialized
  let sourceType    ← loadU8  ix.ptr InitIx.sourceType
  let mode          ← loadU8  ix.ptr InitIx.mode
  let pdaBump       ← loadU8  ix.ptr InitIx.pdaBump
  let maxSourceAge  ← loadU64 ix.ptr InitIx.maxSourceAge
  let maxConfBps    ← loadU64 ix.ptr InitIx.maxConfBps
  let alphaBps      ← loadU64 ix.ptr InitIx.ewmaAlphaBps
  let maxDevBps     ← loadU64 ix.ptr InitIx.ewmaMaxDevBps
  let multBps       ← loadU64 ix.ptr InitIx.multBps
  let minFundDt     ← loadU64 ix.ptr InitIx.minFundDt
  -- Source types: 1 = Pyth V2, 2 = Chainlink, 3 = Switchboard.
  SolanaM.require (sourceType == OracleAdapter.FEED_PYTH_V2 || sourceType == OracleAdapter.FEED_CHAINLINK ||
                   sourceType == OracleAdapter.FEED_SWITCHBOARD || sourceType == SRC_PUSH) RErr.badParams
  SolanaM.require (relayServesType sourceType) RErr.notPinnable
  SolanaM.require (mode <= 1) RErr.badParams
  SolanaM.require (sourceType != SRC_PUSH || userRelayU mode alphaBps maxDevBps maxSourceAge maxConfBps multBps) RErr.userTerms
  SolanaM.require (maxSourceAge >= 1 && maxSourceAge <= OracleAdapter.MAX_ORACLE_STALENESS &&
                   maxConfBps <= BPS_DEN) RErr.badParams
  SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN) RErr.badParams
  SolanaM.require (multBps <= 100 * BPS_DEN && minFundDt <= 7200) RErr.badParams
  let fidSet := !(← keyIsZero (ix.ptr + InitIx.feedId))
  SolanaM.require fidSet RErr.badParams
  SolanaM.require (!(← keyIsZero (AccountView.keyPtr guardian))) RErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  pubkeyCopy (cData + CfgOff.sourceAccount) (AccountView.keyPtr source)
  pubkeyCopy (cData + CfgOff.sourceOwner)   (AccountView.ownerPtr source)
  if fidSet then pubkeyCopy (cData + CfgOff.sourceFeedId) (ix.ptr + InitIx.feedId)
  storeU8 cData CfgOff.sourceType sourceType
  storeU64 cData CfgOff.maxSourceAge maxSourceAge
  -- Parse the source (key and owner come from the account itself); staleness is allowed here.
  let (curSlot, curTs) ← getClock
  storeU8 cData CfgOff.rootIdx (← loadU8 ix.ptr InitIx.rootIdx)
  let lim ← if sourceType == SRC_PUSH then initPush cData source root guardian progId
    else do
      let _ ← readSource cData source true curSlot curTs
      -- v2: the source is a live, unchanged entry of THE relay root (`checkSourceIdentity`)
      checkSourceIdentity cData source root progId
      pure 0
  storeU8  cData CfgOff.version RELAY_VERSION
  storeU8  cData CfgOff.mode mode
  storeU8  cData CfgOff.halt 0
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.guardian) (AccountView.keyPtr guardian)
  storeU64 cData CfgOff.maxConfBps maxConfBps
  if mode == 0 then
    let feed := slot4
    SolanaM.require (← AccountView.isSigner feed) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen feed) == OracleAdapter.FeedOff.size) Err.invalidAccountData
    OldOracle.requireFunded feed
    SolanaM.require ((← loadU32 (AccountView.dataPtr feed) OracleAdapter.FeedOff.magic) == 0)
      Err.accountAlreadyInitialized
    let fData := AccountView.dataPtr feed
    zeroWords fData 0 (OracleAdapter.FeedOff.size >>> 3)
    storeU32 fData OracleAdapter.FeedOff.magic OracleAdapter.MAGIC_FEED
    pubkeyCopy (cData + CfgOff.feed) (AccountView.keyPtr feed)
  else
    let mkt := slot4
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
    OldOracle.requireFunded mkt
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) RErr.notActive
    verifyPda3 TAG_FRLY (AccountView.keyPtr cfg) pdaBump progId (mData + MktOff.oracleAuth) RErr.badPda
    SolanaM.require (minFundDtOk minFundDt (← loadU64 mData MktOff.maxStaleness)) RErr.badParams
    SolanaM.require ((← loadU64 mData MktOff.maxMoveBps) >= 2) RErr.badParams
    checkMarketKind mData (AccountView.dataPtr source) lim sourceType
    pubkeyCopy (cData + CfgOff.market) (AccountView.keyPtr mkt)
    storeU64 cData CfgOff.marketId (← loadU64 mData MktOff.marketId)
    pubkeyCopy (cData + CfgOff.dex) (mData + MktOff.dex)
    storeU8  cData CfgOff.pdaBump pdaBump
    storeU64 cData CfgOff.ewmaAlphaBps alphaBps
    storeU64 cData CfgOff.ewmaMaxDevBps maxDevBps
    storeU64 cData CfgOff.multBps multBps
    storeU64 cData CfgOff.minFundDt minFundDt
  storeU32 cData CfgOff.magic MAGIC_FRLY
  log64 EVT_HALT 0 mode.toUInt64 0 0

/-- Op 1 (`Push`): permissionless; mode 0 only; refused while halted.
    Accounts (4): `0. cfg (W)`, `1. feed (W)`, `2. source`, `3. root` (v2). Ix data: `[1]`. -/
def handlePush (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let feed   ← AccountView.nextCursor cfg
  let source ← AccountView.nextCursor feed
  let root   ← AccountView.nextCursor source
  requireNonDup cfg; requireNonDup feed; requireNonDup source; requireNonDup root
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- Pyth only (`notPinnable`)
  SolanaM.require (relayAcceptsType (← loadU8 cData CfgOff.sourceType)) RErr.notPinnable
  SolanaM.require ((← loadU8 cData CfgOff.mode) == 0) RErr.wrongMode
  -- PH1: the halt gate runs before any read of the source and any write.
  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted
  requireKeyEq (AccountView.keyPtr feed) (cData + CfgOff.feed) RErr.feedMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen feed) == OracleAdapter.FeedOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fData OracleAdapter.FeedOff.magic) == OracleAdapter.MAGIC_FEED) PErr.invalidMagic
  let (curSlot, curTs) ← getClock
  -- PH2: price/conf are Toly's parser output for the pinned source.
  let (p, c) ← readSource cData source false curSlot curTs
  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry
  SolanaM.require (p > 0) RErr.badSource
  let maxC ← mulDiv64 p (← loadU64 cData CfgOff.maxConfBps) BPS_DEN
  SolanaM.require (c <= maxC) RErr.wideConf
  storeU64 fData OracleAdapter.FeedOff.price p
  storeU64 fData OracleAdapter.FeedOff.conf c
  storeU64 fData OracleAdapter.FeedOff.publishSlot curSlot
  storeU64 cData CfgOff.lastPushSlot curSlot
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.pushCount) 1
  storeU64 cData CfgOff.pushCount cnt
  log64 EVT_PUSH p c curSlot cnt

/-- Op 2 (`SetHalt`): guardian only. Accounts (2): `0. cfg (W)`, `1. guardian (S)`.
    Ix data (2 B): `[2, halt]`, `halt ∈ {0,1}`. Writes ONLY `cfg.halt` (PH3). -/
def handleSetHalt (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let guardian ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup guardian
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner guardian) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr guardian) (cData + CfgOff.guardian) RErr.notGuardian
  let h ← loadU8 ix.ptr 1
  SolanaM.require (h <= 1) RErr.badParams
  storeU8 cData CfgOff.halt h
  log64 EVT_HALT h.toUInt64 0 0 0



/-- Seeds `["frly", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array
    (same shape as `OracleAdapter.writeOracPdaSeeds`). -/
def writeRelaySeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_FRLY
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

@[noinline] def cpiUpdateOracle (cfg mkt relayPda percProg : AccountView)
    (newP : UInt64) (fundSign : UInt8) (fundK : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 280
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 208
  storeU8  data 0  IxOp.updateOracle
  storeU64 data 1  newP
  storeU8  data 9  fundSign
  storeU64 data 10 fundK
  writeMeta metas        mkt      1 0
  writeMeta (metas + 16) relayPda 0 1
  writeAccountInfo infos        mkt
  writeAccountInfo (infos + 56) relayPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
  let signersArr ← writeRelaySeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

def smoothSource (cData : Ptr) (rawP curSlot : UInt64) : SolanaM UInt64 := do
  let alphaBps ← loadU64 cData CfgOff.ewmaAlphaBps
  if alphaBps == 0 then return rawP
  let prevEwma  ← loadU64 cData CfgOff.ewmaPrice
  let tag := (curSlot + 1).toUInt32
  if prevEwma > 0 && (← loadU32 cData CfgOff.ewmaTag) == tag then return prevEwma
  let maxDevBps ← loadU64 cData CfgOff.ewmaMaxDevBps
  let clamped ← if maxDevBps > 0 && prevEwma > 0 then do
      let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
      if rawP > prevEwma then
        let d := rawP - prevEwma
        pure (if d > maxDev then prevEwma + maxDev else rawP)
      else
        let d := prevEwma - rawP
        pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawP)
    else pure rawP
  let next := OracleAdapter.ewmaBlendU64 prevEwma clamped alphaBps
  storeU64 cData CfgOff.ewmaPrice next
  storeU32 cData CfgOff.ewmaTag tag
  return next

def avgPremU64 (p0 dt0 S : UInt64) : SolanaM UInt64 := do
  let dt := if dt0 < 0x10000000000 then dt0 else 0x10000000000
  if S == 0 || dt == 0 then return p0
  else if dt <= S then mulDiv64 p0 (2 * S - dt) (2 * S)
  else mulDiv64 p0 S (2 * dt)

@[inline] def relayRateU64 (prem fundingCfg multBps dt : UInt64) : SolanaM (UInt8 × UInt64) := do
  let stored  := if prem == 0 then PREM_ZERO else prem
  let dead    := (fundingCfg >>> 16) &&& 0xFFFF
  let base    := fundingCfg &&& 0xFFFF
  let cap     := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let premPos := stored >= PREM_ZERO
  let premAbs := if premPos then stored - PREM_ZERO else PREM_ZERO - stored
  let premAvg ← avgPremU64 premAbs dt ((fundingCfg >>> 48) &&& 0xFFFF)
  let mag ← mulDiv64 (if premAvg > dead then premAvg - dead else 0) multBps BPS_DEN
  if premPos then
    let r := mag + base
    return (0, if r < cap then r else cap)
  else if base >= mag then
    let r := base - mag
    return (0, if r < cap then r else cap)
  else
    let r := mag - base
    return (1, if r < cap then r else cap)
def payerCharge (oi raw sent mv : UInt64) (up : Bool) : SolanaM UInt64 := do if up then (do let b ← mulDiv64Ceil oi mv raw; let n ← mulDiv64Ceil oi (mv + sent) raw; return n - b) else (do let b ← mulDiv64 oi mv raw; if mv < sent then (do let n ← mulDiv64Ceil oi (sent - mv) raw; return b + n) else (do let n ← mulDiv64 oi (mv - sent) raw; return b - n))  -- `payerCharge`: see the spec
def lossyPay (sent extra oiR rR : UInt64) : Bool := (extra + (if rR > oiR then FUND_DEN else 0)) / (FUND_DEN / 16) >= sent  -- `lossyPay`: see the spec
@[inline] def netCarry (cDir : UInt8) (cW cF : UInt64) (aDir : UInt8) (aW aF : UInt64) : SolanaM (UInt8 × UInt64 × UInt64) := do
  if cDir == aDir then
    let tot := cF + aF
    let bump : UInt64 := if tot >= FUND_DEN then 1 else 0
    return (aDir, cW + aW + bump, tot - bump * FUND_DEN)
  else
    let cGe := cW > aW || (cW == aW && cF >= aF)
    if cGe then
      if cF >= aF then return (cDir, cW - aW, cF - aF) else return (cDir, cW - aW - 1, cF + FUND_DEN - aF)
    else
      if aF >= cF then return (aDir, aW - cW, aF - cF) else return (aDir, aW - cW - 1, aF + FUND_DEN - cF)
def payerExtra (oi raw sent c : UInt64) : SolanaM UInt64 := do if c * raw - sent * oi < raw then mulDiv64Ceil (c * raw - sent * oi) FUND_DEN oi else mulDiv64 (sent * oi - c * raw) FUND_DEN oi  -- `payerExtra`: see the spec
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor mkt
  let relayPda ← AccountView.nextCursor source
  let percProg ← AccountView.nextCursor relayPda
  let root     ← AccountView.nextCursor percProg
  requireNonDup cfg; requireNonDup mkt; requireNonDup source; requireNonDup relayPda
  requireNonDup percProg; requireNonDup root
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  let srcType ← loadU8 cData CfgOff.sourceType
  SolanaM.require (relayServesType srcType) RErr.notPinnable
  SolanaM.require ((← loadU8 cData CfgOff.mode) == 1) RErr.wrongMode
  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted   -- PH1 for the oracleAuth class
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 cData CfgOff.marketId)) RErr.marketMismatch
  checkDex cData mData
  SolanaM.require (!(← AccountView.isSigner relayPda)) RErr.badPda
  verifyPda3 TAG_FRLY (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump) progId
    (AccountView.keyPtr relayPda) RErr.badPda
  requireKeyEq (mData + MktOff.oracleAuth) (AccountView.keyPtr relayPda) RErr.badPda
  -- a market that is not ACTIVE (Core Op 14 WINDDOWN, ...): the crank is a hold (success, no CPI, nothing written, EVT_HOLD with target 0
  -- and the status; e2e FR-NA1)
  let status ← loadU8 mData MktOff.status
  if status != STATUS_ACTIVE then
    log64 EVT_HOLD 0 0 0 status.toUInt64
    return

  let (curSlot, curTs) ← getClock
  -- (the certifier wants `readSource` called from here, not from a helper)
  let rawP ← if srcType == SRC_PUSH then crankPush cData source curSlot curTs
    else do
      let (p, c) ← readSource cData source false curSlot curTs
      checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry
      SolanaM.require (p > 0) RErr.badSource
      SolanaM.require (c <= (← mulDiv64 p (← loadU64 cData CfgOff.maxConfBps) BPS_DEN)) RErr.wideConf
      pure p
  let smooth ← smoothSource cData rawP curSlot

  let oldP     ← loadU64 mData MktOff.markPrice
  -- no first price below $0.01, as in Toly's adapter: at such a mark Core's step rounds to 0, so positions would freeze it
  SolanaM.require (oldP != 0 || smooth >= BPS_DEN) RErr.badSource
  let lastSlot ← loadU64 mData MktOff.lastOracleSlot
  let oiL ← loadU64 mData MktOff.oiLong
  let oiS ← loadU64 mData MktOff.oiShort
  let rL  ← loadU64 mData MktOff.rawBasisLong
  let rS  ← loadU64 mData MktOff.rawBasisShort
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let user := srcType == SRC_PUSH && !isEmpty
  -- a market of a user that has had positions asks its pool when it is empty too: Core can cut the last position away before the book has seen its loss (`wasCut`), and an empty market's mark is free
  let had ← if srcType == SRC_PUSH then loadU8 cData CfgOff.hadPool else pure 0
  let asks := user || had == 1
  if asks then SolanaM.require (n >= 8) RErr.noPool
  if user && had == 0 then storeU8 cData CfgOff.hadPool 1
  let aim ← if srcType == SRC_PUSH then pushAim (AccountView.dataPtr source) oldP smooth (if isEmpty then 1 else 0) else pure smooth
  let paid ← if srcType == SRC_PUSH then paidNow cData (AccountView.dataPtr source) curSlot else pure 0
  let waits ← if asks then poolHolds mkt root progId curSlot aim else pure 0
  let target ← if user || waits != 0 then pacedTarget cData oldP aim waits paid else pure aim
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let fundingCfg ← loadU64 mData MktOff.fundingCfg
  let dt := if curSlot > lastSlot then curSlot - lastSlot else 0

  let halved := curSlot == lastSlot + 1 && rawMaxMove > 1
  let maxAllowed ← mulDiv64 oldP (OldOracle.stepBps rawMaxMove curSlot lastSlot) BPS_DEN; if halved && !isEmpty && maxAllowed == 0 then { log64 EVT_HOLD target dt 0 0; return }  -- no room in this slot: hold (e2e FR-HD6)
  let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
  let pCap ← if dtCap == 0 then pure 0 else mulDiv64 oldP (maxFundE6 * dtCap) FUND_DEN

  let holdDt := holdHznOf (← loadU64 mData MktOff.maxStaleness)
  let holdCap := if holdDt < SLOTS_PER_8H * 10 then holdDt else SLOTS_PER_8H * 10
  let capHold ← if holdCap == 0 then pure 0 else mulDiv64 oldP (maxFundE6 * holdCap) FUND_DEN
  let carryMaxW := if capHold < CARRY_MAX_UNITS then capHold else CARRY_MAX_UNITS

  -- funding inputs: Core's premium EWMA (read before the CPI), the relay's rate, amount, direction
  let prem ← loadU64 mData MktOff.premiumEwma
  let (rSign, rate) ← relayRateU64 prem fundingCfg (← loadU64 cData CfgOff.multBps) dt
  let active := !(isEmpty || fundingCfg == 0)
  let accrues := active && rate != 0 && dtCap != 0
  let x := rate * dtCap
  let aW ← if accrues then mulDiv64 oldP x FUND_DEN else pure 0
  let aF := if accrues then oldP * x - aW * FUND_DEN else 0
  let carryRaw ← loadU64 cData CfgOff.fundCarry
  let carryIn := if active then carryRaw else 0
  let cW := carryIn / FUND_DEN
  let (oDir, oW, oF) ← netCarry (← loadU8 cData CfgOff.carrySign) cW (carryIn % FUND_DEN) rSign aW aF

  let holdCapP ← mulDiv64Ceil oldP HOLD_DIST_BPS BPS_DEN
  let (_, target', trackLim) := pricePlanU oldP target maxAllowed (unitsCeil pCap) (unitsCeil oW) holdCapP (halved && !isEmpty) isEmpty
  let maxFull ← mulDiv64 oldP rawMaxMove BPS_DEN
  let dtNext := if dtCap < SLOTS_PER_8H * 10 then dtCap + 1 else dtCap
  let pNext ← mulDiv64 oldP (maxFundE6 * dtNext) FUND_DEN
  let fits := unitsCeil pNext <= (maxFull >>> 1)
  let (np, _, _) ← OldOracle.computeCrankStep oldP target' rawMaxMove 0 0 curSlot lastSlot isEmpty
  let diff := if np >= oldP then np - oldP else oldP - np
  let remBudget ← checkedMul64 (if maxAllowed >= diff then maxAllowed - diff else 0) K_SCALE
  let maxFundDelta := if remBudget == 0 then 0 else pCap
  let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
  let whole ← OldOracle.wholeFunding oDir (if oW < fundCap then oW else fundCap) oiL oiS rL rS; let (oiP, rP) := if oDir == 0 then (oiL, rL) else (oiS, rS); let cut := !(whole == 0 || rP <= oiP || oiP == 0); let c ← (if cut then payerCharge oiP rP whole (diff * K_SCALE) (decide (np < oldP) == (oDir == 0)) else pure 0); let less := cut && c * rP - whole * oiP >= rP; let extra ← (if cut then payerExtra oiP rP whole c else pure 0); let (_, nW, nF) ← netCarry oDir oW oF (if less then oDir else if oDir == 0 then 1 else 0) (extra / FUND_DEN) (extra % FUND_DEN); let (fundK, _, carryStore) := fundSplitU nW nF whole carryMaxW
  let carryOut := if active then carryStore else 0
  let fundSign : UInt8 := if fundK == 0 then 0 else oDir

  -- gate: `gateRefusesU` (L1 `gateRefusesU_eq`). A refused crank is a hold (no Core call; e2e `*.holds-write-only-ewma`).
  -- dt = 0: `crank_same_slot_held`. dt ≥ 1: `crankHoldsU` (L6 `crankHoldsU_eq`; G15 `crankHolds_near`, spec §Theorems G15);
  -- `near` is `nearU` (L8) or `farTrackU` (L10; spec §Theorems far_hold_cost).
  -- while the mark waits funding is collected, not charged: a charge moves nothing, but Core takes one update a slot, so whoever cranked first in the slot of a close kept the mark where it was (aw14-c49)
  let minDt ← if waits != 0 then pure holdDt else loadU64 cData CfgOff.minFundDt
  let need := if oW > cW then oW - cW else 0
  let owes := oW != 0 || oF != 0
  let near := nearU oldP target holdCapP || farTrackU (halved && !isEmpty) trackLim oldP target maxAllowed maxFull holdCapP
  if crankHoldsU dt minDt holdDt near (np == oldP) (halved && !isEmpty) trackLim fits owes (oW != 0) pCap remBudget need capHold (if lossyPay fundK extra (if oDir == 0 then oiS else oiL) (if oDir == 0 then rS else rL) then 0 else fundK) then
    -- the mark is where it should be, or may not go a whole unit: the agreement is paid out. Not in the slot of another crank, else whoever cranks around every post would use the payment up
    if srcType == SRC_PUSH && dt != 0 && waits == 0 then
      paceRest cData oldP oldP aim paid
      paceSpend cData (AccountView.dataPtr source) curSlot paid
    log64 EVT_HOLD target dt need fundK
    return

  cpiUpdateOracle cfg mkt relayPda percProg np fundSign fundK (← loadU8 cData CfgOff.pdaBump)
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.crankCount) 1
  storeU64 cData CfgOff.crankCount cnt
  storeU64 cData CfgOff.fundCarry carryOut
  storeU8  cData CfgOff.carrySign (if active then oDir else 0)
  if srcType == SRC_PUSH && waits == 0 then
    paceRest cData oldP np aim paid
    paceSpend cData (AccountView.dataPtr source) curSlot paid
  storeU64 cData CfgOff.cumFundK (← checkedAdd64 (← loadU64 cData CfgOff.cumFundK) fundK)
  log64 EVT_CRANK np fundSign.toUInt64 fundK cnt

/-! ### Relay root (fix round 3) -/

namespace RootIx
  def size        : UInt64 := 168
  def registrar   : UInt64 := 8
  def pythPushProg : UInt64 := 40
  def ownerPyth   : UInt64 := 72
  def ownerChainlink : UInt64 := 104
  def ownerSwitchboard : UInt64 := 136
end RootIx

theorem root_ix_layout_valid : RootIx.ownerSwitchboard + 32 = RootIx.size := by decide

/-- Write the root header (after the account became ours). Entries are already zero (fresh allocation). -/
def initRootData (g ix : Ptr) (bump : UInt8) : SolanaM Unit := do
  zeroWords g 0 (RootOff.entries >>> 3)
  storeU8  g RootOff.version 1
  storeU8  g RootOff.bump bump
  pubkeyCopy (g + RootOff.registrar) (ix + RootIx.registrar)
  pubkeyCopy (g + RootOff.pythPushProg) (ix + RootIx.pythPushProg)
  pubkeyCopy (g + RootOff.ownerPyth) (ix + RootIx.ownerPyth)
  pubkeyCopy (g + RootOff.ownerChainlink) (ix + RootIx.ownerChainlink)
  pubkeyCopy (g + RootOff.ownerSwitchboard) (ix + RootIx.ownerSwitchboard)
  storeU32 g RootOff.magic MAGIC_FRRT

/-- Op 4 (`InitRoot`): create THE relay root, the canonical PDA `["frrt"]` of this program, signed by this program's upgrade authority.
    Accounts (5): `0. root (W)`, `1. upgrade authority (S, W; pays rent)`, `2. systemProgram`, `3. this program`, `4. its programData`.
    Ix data (168 B): `[4, pad×7, registrar, pythPushProg, ownerPyth, ownerChainlink, ownerSwitchboard]` (a zero owner disables that
    source type; zero `pythPushProg` disables Pyth). One system CPI per call (RiskController `InitRec`): a fresh address is created in one
    call; a pre-funded address is Allocated in a first call and Assigned + written in a second. -/
def handleInitRoot (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= RootIx.size) Err.invalidInstructionData
  let auth    ← AccountView.nextCursor root
  let sysProg ← AccountView.nextCursor auth
  let progAcc ← AccountView.nextCursor sysProg
  let pdata   ← AccountView.nextCursor progAcc
  requireNonDup root; requireNonDup auth; requireNonDup sysProg; requireNonDup progAcc; requireNonDup pdata
  requireUpgradeAuthority progAcc pdata auth progId
  let payer := auth
  SolanaM.require (!(← keyIsZero (ix.ptr + RootIx.registrar))) RErr.badParams
  let bumpW ← rootCanonBump progId (AccountView.keyPtr root)
  let bump := bumpW.toUInt8
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.ownerPtr root) progId)) Err.accountAlreadyInitialized
  checkSystemProg sysProg
  let g := AccountView.dataPtr root
  if (← AccountView.lamports root) == 0 then
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    rootSystemCpi sysProg payer root progId bump 0
    initRootData g ix.ptr bump
    log64 EVT_ROOT bumpW 0 0 0
  else if (← AccountView.dataLen root) == 0 then
    rootSystemCpi sysProg payer root progId bump 8
  else
    SolanaM.require ((← AccountView.dataLen root) == RootOff.size) RErr.badRoot
    rootSystemCpi sysProg payer root progId bump 1
    initRootData g ix.ptr bump
    log64 EVT_ROOT bumpW 1 0 0

/-- Op 5 (`RegisterSource`): the root's `registrar` adds one source account (launcher v8 `RegisterFeed` rule: Pyth push feeds only,
    `notPinnable` otherwise). The account is owned by the root's owner program for its type, has that type's format, and is not listed yet:
    - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard, its feed_id]` under `root.pythPushProg`
    (`verifyPushPda`); the entry keeps the feed id and shard.
    Chainlink and Switchboard are refused (`notPinnable` 981, fix round 4); the format branches below are unreachable.
    Accounts (3): `0. root (W)`, `1. registrar (S)`, `2. source`. Ix data (5 B): `[5, sourceType:u8, shard:u16 LE, pdaBump:u8]` (shard and bump only for Pyth). -/
def handleRegisterSource (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 5) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  let feed      ← AccountView.nextCursor registrar
  requireNonDup root; requireNonDup registrar; requireNonDup feed
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  let count ← loadU64 g RootOff.count
  SolanaM.require (count < ROOT_MAX) RErr.badRoot
  rootDupLoop g (AccountView.keyPtr feed) count 0
  let ftype ← loadU8 ix.ptr 1
  let ownerOff : UInt64 :=
    if ftype == OracleAdapter.FEED_PYTH_V2 then RootOff.ownerPyth
    else if ftype == OracleAdapter.FEED_CHAINLINK then RootOff.ownerChainlink
    else if ftype == OracleAdapter.FEED_SWITCHBOARD then RootOff.ownerSwitchboard
    else 0
  SolanaM.require (ownerOff != 0) RErr.badParams
  -- Pyth only (`notPinnable`)
  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable
  SolanaM.require (!(← keyIsZero (g + ownerOff))) RErr.badRoot
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) (g + ownerOff)) RErr.badRoot
  let e := g + RootOff.entries + count * EntOff.size
  zeroWords e 0 (EntOff.size >>> 3)
  pubkeyCopy (e + EntOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) RErr.badRoot
    SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) RErr.badRoot
    let fid := fData + OracleAdapter.PythOff.feedId
    SolanaM.require (!(← keyIsZero fid)) RErr.badRoot
    SolanaM.require (!(← keyIsZero (g + RootOff.pythPushProg))) RErr.notPushFeed
    let shard ← loadU16 ix.ptr 2
    verifyPushPda shard fid (← loadU8 ix.ptr 4) (g + RootOff.pythPushProg) (AccountView.keyPtr feed)
    pubkeyCopy (e + EntOff.feedId) fid
    storeU16 e EntOff.shard shard
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    SolanaM.require (dLen >= OracleAdapter.ChainlinkOff.headerTotal + OracleAdapter.ChainlinkOff.entrySize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_CHAINLINK) RErr.badRoot
    SolanaM.require ((← loadU8 fData OracleAdapter.ChainlinkOff.version) == 2) RErr.badRoot
    pubkeyCopy (e + EntOff.ctl1) (fData + CL_OWNER)
    pubkeyCopy (e + EntOff.ctl2) (fData + CL_WRITER)
  else
    SolanaM.require (dLen >= OracleAdapter.SwitchboardOff.minSize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_SWITCHBOARD) RErr.badRoot
    pubkeyCopy (e + EntOff.ctl1) (fData + SB_AUTHORITY)
    pubkeyCopy (e + EntOff.ctl2) (fData + SB_FEEDHASH)
  storeU8  e EntOff.feedType ftype
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getClock).1
  storeU64 g RootOff.count (count + 1)
  log64 EVT_REGISTER count ftype.toUInt64 0 0

/-- Op 6 (`RetireSource`): the registrar retires root entry `idx` (`rootDupLoop` rejects registering it again).
    A relay on it refuses (`sourceRetired` 977) at its next Push, or Crank on an ACTIVE market.
    Accounts (2): `0. root (W)`, `1. registrar (S)`. Ix data (2 B): `[6, idx:u8]`. -/
def handleRetireSource (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  requireNonDup root; requireNonDup registrar
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RootOff.count)) RErr.badRoot
  let e := g + RootOff.entries + idx * EntOff.size
  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.badRoot
  storeU8 e EntOff.status 2
  log64 EVT_RETIRE idx 0 0 0

/-- Op 7 (`SetPush`): the registrar names the PushFeed program and the pusher set for new relays of source type 4 (both zero: none). A relay
    keeps the program and the set it was made with, so this never moves an existing market to other pushers.
    Accounts (2): `0. root (W)`, `1. registrar (S)`. Ix data (72 B): `[7, pad×7, pushProg, pushSet]`. -/
def handleSetPush (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 72) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  requireNonDup root; requireNonDup registrar
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  pubkeyCopy (g + RootOff.pushProg) (ix.ptr + 8)
  pubkeyCopy (g + RootOff.pushSet) (ix.ptr + 40)
  log64 EVT_SETPUSH 0 0 0 0

/-- Op 8 (`SetControl`): the registrar names our RiskController, whose pools `Crank` of a user's market looks at. Once: it counts for the markets that are there
    already, so with another program the registrar could let their marks run past the closes of their pools.
    Accounts (2): `0. root (W)`, `1. registrar (S)`. Ix data (40 B): `[8, pad×7, program]`. -/
def handleSetControl (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 40) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  requireNonDup root; requireNonDup registrar
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  SolanaM.require (← keyIsZero (g + RootOff.control)) RErr.badRoot
  SolanaM.require (!(← keyIsZero (ix.ptr + 8))) RErr.badParams
  pubkeyCopy (g + RootOff.control) (ix.ptr + 8)
  log64 EVT_SETPUSH 1 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitRelay input
  else if op == 1 then handlePush input
  else if op == 2 then handleSetHalt input
  else if op == 3 then handleCrank input
  else if op == 4 then handleInitRoot input
  else if op == 5 then handleRegisterSource input
  else if op == 6 then handleRetireSource input
  else if op == 7 then handleSetPush input
  else if op == 8 then handleSetControl input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.FeedRelay
