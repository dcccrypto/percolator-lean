/-
  Companions.LongTailVault (LTV) v1
  The creator-junior / senior waterfall over the RiskController-owned long-tail LP portfolio, as a thin
  companion over UNMODIFIED Toly Core (`percolator-lean` d8dee78). Spec: ~/orch-lab/kb/lean/specs/risk-v22.md §5.2.

  What it does (and what it does NOT do):
  - The LP capital is a Core portfolio owned by the RiskController PDA (RC v1, `Companions/RiskController.lean`).
    RC lets only its `lpAuth` withdraw (`handleLpWithdraw`); this program's PDA `ltvPda = PDA["pltv", cfg, bump]`
    IS that `lpAuth` (InitVault checks it), so the ONLY way capital leaves the LP is through the waterfall below.
  - Deposits are plain Core Op 6 into the LP portfolio, signed by the depositor (Core's deposit is permissionless,
    `Core/VaultOps.lean:36-58`); the LTV measures the delta of `lp.capital` and books claims.
  - V (vault value) = `lp.capital + lp.totalLockedMm` read live from Core (same notion as RC's `C_m`).
    Senior value `min(V, C)`, junior value `V - min(V, C)` (v2.2 `vault_lp_v18.rs:80`): the creator junior absorbs
    every loss first, gains above `C` accrue to the junior.
  - Shares are receipt accounts (`ShareAcct`, program-owned), not an SPL mint: nothing on the money path needs a token CPI.

  Instructions (1-byte opcode), error band 1040-1059, events 161-169:
  0 InitVault      `[cfg(W,S fresh 320 B), payer(S), percProg, dex, mkt, lpPfl, rcProg, rcfg, ltvPda]`
                   data `[0, bump, allowOutside, pad5, cooldown@8, floorBps@16, minJunior@24, juniorOwner@32(32)]` (64 B)
  1 DepositSenior  `[cfg(W), holder(W; fresh 128 B signs on first use), depositor(S), depositorTok(W), percProg, dex(W), lpPfl(W),
                    mint, vaultPda(W), tokProg]`, data `[1, pad7, amount@8]`
  2 DepositJunior  `[cfg(W), juniorOwner(S), tok(W), percProg, dex(W), lpPfl(W), mint, vaultPda(W), tokProg]`, data `[2, pad7, amount@8]`
  3 RequestRedeem  `[cfg(W), holder(W), owner(S), lpPfl]`, data `[3, pad7, shares@8]`
  4 CancelRedeem   `[cfg(W), holder(W), owner(S)]`, data `[4]`
  5 ExecRedeem     `[cfg(W), holder(W), owner(S), ltvPda, rcProg, rcfg, percProg, dex(W), lpPfl(W), destTok(W), mint, vaultPda(W), tokProg, mkt]`, data `[5]`
  6 WithdrawJunior `[cfg(W), juniorOwner(S), ltvPda, rcProg, rcfg, percProg, dex(W), lpPfl(W), destTok(W), mint, vaultPda(W), tokProg, mkt]`, data `[6, pad7, amount@8]`
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels

namespace Companions.Variants.LtvSeniorFirst

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_LTV   : UInt32 := 0x56544C50 -- "PLTV"
def MAGIC_SHARE : UInt32 := 0x48534C50 -- "PLSH"
def TAG_LTV     : UInt32 := 0x76746c70 -- "pltv"
def MAGIC_RCFG  : UInt32 := 0x43524C50 -- RiskController cfg "PLRC"
def EVT_INIT      : UInt64 := 161
def EVT_DEP_SR    : UInt64 := 162
def EVT_DEP_JR    : UInt64 := 163
def EVT_REQ       : UInt64 := 164
def EVT_REDEEM    : UInt64 := 165
def EVT_JR_WD     : UInt64 := 166
def EVT_CANCEL    : UInt64 := 167

/-- Genesis dead shares: the first senior deposit mints `x` shares of which 1,000 are owned by nobody (vl: 1,000 dead shares). -/
def DEAD_SHARES : UInt64 := 1000
/-- Minimum redemption cooldown (v2.2: ≥ 150 slots). -/
def MIN_COOLDOWN : UInt64 := 150

-- Error band 1040-1059 (specs/README.md, risk-v22.md).
namespace LErr
  def progMismatch   : UInt64 := 1040 -- percProg / rcProg differ from the cfg
  def bindMismatch   : UInt64 := 1041 -- rcfg / lpPfl / dex / market do not match the cfg or each other
  def badPda         : UInt64 := 1042
  def badParams      : UInt64 := 1043
  def unauthorized   : UInt64 := 1044 -- not the junior owner / not the holder
  def impaired       : UInt64 := 1045 -- V < C: no senior deposits
  def outsideClosed  : UInt64 := 1046 -- RC27-3: allowOutside == 0 and the depositor is not the junior owner
  def juniorCover    : UInt64 := 1047 -- junior value would fall below ceil(C * floorBps / 1e4)
  def notFresh       : UInt64 := 1048 -- (reserved: Core's stalePortfolioLeg is raised by the freshness loop)
  def cooldown       : UInt64 := 1049 -- ExecRedeem before reqSlot + cooldown
  def noRequest      : UInt64 := 1050
  def pendingRequest : UInt64 := 1051
  def noShares       : UInt64 := 1052 -- not enough free shares
  def ioMismatch     : UInt64 := 1053 -- read-back of lp.capital after a CPI disagrees with the amount
  def minJunior      : UInt64 := 1054 -- junior value below minJuniorAtoms (and not zero)
  def badToken       : UInt64 := 1055 -- destination token account is not (mint, owner == holder)
  def zeroShares     : UInt64 := 1056 -- deposit too small to mint a share / redemption pays nothing
  def genesis        : UInt64 := 1057 -- first senior deposit must exceed the dead shares
end LErr

/-! ### Exact byte offsets: `LtvCfg` (320 B) -/
namespace CfgOff
  def size         : UInt64 := 320
  def magic        : UInt64 := 0    -- u32 "PLTV"
  def bump         : UInt64 := 4    -- u8 bump of ltvPda = PDA["pltv", cfg, bump]
  def allowOutside : UInt64 := 5    -- u8: 1 = senior deposits from anyone; 0 = only the junior owner (RC27-3 long-tail rule)
  def version      : UInt64 := 6    -- u8 = 1
  def percProg     : UInt64 := 8
  def dex          : UInt64 := 40
  def market       : UInt64 := 72
  def lpPfl        : UInt64 := 104
  def rcProg       : UInt64 := 136
  def rcfg         : UInt64 := 168
  def juniorOwner  : UInt64 := 200
  def marketId     : UInt64 := 232
  def cooldown     : UInt64 := 240
  def floorBps     : UInt64 := 248
  def minJunior    : UInt64 := 256
  def seniorClaim  : UInt64 := 264  -- C
  def shares       : UInt64 := 272  -- S (incl. dead shares)
  def juniorNet    : UInt64 := 280  -- net junior deposits (informational; value is V - min(V, C))
  def bondK        : UInt64 := 288  -- reserved (capacity bonds, v2)
  def bondB        : UInt64 := 296  -- reserved
  def cumSeniorPaid : UInt64 := 304
  def cumJuniorPaid : UInt64 := 312
end CfgOff

/-! ### Exact byte offsets: `ShareAcct` (128 B) -/
namespace ShOff
  def size      : UInt64 := 128
  def magic     : UInt64 := 0   -- u32 "PLSH"
  def cfg       : UInt64 := 8
  def owner     : UInt64 := 40
  def shares    : UInt64 := 72  -- free shares
  def reqShares : UInt64 := 80  -- shares locked in a redemption request
  def reqSlot   : UInt64 := 88
  def reqValue  : UInt64 := 96  -- payout cap fixed at request time (worse-of rule)
end ShOff

theorem ltv_layout_sizes_valid :
    CfgOff.cumJuniorPaid + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.dex ∧ CfgOff.dex + 32 = CfgOff.market ∧
    CfgOff.market + 32 = CfgOff.lpPfl ∧ CfgOff.lpPfl + 32 = CfgOff.rcProg ∧
    CfgOff.rcProg + 32 = CfgOff.rcfg ∧ CfgOff.rcfg + 32 = CfgOff.juniorOwner ∧
    CfgOff.juniorOwner + 32 = CfgOff.marketId ∧
    ShOff.reqValue + 8 = 104 ∧ 104 ≤ ShOff.size ∧ ShOff.size % 8 == 0 ∧
    ShOff.cfg + 32 = ShOff.owner ∧ ShOff.owner + 32 = ShOff.shares := by
  decide

/-! ## Pure waterfall model (Nat; mirrors the runtime functions below 1:1) and its theorems (0 sorry)

  `V` = vault value read from Core, `C` = senior claim, `S` = senior shares (incl. dead shares). -/

def seniorVal (v c : Nat) : Nat := min v c
def juniorVal (v c : Nat) : Nat := v - min v c

/-- Shares minted for a senior deposit of `x` (genesis: `x`, the first 1,000 are dead; otherwise `⌊x·S/senior⌋`). -/
def depShares (x s senior : Nat) : Nat := x * s / senior
/-- Free-share payout of `sh` shares at senior value `v`: `⌊sh·min(V,C)/S⌋`. -/
def payoutOf (sh v c s : Nat) : Nat := sh * min v c / s
/-- Claim retired by redeeming `sh` shares: `⌊sh·C/S⌋`. -/
def claimOf (sh c s : Nat) : Nat := sh * c / s
/-- Junior cover required by the floor: `⌈C·floorBps/1e4⌉`. -/
def floorReq (c fl : Nat) : Nat := (c * fl + 9999) / 10000

/-- **THEOREM 1 (`split_conserves`)**: senior + junior value is exactly `V` (nothing is created or lost by the split). -/
theorem split_conserves (v c : Nat) : seniorVal v c + juniorVal v c = v := by
  unfold seniorVal juniorVal; omega

/-- **THEOREM 2 (`junior_first`)**: a loss `l` no larger than the junior value leaves the senior value untouched
    (the creator junior absorbs first, v2.2 `vault_lp_v18.rs:80`). -/
theorem junior_first (v c l : Nat) (h : l ≤ juniorVal v c) : seniorVal (v - l) c = seniorVal v c := by
  unfold seniorVal juniorVal at *; omega

/-- A loss beyond the junior value falls on the senior value one for one (nothing is hidden). -/
theorem senior_takes_excess (v c l : Nat) (hl : l ≤ v) (h : juniorVal v c ≤ l) :
    seniorVal (v - l) c = v - l := by
  unfold seniorVal juniorVal at *; omega

/-- A gain `g` goes entirely to the junior while the vault is unimpaired (`V ≥ C`). -/
theorem gain_to_junior (v c g : Nat) (h : c ≤ v) :
    seniorVal (v + g) c = seniorVal v c ∧ juniorVal (v + g) c = juniorVal v c + g := by
  unfold seniorVal juniorVal; omega

/-- **THEOREM 3 (`deposit_no_dilution`)**: a senior deposit `x` at claim `c > 0` mints `⌊x·s/c⌋` shares, so the claim per
    share of everyone already in does not fall: `(c + x)/(s + sh) ≥ c/s`. -/
theorem deposit_no_dilution (x s c : Nat) :
    c * (s + depShares x s c) ≤ (c + x) * s := by
  unfold depShares
  have hk : (x * s / c) * c ≤ x * s := Nat.div_mul_le_self (x * s) c
  have e1 : c * (s + x * s / c) = c * s + c * (x * s / c) := Nat.mul_add c s _
  have e2 : (c + x) * s = c * s + x * s := Nat.add_mul c x s
  have e3 : c * (x * s / c) = (x * s / c) * c := Nat.mul_comm _ _
  omega

/-- The new holder's shares are worth at most what they paid: `sh·c ≤ x·s` (rounding favours the vault). -/
theorem deposit_shares_value_le (x s c : Nat) : depShares x s c * c ≤ x * s := by
  unfold depShares; exact Nat.div_mul_le_self (x * s) c

/-- Senior deposit leaves the junior value unchanged (both `V` and `C` rise by `x`, `V ≥ C`). -/
theorem deposit_keeps_junior (v c x : Nat) (h : c ≤ v) : juniorVal (v + x) (c + x) = juniorVal v c := by
  unfold juniorVal; omega

/-- **THEOREM 4 (`redeem_claim_no_dilution`)**: retiring `⌊sh·C/S⌋` of claim for `sh` shares does not lower the claim per
    share of the holders who stay: `(c - cl)/(s - sh) ≥ c/s`. -/
theorem redeem_claim_no_dilution (sh c s : Nat) (hsh : sh ≤ s) :
    c * (s - sh) ≤ (c - claimOf sh c s) * s := by
  unfold claimOf
  have hk : (sh * c / s) * s ≤ sh * c := Nat.div_mul_le_self (sh * c) s
  have hle : sh * c / s ≤ c := by
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right c hsh)
  have e1 : (c - sh * c / s) * s = c * s - (sh * c / s) * s := Nat.sub_mul c (sh * c / s) s
  have e2 : c * (s - sh) = c * s - c * sh := Nat.mul_sub c s sh
  have e3 : c * sh = sh * c := Nat.mul_comm _ _
  have hcs : c * sh ≤ c * s := Nat.mul_le_mul_left c hsh
  omega

/-- **THEOREM 5 (`redeem_nav_nondecreasing`)**: after paying `pay ≤ ⌊sh·min(V,C)/S⌋` and retiring the claim, the senior value
    per share of the remaining holders does not fall: `min(V - pay, C - cl)·s ≥ min(V,C)·(s - sh)`. -/
theorem redeem_nav_nondecreasing (sh v c s pay : Nat) (hsh : sh ≤ s)
    (hpay : pay ≤ payoutOf sh v c s) :
    min v c * (s - sh) ≤ min (v - pay) (c - claimOf sh c s) * s := by
  have hcl := redeem_claim_no_dilution sh c s hsh
  have hp : pay * s ≤ sh * min v c := by
    unfold payoutOf at hpay
    exact Nat.le_trans (Nat.mul_le_mul_right s hpay) (Nat.div_mul_le_self (sh * min v c) s)
  have hmv : min v c ≤ v := Nat.min_le_left _ _
  have hmc : min v c ≤ c := Nat.min_le_right _ _
  -- both arguments of the outer min, times s, are ≥ min v c * (s - sh)
  have hA : min v c * (s - sh) ≤ (v - pay) * s := by
    have e1 : (v - pay) * s = v * s - pay * s := Nat.sub_mul v pay s
    have e2 : min v c * (s - sh) = min v c * s - min v c * sh := Nat.mul_sub _ s sh
    have e3 : min v c * sh = sh * min v c := Nat.mul_comm _ _
    have h1 : min v c * s ≤ v * s := Nat.mul_le_mul_right s hmv
    have h2 : pay * s ≤ v * s := Nat.le_trans hp (by
      calc sh * min v c ≤ s * min v c := Nat.mul_le_mul_right _ hsh
        _ ≤ s * v := Nat.mul_le_mul_left _ hmv
        _ = v * s := Nat.mul_comm _ _)
    omega
  have hB : min v c * (s - sh) ≤ (c - claimOf sh c s) * s :=
    Nat.le_trans (Nat.mul_le_mul_right _ hmc) hcl
  rcases Nat.le_total (v - pay) (c - claimOf sh c s) with h | h
  · rw [Nat.min_eq_left h]; exact hA
  · rw [Nat.min_eq_right h]; exact hB

/-- A redemption never pays more than the pro-rata share of the senior claim. -/
theorem redeem_pay_le_claim (sh v c s : Nat) : payoutOf sh v c s ≤ claimOf sh c s := by
  unfold payoutOf claimOf
  exact Nat.div_le_div_right (Nat.mul_le_mul_left sh (Nat.min_le_right v c))

/-- At par (`S = C`, which holds from genesis and is preserved: see `redeem_par`) a senior deposit mints exactly `x` shares. -/
theorem deposit_par (x c : Nat) (hc : 0 < c) : depShares x c c = x := by
  unfold depShares; exact Nat.mul_div_cancel x hc

/-- At par a redemption of `sh` shares retires exactly `sh` of claim, so `S = C` stays true after every deposit and redemption
    (v1 has no rescue / bond, the only paths that could separate shares from claim). -/
theorem redeem_par (sh c : Nat) (hc : 0 < c) : claimOf sh c c = sh := by
  unfold claimOf; exact Nat.mul_div_cancel sh hc

/-- **THEOREM 6 (`withdraw_keeps_floor`)**: a junior withdrawal that satisfies `V - C - a ≥ floorReq(C)` leaves the junior value
    `≥ floorReq(C)` and the senior value unchanged. -/
theorem withdraw_keeps_floor (v c a fl : Nat) (h : c + a + floorReq c fl ≤ v) :
    floorReq c fl ≤ juniorVal (v - a) c ∧ seniorVal (v - a) c = seniorVal v c := by
  unfold juniorVal seniorVal; omega

/-- A junior withdrawal can never exceed the junior value. -/
theorem withdraw_le_junior (v c a fl : Nat) (h : c + a + floorReq c fl ≤ v) : a ≤ juniorVal v c := by
  unfold juniorVal; omega

/-- **THEOREM 7 (`impaired_no_junior`)**: when `V ≤ C` the junior value is zero (so no junior withdrawal can pass the floor
    unless `C = 0`). -/
theorem impaired_no_junior (v c : Nat) (h : v ≤ c) : juniorVal v c = 0 := by
  unfold juniorVal; omega

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

def writeLtvSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_LTV
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (RM:524-544 style; same as RC / Launcher). -/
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

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_LTV) PErr.invalidMagic

/-- The Core accounts passed to an op are the ones bound in the cfg (percProg, dex, lpPfl) and are genuine Core accounts. -/
def checkCore (percProg dex lpPfl : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex)      (cData + CfgOff.dex)      LErr.bindMismatch
  requireKeyEq (AccountView.keyPtr lpPfl)    (cData + CfgOff.lpPfl)    LErr.bindMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr lpPfl) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic

/-- `V = lp.capital + lp.totalLockedMm` (Core's own equity notion in its IM check, no credit for unsettled PnL). -/
def lpValue (lpData : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← PortfolioHeader.get_capital lpData) (← PortfolioHeader.get_totalLockedMm lpData)

/-- Every open LP leg was refreshed in the current slot (so `V` is not stale). Flat LP passes. -/
def requireLpFresh (lpData : Ptr) (now : UInt64) : SolanaM Unit :=
  Core.Kernels.checkAllLegsFreshLoop lpData 0 now 0 false

/-- Mutable waterfall read `(C, S)`. -/
def getC (cData : Ptr) : SolanaM UInt64 := loadU64 cData CfgOff.seniorClaim
def getS (cData : Ptr) : SolanaM UInt64 := loadU64 cData CfgOff.shares

def minU64 (a b : UInt64) : UInt64 := if a < b then a else b

/-- `⌈C·floorBps/1e4⌉` (runtime of `floorReq`). -/
def floorNeed (c fl : UInt64) : SolanaM UInt64 := mulDiv64Ceil c fl 10000

/-- Junior value `V - min(V, C)`. -/
def juniorValue (v c : UInt64) : UInt64 := v - minU64 v c

/-- Holder account checks for a program-owned `ShareAcct` bound to `cfg` and `owner`. -/
def checkHolder (holder cfg owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr holder) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen holder) == ShOff.size) Err.invalidAccountData
  let hData := AccountView.dataPtr holder
  SolanaM.require ((← loadU32 hData ShOff.magic) == MAGIC_SHARE) PErr.invalidMagic
  requireKeyEq (hData + ShOff.cfg) (AccountView.keyPtr cfg) LErr.bindMismatch
  requireKeyEq (hData + ShOff.owner) (AccountView.keyPtr owner) LErr.unauthorized

/-- Destination token account: a classic SPL account of `mint` whose token owner is `ownerKeyPtr`, Initialized. -/
def checkDestTok (tok tokProg mint : AccountView) (ownerKeyPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tok) (AccountView.keyPtr tokProg)) LErr.badToken
  SolanaM.require ((← AccountView.dataLen tok) >= 165) LErr.badToken
  let tData := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq tData (AccountView.keyPtr mint)) LErr.badToken
  SolanaM.require (← pubkeyEq (tData + 32) ownerKeyPtr) LErr.badToken
  SolanaM.require ((← loadU8 tData 108) == 1) LErr.badToken

/-! ### CPIs (one `@[noinline]` function per call) -/

/-- Core Op 6 `DepositCollateral` `[dex(W), pfl(W), depositor(S), srcTok(W), mint, dexVault(W), tokProg]`; the depositor's
    top-level signature passes through (no PDA involved). -/
@[noinline] def cpiDeposit (percProg dex pfl depositor srcTok mint dexVault tokProg : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas        dex       1 0
  writeMeta (metas + 16) pfl       1 0
  writeMeta (metas + 32) depositor 0 1
  writeMeta (metas + 48) srcTok    1 0
  writeMeta (metas + 64) mint      0 0
  writeMeta (metas + 80) dexVault  1 0
  writeMeta (metas + 96) tokProg   0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) depositor
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 0 0
  SolanaM.require (rc == 0) rc

/-- RiskController op 5 `LpWithdraw` `[rcfg, percProg, dex(W), lpPfl(W), rcPda, lpAuth = ltvPda (S), destTok(W), mint, vaultPda(W),
    tokProg, mkt]`, data `[5, pad7, amount]`; the LTV PDA signs as the RC's `lpAuth`. The RC PDA is read from the RC's cfg owner
    check, not passed by the caller (it is derived by the RC from `rcfg`); we pass the account the client supplied as `rcPda`. -/
@[noinline] def cpiRcWithdraw (rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 944
  let metas := buf + 40
  let infos := buf + 232
  let data  := buf + 848
  let sbuf  := buf + 864
  storeU8  data 0 5
  storeU64 data 8 amount
  writeMeta metas         rcfg     0 0
  writeMeta (metas + 16)  percProg 0 0
  writeMeta (metas + 32)  dex      1 0
  writeMeta (metas + 48)  lpPfl    1 0
  writeMeta (metas + 64)  rcPda    0 0
  writeMeta (metas + 80)  ltvPda   0 1
  writeMeta (metas + 96)  destTok  1 0
  writeMeta (metas + 112) mint     0 0
  writeMeta (metas + 128) vaultPda 1 0
  writeMeta (metas + 144) tokProg  0 0
  writeMeta (metas + 160) mkt      0 0
  writeAccountInfo infos          rcfg
  writeAccountInfo (infos + 56)   percProg
  writeAccountInfo (infos + 112)  dex
  writeAccountInfo (infos + 168)  lpPfl
  writeAccountInfo (infos + 224)  rcPda
  writeAccountInfo (infos + 280)  ltvPda
  writeAccountInfo (infos + 336)  destTok
  writeAccountInfo (infos + 392)  mint
  writeAccountInfo (infos + 448)  vaultPda
  writeAccountInfo (infos + 504)  tokProg
  writeAccountInfo (infos + 560)  mkt
  writeInstruction buf (AccountView.keyPtr rcProg) metas 11 data 16
  let signersArr ← writeLtvSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 11 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Handlers -/

/-- Minimal LP checks for ops that only read `lpPfl` (request): genuine Core portfolio bound in the cfg. -/
def checkLpOnly (lpPfl : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr lpPfl) (cData + CfgOff.lpPfl) LErr.bindMismatch
  requireKeyEq (AccountView.ownerPtr lpPfl) (cData + CfgOff.percProg) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr lpPfl) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic

/-- Op 0 `InitVault`. Pins the whole chain through the RiskController cfg: the LP portfolio is owned by the RC's PDA, the RC's
    `lpAuth` is OUR PDA, and market / dex / LP match the cfg. -/
def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= 64) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor cfg
  let percProg ← AccountView.nextCursor payer
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpPfl    ← AccountView.nextCursor mkt
  let rcProg   ← AccountView.nextCursor lpPfl
  let rcfg     ← AccountView.nextCursor rcProg
  let ltvPda   ← AccountView.nextCursor rcfg
  requireNonDup cfg; requireNonDup payer; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lpPfl; requireNonDup rcProg; requireNonDup rcfg; requireNonDup ltvPda
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) (AccountView.keyPtr percProg))) LErr.progMismatch
  -- Core accounts: genuine, same dex
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + Market.dexOff) (AccountView.keyPtr dex) LErr.bindMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  let lData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 lData 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  requireKeyEq (PortfolioHeader.ptr_dex lData) (AccountView.keyPtr dex) LErr.bindMismatch
  -- RiskController cfg: genuine (owner = rcProg), bound to the same market / dex / LP, lpAuth = our PDA
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) (AccountView.keyPtr rcProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == 464) Err.invalidAccountData
  let rData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU32 rData 0) == MAGIC_RCFG) PErr.invalidMagic
  requireKeyEq (rData + 8)   (AccountView.keyPtr percProg) LErr.bindMismatch
  requireKeyEq (rData + 40)  (AccountView.keyPtr dex)      LErr.bindMismatch
  requireKeyEq (rData + 72)  (AccountView.keyPtr mkt)      LErr.bindMismatch
  requireKeyEq (rData + 104) (AccountView.keyPtr lpPfl)   LErr.bindMismatch
  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch
  -- the LP portfolio owner is the RC PDA["plrc", rcfg, rcBump] under rcProg: only the RC can move this capital
  verifyPda3 0x63726c70 (AccountView.keyPtr rcfg) (← loadU8 rData 4) (AccountView.keyPtr rcProg)
    (PortfolioHeader.ptr_owner lData) LErr.bindMismatch
  -- our PDA
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner ltvPda)) LErr.badPda
  verifyPda3 TAG_LTV (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr ltvPda) LErr.badPda
  -- parameters
  let allow ← loadU8 ix.ptr 2
  let cd ← loadU64 ix.ptr 8
  let fl ← loadU64 ix.ptr 16
  let mj ← loadU64 ix.ptr 24
  SolanaM.require (allow <= 1) LErr.badParams
  SolanaM.require (cd >= MIN_COOLDOWN && cd <= 10000000) LErr.badParams
  SolanaM.require (fl >= 1000 && fl <= 10000) LErr.badParams
  SolanaM.require (mj > 0) LErr.badParams
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (ix.ptr + 32))) LErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_LTV
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.allowOutside allow
  storeU8  cData CfgOff.version 1
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)      (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.market)   (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.lpPfl)    (AccountView.keyPtr lpPfl)
  pubkeyCopy (cData + CfgOff.rcProg)   (AccountView.keyPtr rcProg)
  pubkeyCopy (cData + CfgOff.rcfg)     (AccountView.keyPtr rcfg)
  pubkeyCopy (cData + CfgOff.juniorOwner) (ix.ptr + 32)
  storeU64 cData CfgOff.marketId (← Market.get_marketId mData)
  storeU64 cData CfgOff.cooldown cd
  storeU64 cData CfgOff.floorBps fl
  storeU64 cData CfgOff.minJunior mj
  log64 EVT_INIT (← getSlot) cd fl mj

/-- Initialise a fresh `ShareAcct` (must sign, program-owned, exact size, magic 0) for `(cfg, owner)`. -/
def initHolder (holder cfg owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr holder) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen holder) == ShOff.size) Err.invalidAccountData
  let hData := AccountView.dataPtr holder
  zeroWords hData 0 (ShOff.size >>> 3)
  storeU32 hData ShOff.magic MAGIC_SHARE
  pubkeyCopy (hData + ShOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (hData + ShOff.owner) (AccountView.keyPtr owner)

/-- Op 1 `DepositSenior`. -/
def handleDepositSenior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 16) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor cfg
  let depositor ← AccountView.nextCursor holder
  let srcTok    ← AccountView.nextCursor depositor
  let percProg  ← AccountView.nextCursor srcTok
  let dex       ← AccountView.nextCursor percProg
  let lpPfl     ← AccountView.nextCursor dex
  let mint      ← AccountView.nextCursor lpPfl
  let vaultPda  ← AccountView.nextCursor mint
  let tokProg   ← AccountView.nextCursor vaultPda
  requireNonDup cfg; requireNonDup holder; requireNonDup depositor; requireNonDup srcTok; requireNonDup percProg
  requireNonDup dex; requireNonDup lpPfl; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkCore percProg dex lpPfl cData
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  -- RC27-3: closed to outside money unless the cfg allows it
  let allow ← loadU8 cData CfgOff.allowOutside
  let isJr ← pubkeyEq (AccountView.keyPtr depositor) (cData + CfgOff.juniorOwner)
  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed
  -- holder receipt
  let hData := AccountView.dataPtr holder
  if (← loadU32 hData ShOff.magic) == 0 then
    initHolder holder cfg depositor progId
  else
    checkHolder holder cfg depositor progId
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  let amount ← loadU64 ix.ptr 8
  SolanaM.require (amount > 0) LErr.badParams
  let now ← getSlot
  let lpData := AccountView.dataPtr lpPfl
  requireLpFresh lpData now
  let v ← lpValue lpData
  let c ← getC cData
  let s ← getS cData
  SolanaM.require (v >= c) LErr.impaired
  -- shares for the depositor / total
  let total ← if s == 0 then pure amount else mulDiv64 amount s c
  let mine ← if s == 0 then pure (if amount > DEAD_SHARES then amount - DEAD_SHARES else 0) else pure total
  SolanaM.require (s != 0 || amount > DEAD_SHARES) LErr.genesis
  SolanaM.require (s == 0 || c != 0) LErr.bindMismatch
  SolanaM.require (mine > 0) LErr.zeroShares
  -- junior cover after the deposit: V' - C' = V - C must cover ceil(C' * floor)
  let c2 ← checkedAdd64 c amount
  let need ← floorNeed c2 (← loadU64 cData CfgOff.floorBps)
  SolanaM.require (v - c >= need) LErr.juniorCover
  -- Core Op 6 (the depositor's signature passes through), then read back
  let capBefore ← PortfolioHeader.get_capital lpData
  cpiDeposit percProg dex lpPfl depositor srcTok mint vaultPda tokProg amount
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter == capBefore + amount) LErr.ioMismatch
  storeU64 cData CfgOff.seniorClaim c2
  storeU64 cData CfgOff.shares (← checkedAdd64 s total)
  storeU64 hData ShOff.shares (← checkedAdd64 (← loadU64 hData ShOff.shares) mine)
  log64 EVT_DEP_SR amount mine c2 v

/-- Op 2 `DepositJunior` (the creator). -/
def handleDepositJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= 16) Err.invalidInstructionData
  let jr       ← AccountView.nextCursor cfg
  let srcTok   ← AccountView.nextCursor jr
  let percProg ← AccountView.nextCursor srcTok
  let dex      ← AccountView.nextCursor percProg
  let lpPfl    ← AccountView.nextCursor dex
  let mint     ← AccountView.nextCursor lpPfl
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  requireNonDup cfg; requireNonDup jr; requireNonDup srcTok; requireNonDup percProg; requireNonDup dex
  requireNonDup lpPfl; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkCore percProg dex lpPfl cData
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner jr) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized
  let amount ← loadU64 ix.ptr 8
  SolanaM.require (amount > 0) LErr.badParams
  let net ← checkedAdd64 (← loadU64 cData CfgOff.juniorNet) amount
  SolanaM.require (net >= (← loadU64 cData CfgOff.minJunior)) LErr.minJunior
  let lpData := AccountView.dataPtr lpPfl
  let capBefore ← PortfolioHeader.get_capital lpData
  cpiDeposit percProg dex lpPfl jr srcTok mint vaultPda tokProg amount
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter == capBefore + amount) LErr.ioMismatch
  storeU64 cData CfgOff.juniorNet net
  log64 EVT_DEP_JR amount net (← lpValue lpData) (← getC cData)

/-- Op 3 `RequestRedeem`: lock `shares` and fix the payout cap at today's value (the worse of request and execution time applies). -/
def handleRequestRedeem (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 16) Err.invalidInstructionData
  let holder ← AccountView.nextCursor cfg
  let owner  ← AccountView.nextCursor holder
  let lpPfl  ← AccountView.nextCursor owner
  requireNonDup cfg; requireNonDup holder; requireNonDup owner; requireNonDup lpPfl
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkHolder holder cfg owner progId
  checkLpOnly lpPfl cData
  let hData := AccountView.dataPtr holder
  SolanaM.require ((← loadU64 hData ShOff.reqShares) == 0) LErr.pendingRequest
  let sh ← loadU64 ix.ptr 8
  SolanaM.require (sh > 0 && sh <= (← loadU64 hData ShOff.shares)) LErr.noShares
  let v ← lpValue (AccountView.dataPtr lpPfl)
  let c ← getC cData
  let s ← getS cData
  let jn ← loadU64 cData CfgOff.juniorNet
  let val ← mulDiv64 sh (if v > jn then v - jn else 0) s
  SolanaM.require (val > 0) LErr.zeroShares
  let now ← getSlot
  storeU64 hData ShOff.shares ((← loadU64 hData ShOff.shares) - sh)
  storeU64 hData ShOff.reqShares sh
  storeU64 hData ShOff.reqSlot now
  storeU64 hData ShOff.reqValue val
  log64 EVT_REQ sh val now v

/-- Op 4 `CancelRedeem`: unlock the shares. -/
def handleCancelRedeem (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  let holder ← AccountView.nextCursor cfg
  let owner  ← AccountView.nextCursor holder
  requireNonDup cfg; requireNonDup holder; requireNonDup owner
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkHolder holder cfg owner progId
  let hData := AccountView.dataPtr holder
  let rs ← loadU64 hData ShOff.reqShares
  SolanaM.require (rs > 0) LErr.noRequest
  storeU64 hData ShOff.shares (← checkedAdd64 (← loadU64 hData ShOff.shares) rs)
  storeU64 hData ShOff.reqShares 0
  storeU64 hData ShOff.reqValue 0
  log64 EVT_CANCEL rs 0 0 0

/-- Bindings shared by the two ops that move capital out through the RC: `rcProg`, `rcfg` as pinned, `ltvPda` is our PDA and
    does not sign at the top level, the Core accounts are the pinned ones, destination token account is `(mint, owner)`. -/
def checkOut (cfg ltvPda rcProg rcfg percProg dex lpPfl destTok mint tokProg mkt payee : AccountView)
    (progId : Ptr) : SolanaM Unit := do
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkCore percProg dex lpPfl cData
  requireKeyEq (AccountView.keyPtr rcProg) (cData + CfgOff.rcProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr rcfg)   (cData + CfgOff.rcfg)   LErr.bindMismatch
  requireKeyEq (AccountView.keyPtr mkt)    (cData + CfgOff.market) LErr.bindMismatch
  SolanaM.require (!(← AccountView.isSigner ltvPda)) LErr.badPda
  verifyPda3 TAG_LTV (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr ltvPda) LErr.badPda
  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) LErr.bindMismatch
  checkDestTok destTok tokProg mint (AccountView.keyPtr payee)

/-- Op 5 `ExecRedeem`: after the cooldown, pay `min(reqValue, ⌊sh·min(V,C)/S⌋)` from the LP through the RC (OI lock applies). -/
def handleExecRedeem (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15) Err.invalidInstructionData
  let holder   ← AccountView.nextCursor cfg
  let owner    ← AccountView.nextCursor holder
  let ltvPda   ← AccountView.nextCursor owner
  let rcProg   ← AccountView.nextCursor ltvPda
  let rcfg     ← AccountView.nextCursor rcProg
  let rcPda    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor rcPda
  let dex      ← AccountView.nextCursor percProg
  let lpPfl    ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor lpPfl
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup holder; requireNonDup owner; requireNonDup ltvPda; requireNonDup rcProg
  requireNonDup rcfg; requireNonDup rcPda; requireNonDup percProg; requireNonDup dex; requireNonDup lpPfl
  requireNonDup destTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt
  checkOut cfg ltvPda rcProg rcfg percProg dex lpPfl destTok mint tokProg mkt owner progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkHolder holder cfg owner progId
  let hData := AccountView.dataPtr holder
  let sh ← loadU64 hData ShOff.reqShares
  SolanaM.require (sh > 0) LErr.noRequest
  let now ← getSlot
  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown
  let lpData := AccountView.dataPtr lpPfl
  requireLpFresh lpData now
  let v ← lpValue lpData
  let c ← getC cData
  let s ← getS cData
  let jn ← loadU64 cData CfgOff.juniorNet
  let nowVal ← mulDiv64 sh (if v > jn then v - jn else 0) s
  let reqVal ← loadU64 hData ShOff.reqValue
  let pay := minU64 reqVal nowVal
  SolanaM.require (pay > 0) LErr.zeroShares
  let claimRed ← mulDiv64 sh c s
  -- books first (the tx is atomic), then the payout through the RC
  storeU64 cData CfgOff.seniorClaim (c - claimRed)
  storeU64 cData CfgOff.shares (s - sh)
  storeU64 cData CfgOff.cumSeniorPaid (← checkedAdd64 (← loadU64 cData CfgOff.cumSeniorPaid) pay)
  storeU64 hData ShOff.reqShares 0
  storeU64 hData ShOff.reqValue 0
  let capBefore ← PortfolioHeader.get_capital lpData
  cpiRcWithdraw rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt pay
    (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.bump)
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter + pay == capBefore) LErr.ioMismatch
  log64 EVT_REDEEM sh pay claimRed v

/-- Op 6 `WithdrawJunior` (creator): `a ≤ V - min(V,C)`, junior stays `≥ ⌈C·floor⌉` and `≥ minJunior` (or zero); RC OI lock applies. -/
def handleWithdrawJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 16) Err.invalidInstructionData
  let jr       ← AccountView.nextCursor cfg
  let ltvPda   ← AccountView.nextCursor jr
  let rcProg   ← AccountView.nextCursor ltvPda
  let rcfg     ← AccountView.nextCursor rcProg
  let rcPda    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor rcPda
  let dex      ← AccountView.nextCursor percProg
  let lpPfl    ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor lpPfl
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup jr; requireNonDup ltvPda; requireNonDup rcProg; requireNonDup rcfg
  requireNonDup rcPda; requireNonDup percProg; requireNonDup dex; requireNonDup lpPfl; requireNonDup destTok
  requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt
  checkOut cfg ltvPda rcProg rcfg percProg dex lpPfl destTok mint tokProg mkt jr progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner jr) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized
  let a ← loadU64 ix.ptr 8
  SolanaM.require (a > 0) LErr.badParams
  let now ← getSlot
  let lpData := AccountView.dataPtr lpPfl
  requireLpFresh lpData now
  let v ← lpValue lpData
  let c ← getC cData
  let j := juniorValue v c
  SolanaM.require (a <= j) LErr.juniorCover
  let j2 := j - a
  let need ← floorNeed c (← loadU64 cData CfgOff.floorBps)
  SolanaM.require (j2 >= need) LErr.juniorCover
  SolanaM.require (j2 == 0 || j2 >= (← loadU64 cData CfgOff.minJunior)) LErr.minJunior
  let net ← loadU64 cData CfgOff.juniorNet
  storeU64 cData CfgOff.juniorNet (if a < net then net - a else 0)
  storeU64 cData CfgOff.cumJuniorPaid (← checkedAdd64 (← loadU64 cData CfgOff.cumJuniorPaid) a)
  let capBefore ← PortfolioHeader.get_capital lpData
  cpiRcWithdraw rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt a
    (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.bump)
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter + a == capBefore) LErr.ioMismatch
  log64 EVT_JR_WD a j2 v c

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleDepositSenior input
  else if op == 2 then handleDepositJunior input
  else if op == 3 then handleRequestRedeem input
  else if op == 4 then handleCancelRedeem input
  else if op == 5 then handleExecRedeem input
  else if op == 6 then handleWithdrawJunior input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.LtvSeniorFirst
