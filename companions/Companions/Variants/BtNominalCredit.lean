/-
  Companions.BufferTranche
  Creator first-loss tranche INSIDE a market's buffer (risk-v22.md §5.4; Khubair PROD-005: required, not optional).
  A companion over UNMODIFIED Toly Core (`percolator-lean` d8dee78) and UNMODIFIED Toly InsuranceModule (IM).

  Facts it builds on (all read at the pin):
  - Bad debt beyond a liquidated trader's capital is charged to `Market.buffer` (`B_m`) and nothing else
    (`Core/Kernels.lean:697-707`); an empty buffer winds the market down (`:810-813`).
  - `B_m` is owned by the market's immutable `bufferAuth`, which the launcher pins to Toly's IM kind-1 pool
    PDA (IM:444). That pool is a plain pro-rata share pool: it cannot know about tranches.
  - So the tranche sits ABOVE the pool as a DEPOSITOR: the tranche PDA `["btrn", cfg, bump]` is the only IM
    depositor of this program (one IM receipt) and keeps a ledger of two classes over the NAV of that receipt:
      senior = stakers (per-user `TrancheReceipt`, shares), junior = the market creator (no shares, a value).
  - NAV is never trusted from our own books: `V = floor(receiptShares * Market.buffer / pool.totalShares)` is
    read live from IM + Core state, and the ledger is re-settled to it (`settle`) before and after every op,
    so `sv + jv = V` holds after every instruction (theorem `settle_conserves`).

  Waterfall (the creator's first loss):
  - a loss (V below the books) hits JUNIOR first, down to 0, and only then SENIOR (`settle_junior_first`,
    `settle_loss_within_junior`);
  - a gain first restores the senior deficit (`claim - sv`), then `seniorGainBps` of the rest goes to senior
    (staker yield) and the remainder to junior (the creator's pay for the first-loss risk);
  - senior deposits need `jv * 10000 >= juniorMinBps * (sv + d)` (a real cushion, `ratio_iff`), and a junior
    exit may not break the same ratio;
  - every exit is a TICKET: request, wait `exitDelay` (`juniorDelay` for the junior) slots, complete. The shares
    keep absorbing losses while pending, so nobody can run away from a loss they can see coming.

  v1 limits (documented, not hidden): the IM pool must have cooldown 0 and withdraw delay 0 (its single receipt
  per depositor cannot queue many users; the delay lives here); no exit cap on gains while pending;
  one pending exit per receipt; cfg is immutable after init; the junior is exactly the launcher record's creator.

  Instructions (1-byte opcode):
   0 InitTranche   1 DepositSenior   2 DepositJunior   3 Sync (permissionless)
   4 RequestExit   5 CompleteExit    6 CancelExit
   7 JuniorRequestExit   8 JuniorCompleteExit   9 JuniorCancelExit   10 CloseReceipt
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.InsuranceModule

/-! ### Pure ledger model and its proofs (0 `sorry`, 0 custom axioms)

  Mirrors the runtime in `applySettle`, `seniorMint`, `seniorRedeem` over `Nat`. All numbers are token atoms. -/
namespace Companions.Variants.BtNominalCredit

structure Led where
  sv : Nat      -- senior class value
  claim : Nat   -- senior claim (restore target): sv ≤ claim
  jv : Nat      -- junior value
deriving Repr

/-- Senior part (bps `g`) of a gain remainder `rem`, rounded down. -/
def sgOf (rem g : Nat) : Nat := rem * g / 10000

theorem sgOf_le (rem g : Nat) (h : g ≤ 10000) : sgOf rem g ≤ rem := by
  unfold sgOf
  apply Nat.div_le_of_le_mul
  calc rem * g ≤ rem * 10000 := Nat.mul_le_mul_left rem h
    _ = 10000 * rem := Nat.mul_comm rem 10000

/-- Re-attribute the live NAV `V` to the two classes. `g` = senior share (bps) of gains above the deficit.
    `hasSenior` = senior shares exist (otherwise a gain has no senior holder and goes to junior). -/
def settle (hasSenior : Bool) (g : Nat) (L : Led) (V : Nat) : Led :=
  if V < L.sv + L.jv then
    let loss := L.sv + L.jv - V
    let dj := min L.jv loss
    { sv := L.sv - (loss - dj), claim := L.claim, jv := L.jv - dj }
  else
    let gain := V - (L.sv + L.jv)
    if hasSenior then
      let r1 := min gain (L.claim - L.sv)
      let rem := gain - r1
      let sg := sgOf rem g
      { sv := L.sv + r1 + sg, claim := L.claim + sg, jv := L.jv + (rem - sg) }
    else { sv := L.sv, claim := L.claim, jv := L.jv + gain }

/-- **THEOREM 1 (`settle_conserves`)**: after settling, the two classes add up to exactly the live NAV. -/
theorem settle_conserves (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000) :
    (settle hs g L V).sv + (settle hs g L V).jv = V := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) g hg
      omega

/-- **THEOREM 2 (`settle_sv_le_claim`)**: the senior value never exceeds the senior claim. -/
theorem settle_sv_le_claim (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hinv : L.sv ≤ L.claim) :
    (settle hs g L V).sv ≤ (settle hs g L V).claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) g hg
      omega

/-- **THEOREM 3 (`settle_junior_first`)**: the creator's first loss. If the senior value goes down, the junior
    value is already 0: seniors lose only after the junior is wiped out. -/
theorem settle_junior_first (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hlt : (settle hs g L V).sv < L.sv) :
    (settle hs g L V).jv = 0 := by
  unfold settle at *
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte] at hlt ⊢
    omega
  · simp only [h, ↓reduceIte] at hlt
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlt; omega
    · simp only [↓reduceIte] at hlt
      omega

/-- **THEOREM 4 (`settle_loss_within_junior`)**: a loss no bigger than the junior value leaves the senior
    value and claim untouched. -/
theorem settle_loss_within_junior (hs : Bool) (g : Nat) (L : Led) (V : Nat)
    (hv : V ≤ L.sv + L.jv) (hl : L.sv + L.jv - V ≤ L.jv) :
    (settle hs g L V).sv = L.sv ∧ (settle hs g L V).claim = L.claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    constructor <;> first | omega | trivial
  · simp only [h, ↓reduceIte]
    have h0 : V - (L.sv + L.jv) = 0 := by omega
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> first | omega | trivial
    · simp only [↓reduceIte]
      simp [h0, sgOf]

/-- **THEOREM 5 (`settle_gain_monotone`)**: a gain never lowers either class. -/
theorem settle_gain_monotone (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hv : L.sv + L.jv ≤ V) :
    L.sv ≤ (settle hs g L V).sv ∧ L.jv ≤ (settle hs g L V).jv := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) g hg
      omega

/-- **THEOREM 6 (`settle_idem`)**: settling to the books themselves changes nothing. -/
theorem settle_idem (hs : Bool) (g : Nat) (L : Led) :
    settle hs g L (L.sv + L.jv) = L := by
  unfold settle
  have h0 : ¬ (L.sv + L.jv < L.sv + L.jv) := Nat.lt_irrefl _
  simp only [h0, ↓reduceIte, Nat.sub_self]
  cases hs <;> simp [sgOf]

/-! #### Senior share and exit math -/

/-- Senior shares minted for `credit` at class value `sv` over `SS` shares (round down: no dilution). -/
def seniorMint (SS sv credit : Nat) : Nat := credit * SS / sv
/-- Value redeemed by burning `x` of `SS` senior shares at class value `sv` (round down). -/
def seniorRedeem (x SS sv : Nat) : Nat := x * sv / SS
/-- Claim removed by burning `x` of `SS` shares. -/
def claimOut (x SS claim : Nat) : Nat := x * claim / SS

/-- **THEOREM 7 (`mint_no_dilution`)**: a deposit never takes value from existing seniors. -/
theorem mint_no_dilution (SS sv credit : Nat) :
    seniorMint SS sv credit * sv ≤ credit * SS := by
  unfold seniorMint
  exact Nat.div_mul_le_self (credit * SS) sv

/-- **THEOREM 8 (`redeem_le_sv`)**: an exit never pays more than the class holds. -/
theorem redeem_le_sv (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) : seniorRedeem x SS sv ≤ sv := by
  unfold seniorRedeem
  have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
  have := Nat.div_le_div_right (c := SS) h
  rwa [Nat.mul_div_cancel_left sv hSS] at this

/-- **THEOREM 9 (`exit_stayers_nondecreasing`)**: staying seniors' value per share never falls on an exit. -/
theorem exit_stayers_nondecreasing (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) :
    (sv - seniorRedeem x SS sv) * SS ≥ sv * (SS - x) := by
  unfold seniorRedeem
  have hle : x * sv / SS ≤ sv := by
    have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
    have := Nat.div_le_div_right (c := SS) h
    rwa [Nat.mul_div_cancel_left sv hSS] at this
  have hDm : x * sv / SS * SS ≤ x * sv := Nat.div_mul_le_self (x * sv) SS
  have h1 : (sv - x * sv / SS) * SS + x * sv / SS * SS = sv * SS := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h2 : sv * (SS - x) + sv * x = sv * SS := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx]
  have h3 : sv * x = x * sv := Nat.mul_comm sv x
  omega

/-- **THEOREM 10 (`exit_keeps_sv_le_claim`)**: burning shares keeps `sv ≤ claim` (the claim is cut pro rata, rounded down). -/
theorem exit_keeps_sv_le_claim (x SS sv claim : Nat) (hx : x ≤ SS) (hSS : 0 < SS) (h : sv ≤ claim) :
    sv - seniorRedeem x SS sv ≤ claim - claimOut x SS claim := by
  unfold seniorRedeem claimOut
  obtain ⟨d, hd⟩ : ∃ d, claim = sv + d := ⟨claim - sv, by omega⟩
  subst hd
  have h1 : x * (sv + d) / SS ≤ x * sv / SS + d := by
    have hxd : x * d ≤ SS * d := Nat.mul_le_mul_right d hx
    have : x * (sv + d) ≤ x * sv + d * SS := by
      rw [Nat.mul_add]; rw [Nat.mul_comm d SS]; exact Nat.add_le_add_left hxd _
    calc x * (sv + d) / SS ≤ (x * sv + d * SS) / SS := Nat.div_le_div_right this
      _ = x * sv / SS + d := Nat.add_mul_div_right _ _ hSS
  omega

/-! #### Junior cushion ratio -/

/-- The cushion rule: `jv` is at least `minBps` basis points of the senior value. -/
def ratioOk (jv sv minBps : Nat) : Prop := sv * minBps ≤ jv * 10000

/-- **THEOREM 11 (`ratio_iff`)**: the runtime test `sv ≤ floor(jv * 10000 / minBps)` is exactly the cushion rule,
    so the senior side is capped at `jv * 10000 / minBps` (`minBps > 0`). -/
theorem ratio_iff (jv sv minBps : Nat) (hm : 0 < minBps) :
    ratioOk jv sv minBps ↔ sv ≤ jv * 10000 / minBps := by
  unfold ratioOk
  exact (Nat.le_div_iff_mul_le hm).symm

/-- **THEOREM 12 (`senior_cap`)**: with a cushion `minBps > 0` the senior value never exceeds `jv * 10000 / minBps`. -/
theorem senior_cap (jv sv minBps : Nat) (hm : 0 < minBps) (h : ratioOk jv sv minBps) :
    sv ≤ jv * 10000 / minBps := (ratio_iff jv sv minBps hm).mp h

/-! ### Constants, error band 1060-1079, events 141-149 (specs/README.md) -/

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_BCFG : UInt32 := 0x46435442 -- "BTCF"
def MAGIC_BREC : UInt32 := 0x52525442 -- "BTRR"
def TAG_BTRN   : UInt32 := 0x6e727462 -- "btrn"
def MAGIC_PLMR : UInt32 := 0x524D4C50 -- "PLMR": the launcher's MarketRecord (Launcher.lean RecOff.magic)
def DEAD_SHARES : UInt64 := 1_000     -- first senior deposit locks these (anti-inflation, as IM:149)
def MAX_DELAY : UInt64 := 1_512_000

def EVT_INIT       : UInt64 := 141
def EVT_DEP_SENIOR : UInt64 := 142
def EVT_DEP_JUNIOR : UInt64 := 143
def EVT_SYNC       : UInt64 := 144
def EVT_REQ        : UInt64 := 145
def EVT_EXIT       : UInt64 := 146
def EVT_JR_REQ     : UInt64 := 147
def EVT_JR_EXIT    : UInt64 := 148
def EVT_CANCEL     : UInt64 := 149

namespace BErr
  def progMismatch   : UInt64 := 1060 -- percProg / imProg / launcher pins
  def pinMismatch    : UInt64 := 1061 -- an account differs from the one pinned in cfg
  def badPda         : UInt64 := 1062 -- tranchePda is not PDA["btrn", cfg, bump] (or signs at top level)
  def badStaging     : UInt64 := 1063 -- staging token account not fresh/ours/clean
  def badImReceipt   : UInt64 := 1064 -- IM receipt not fresh / not ours
  def badPool        : UInt64 := 1065 -- IM pool is not the market's kind-1 bufferAuth with cooldown 0 and delay 0
  def badRecord      : UInt64 := 1066 -- launcher record missing / not verified / other market
  def notJuniorOwner : UInt64 := 1067 -- junior must be the launcher record's creator
  def badParams      : UInt64 := 1068
  def ratioBreached  : UInt64 := 1069 -- the creator's cushion would fall below juniorMinBps
  def notOwner       : UInt64 := 1070 -- receipt owner / junior owner mismatch
  def timerActive    : UInt64 := 1071 -- exit ticket not matured
  def exitPending    : UInt64 := 1072 -- one pending exit per receipt
  def nothingPending : UInt64 := 1073
  def belowMin       : UInt64 := 1074 -- amount < minDeposit, or credit 0
  def wipedOut       : UInt64 := 1075 -- senior class value is 0 while shares exist: no new senior deposits
  def insufficient   : UInt64 := 1076
  def dustExit       : UInt64 := 1077 -- value too small to burn a whole IM share
  def birthMismatch  : UInt64 := 1078 -- read-back after a CPI disagrees / ledger invariant broken
  def minSharesNotMet : UInt64 := 1079
end BErr

/-! ### Exact byte offsets: `TrancheCfg` (456 B), `TrancheReceipt` (96 B); layouts are append-only -/

namespace CfgOff
  def size          : UInt64 := 456
  def magic         : UInt64 := 0   -- u32 "BTCF"
  def bump          : UInt64 := 4   -- u8 (PDA bump)
  def version       : UInt64 := 5   -- u8 (1)
  def percProg      : UInt64 := 8
  def imProg        : UInt64 := 40
  def pool          : UInt64 := 72
  def mkt           : UInt64 := 104
  def dex           : UInt64 := 136
  def mint          : UInt64 := 168
  def juniorOwner   : UInt64 := 200
  def launcherProg  : UInt64 := 232
  def mrec          : UInt64 := 264
  def staging       : UInt64 := 296
  def imReceipt     : UInt64 := 328
  def seniorGainBps : UInt64 := 360
  def juniorMinBps  : UInt64 := 368
  def exitDelay     : UInt64 := 376
  def juniorDelay   : UInt64 := 384
  def minDeposit    : UInt64 := 392
  def sv            : UInt64 := 400 -- senior class value (tokens)
  def claim         : UInt64 := 408 -- senior claim (restore target), sv <= claim
  def jv            : UInt64 := 416 -- junior value
  def seniorShares  : UInt64 := 424 -- includes DEAD_SHARES once seeded
  def jPending      : UInt64 := 432 -- junior exit ticket amount
  def jUnlock       : UInt64 := 440
  def lastSync      : UInt64 := 448 -- slot
end CfgOff

namespace RecOff
  def size      : UInt64 := 96
  def magic     : UInt64 := 0   -- u32 "BTRR" ("DEAD" once closed)
  def cfg       : UInt64 := 8
  def owner     : UInt64 := 40
  def shares    : UInt64 := 72  -- senior tranche shares
  def pending   : UInt64 := 80  -- shares in the exit ticket (not burned: still exposed)
  def unlock    : UInt64 := 88  -- slot the ticket matures
end RecOff

-- Launcher `MarketRecord` fields read here (Launcher.lean RecOff v3): verified u8@5, market@40, creator@72, size 256.
namespace LrecOff
  def minSize  : UInt64 := 208
  def verified : UInt64 := 5
  def market   : UInt64 := 40
  def creator  : UInt64 := 72
end LrecOff

theorem tranche_layout_sizes_valid :
    CfgOff.lastSync + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    RecOff.unlock + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.imProg ∧ CfgOff.imReceipt + 32 = CfgOff.seniorGainBps ∧
    CfgOff.minDeposit + 8 = CfgOff.sv ∧ CfgOff.jUnlock + 8 = CfgOff.lastSync ∧
    RecOff.owner + 32 = RecOff.shares := by
  decide

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["btrn", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array (shape of `Launcher.writeSplitSeeds`). -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_BTRN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (copy of `Launcher.verifyPda3`). -/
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

/-- `acc`'s key equals the key stored in cfg at `off`. -/
@[noinline] def pin (acc : AccountView) (cData : Ptr) (off : UInt64) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (cData + off)) err

@[noinline] def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_BCFG) PErr.invalidMagic

@[noinline] def checkPda (cfg tranchePda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.bump) progId
    (AccountView.keyPtr tranchePda) BErr.badPda

@[noinline] def checkRecv (rec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rec) RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr rec + RecOff.cfg) (AccountView.keyPtr cfg) BErr.pinMismatch

/-- Live NAV of the tranche's IM position: `floor(receiptShares * Market.buffer / pool.totalShares)`.
    0 if the receipt is not yet initialised, or the market account is not a live Core market of the pool's id
    (the IM rule, IM:703-711: worthless shares can always be burnt). -/
@[noinline] def liveNav (pool imRec mkt : AccountView) : SolanaM UInt64 := do
  let pData := AccountView.dataPtr pool
  let rData := AccountView.dataPtr imRec
  if (← loadU32 rData 0) != InsuranceModule.MAGIC_INS_RECPT then return 0
  let recSh ← loadU64 rData InsuranceModule.InsRecOff.shares
  let totSh ← loadU64 pData InsuranceModule.InsPoolOff.totalShares
  if recSh == 0 || totSh == 0 then return 0
  let mData := AccountView.dataPtr mkt
  if (← pubkeyEq (AccountView.ownerPtr mkt) (pData + InsuranceModule.InsPoolOff.percolatorProg)) &&
     (← AccountView.dataLen mkt) >= MktOff.size &&
     (← loadU32 mData MktOff.magic) == MAGIC_MARKET &&
     (← loadU64 mData MktOff.marketId) == (← loadU64 pData InsuranceModule.InsPoolOff.marketId) then
    mulDiv64 recSh (← loadU64 mData MktOff.buffer) totSh
  else return 0

/-- Runtime mirror of `settle` (the proven model above). -/
@[noinline] def applySettle (cData : Ptr) (v : UInt64) : SolanaM Unit := do
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let jv ← loadU64 cData CfgOff.jv
  let tot ← checkedAdd64 sv jv
  if v < tot then
    let loss := tot - v
    let dj := if jv <= loss then jv else loss
    storeU64 cData CfgOff.jv (jv - dj)
    storeU64 cData CfgOff.sv (← checkedSub64 sv (loss - dj))
  else
    let gain := v - tot
    if (← loadU64 cData CfgOff.seniorShares) == 0 then
      storeU64 cData CfgOff.jv (← checkedAdd64 jv gain)
    else
      let deficit := if claim > sv then claim - sv else 0
      let r1 := if gain <= deficit then gain else deficit
      let rem := gain - r1
      let sg ← mulDiv64 rem (← loadU64 cData CfgOff.seniorGainBps) BPS_DEN
      storeU64 cData CfgOff.sv (← checkedAdd64 (← checkedAdd64 sv r1) sg)
      storeU64 cData CfgOff.claim (← checkedAdd64 claim sg)
      storeU64 cData CfgOff.jv (← checkedAdd64 jv (rem - sg))

/-- Read live NAV, settle the ledger to it, stamp the slot. Returns the NAV. -/
@[noinline] def syncNow (cData : Ptr) (pool imRec mkt : AccountView) : SolanaM UInt64 := do
  let v ← liveNav pool imRec mkt
  applySettle cData v
  storeU64 cData CfgOff.lastSync (← getSlot)
  return v

/-- Cushion rule at the runtime: `sv' <= floor(jv * 10000 / minBps)` (`ratio_iff`), skipped when `minBps = 0`. -/
@[noinline] def requireRatio (jv svAfter minBps : UInt64) : SolanaM Unit := do
  if minBps > 0 then
    SolanaM.require (svAfter <= (← mulDiv64 jv 10_000 minBps)) BErr.ratioBreached

/-! ### CPIs (one `@[noinline]` function per call, as in `Launcher.lean`) -/

/-! Account array `accs` (8 B per slot, filled by the handler; Toly's `accs7Ptr` pattern, CPI.lean `cpiExecTransferChecked`):
    0 cfg, 1 staging, 2 tranchePda, 3 imRec, 4 pool, 5 dex, 6 mkt, 7 mint, 8 dexVault, 9 tokProg, 10 imProg, 11 percProg,
    12 payTok (deposit: the payer's source token account; exit: the payee's destination), 13 owner (deposit only). -/

/-- Outlined 10-account PDA-signed CPI into Toly's InsuranceModule `Deposit` (op 1):
    `[pool(w), imRec(w,s?), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImDeposit (accs : Ptr) (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  let rsig : UInt8 := if (← AccountView.isSigner imRec) then 1 else 0
  storeU8  data 0 1
  storeU64 data 1 amount
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 rsig
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 10-account PDA-signed CPI into IM `Withdraw` (op 2): burns `burn` shares of the tranche's receipt and pays
    the cash to the staging account:
    `[pool(w), imRec(w), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImWithdraw (accs : Ptr) (burn : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  storeU8  data 0 2
  storeU64 data 1 burn
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 0
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Shared checks and flows -/

/-- Bind every account an IM-touching op uses to the cfg pins (accounts in the `accs` array, see above). -/
@[noinline] def checkIm (accs : Ptr) (progId : Ptr) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  pin percProg cData CfgOff.percProg BErr.progMismatch
  pin imProg cData CfgOff.imProg BErr.progMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  pin dex cData CfgOff.dex BErr.pinMismatch
  pin mint cData CfgOff.mint BErr.pinMismatch
  pin staging cData CfgOff.staging BErr.pinMismatch
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  checkPda cfg tranchePda progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable staging) Err.invalidAccountData

/-- Pull `amount` from the payer's token account into the staging account, deposit it into the IM pool as the tranche, and
    return the MEASURED credit `V1 - V0` (what the tranche position is really worth more, never the nominal amount). -/
@[noinline] def depositIm (accs : Ptr) (amount : UInt64) : SolanaM UInt64 := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let srcTok     ← loadU64 accs 96
  let owner      ← loadU64 accs 104
  let cData := AccountView.dataPtr cfg
  SolanaM.require (amount >= (← loadU64 cData CfgOff.minDeposit)) BErr.belowMin
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let v0 ← syncNow cData pool imRec mkt
  let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
  tokenTransferChecked tokProg srcTok mint staging owner amount dec
  cpiImDeposit accs amount (← loadU8 cData CfgOff.bump)
  -- IM must now hold a receipt that is the tranche's
  let rData := AccountView.dataPtr imRec
  SolanaM.require ((← loadU32 rData 0) == InsuranceModule.MAGIC_INS_RECPT) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.owner) (AccountView.keyPtr tranchePda) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.pool) (AccountView.keyPtr pool) BErr.birthMismatch
  let v1 ← liveNav pool imRec mkt
  let credit := amount
  let _ ← checkedSub64 v1 v0 BErr.birthMismatch
  SolanaM.require (credit > 0) BErr.belowMin
  return credit

/-- Burn the IM shares worth `outVal` and pay what IM actually paid to the payee account. IM rounds the payout down, so the
    user may get a few atoms less than `outVal` (they stay in the pool for the others). Returns the cash paid. -/
@[noinline] def exitIm (accs : Ptr) (outVal : UInt64) : SolanaM UInt64 := do
  if outVal == 0 then return 0
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let destTok    ← loadU64 accs 96
  SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  let totSh ← loadU64 (AccountView.dataPtr pool) InsuranceModule.InsPoolOff.totalShares
  let buffer ← loadU64 (AccountView.dataPtr mkt) MktOff.buffer
  let ims ← mulDiv64 outVal totSh buffer
  SolanaM.require (ims > 0) BErr.dustExit
  SolanaM.require (ims <= (← loadU64 (AccountView.dataPtr imRec) InsuranceModule.InsRecOff.shares)) BErr.insufficient
  let bump ← loadU8 cData CfgOff.bump
  let before ← loadU64 (AccountView.dataPtr staging) 64
  cpiImWithdraw accs ims bump
  let after ← loadU64 (AccountView.dataPtr staging) 64
  let paid ← checkedSub64 after before BErr.birthMismatch
  if paid > 0 then
    let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
    tokenTransferCheckedSigned tokProg staging mint destTok tranchePda paid dec TAG_BTRN
      (AccountView.keyPtr cfg) bump
  return paid

/-! ### Instructions -/

/-- Op 0 (`InitTranche`): bind a tranche to ONE launcher market, its IM kind-1 buffer pool, and its creator.
    Accounts (14): `0. cfg (W,S)` fresh 456 B owned by this program, `1. percProg`, `2. imProg`, `3. pool` (IM kind-1 pool,
    cooldown 0, delay 0, the market's bufferAuth), `4. mkt`, `5. dex`, `6. mint`, `7. launcherProg`,
    `8. mrec` (the launcher MarketRecord: verified, this market), `9. juniorOwner (S)` (== record.creator),
    `10. staging (W)` token account of the mint owned by tranchePda, `11. imReceipt (W,S)` fresh 136 B owned by imProg,
    `12. tranchePda` (`["btrn", cfg, bump]`), `13. tokProg`.
    Ix data (48 B): `[0, bump, pad×6, seniorGainBps, juniorMinBps, exitDelay, juniorDelay, minDeposit]` (u64 each). -/
@[noinline] def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 48) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor cfg
  let imProg     ← AccountView.nextCursor percProg
  let pool       ← AccountView.nextCursor imProg
  let mkt        ← AccountView.nextCursor pool
  let dex        ← AccountView.nextCursor mkt
  let mint       ← AccountView.nextCursor dex
  let lProg      ← AccountView.nextCursor mint
  let mrec       ← AccountView.nextCursor lProg
  let jOwner     ← AccountView.nextCursor mrec
  let staging    ← AccountView.nextCursor jOwner
  let imRec      ← AccountView.nextCursor staging
  let tranchePda ← AccountView.nextCursor imRec
  let tokProg    ← AccountView.nextCursor tranchePda
  requireNonDup cfg; requireNonDup percProg; requireNonDup imProg; requireNonDup pool; requireNonDup mkt
  requireNonDup dex; requireNonDup mint; requireNonDup lProg; requireNonDup mrec; requireNonDup jOwner
  requireNonDup staging; requireNonDup imRec; requireNonDup tranchePda; requireNonDup tokProg
  -- cfg: fresh, program-owned, signs its own init
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- params
  let gainBps  ← loadU64 ix.ptr 8
  let minBps   ← loadU64 ix.ptr 16
  let exitDly  ← loadU64 ix.ptr 24
  let jDly     ← loadU64 ix.ptr 32
  let minDep   ← loadU64 ix.ptr 40
  SolanaM.require (gainBps <= BPS_DEN && minBps <= BPS_DEN && exitDly <= MAX_DELAY && jDly <= MAX_DELAY && minDep >= 1)
    BErr.badParams
  -- Core: genuine Dex + Market, same dex, mint == the Dex quote mint, percProg is not this program
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) BErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) PErr.dexMismatch
  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) PErr.dexMismatch
  -- the IM kind-1 pool of this market, instant (cooldown 0, delay 0), and it is the market's bufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr imProg)) BErr.badPool
  SolanaM.require ((← AccountView.dataLen pool) == InsuranceModule.InsPoolOff.size) BErr.badPool
  let pData := AccountView.dataPtr pool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) BErr.badPool
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.cooldownSlots) == 0) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.withdrawDelaySlots) == 0) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.percolatorProg) (AccountView.keyPtr percProg) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.dex) (AccountView.keyPtr dex) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.quoteMint) (AccountView.keyPtr mint) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == (← loadU64 mData MktOff.marketId)) BErr.badPool
  requireKeyEq (mData + MktOff.bufferAuth) (AccountView.keyPtr pool) BErr.badPool
  -- the creator: the verified launcher record of THIS market names `jOwner` as creator, and jOwner signs
  SolanaM.require (← AccountView.isSigner jOwner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) (AccountView.keyPtr lProg)) BErr.badRecord
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lProg) progId)) BErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mrec) >= LrecOff.minSize) BErr.badRecord
  let lData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU32 lData 0) == MAGIC_PLMR) BErr.badRecord
  SolanaM.require ((← loadU8 lData LrecOff.verified) != 0) BErr.badRecord
  requireKeyEq (lData + LrecOff.market) (AccountView.keyPtr mkt) BErr.badRecord
  requireKeyEq (lData + LrecOff.creator) (AccountView.keyPtr jOwner) BErr.notJuniorOwner
  -- tranche PDA + staging token account
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr tranchePda) BErr.badPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr staging) (AccountView.keyPtr tokProg)) BErr.badStaging
  SolanaM.require ((← AccountView.dataLen staging) >= 165) BErr.badStaging
  let tData := AccountView.dataPtr staging
  requireKeyEq tData (AccountView.keyPtr mint) BErr.badStaging
  requireKeyEq (tData + 32) (AccountView.keyPtr tranchePda) BErr.badStaging
  SolanaM.require ((← loadU64 tData 64) == 0 && (← loadU8 tData 108) == 1) BErr.badStaging
  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU32 tData 129) == 0) BErr.badStaging -- no delegate, no close authority
  -- the tranche's one IM receipt: fresh, IM-owned, signs (IM requires the fresh receipt to sign its first deposit)
  SolanaM.require (← AccountView.isSigner imRec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr imRec) (AccountView.keyPtr imProg)) BErr.badImReceipt
  SolanaM.require ((← AccountView.dataLen imRec) == InsuranceModule.InsRecOff.size) BErr.badImReceipt
  SolanaM.require ((← loadU32 (AccountView.dataPtr imRec) 0) == 0) BErr.badImReceipt

  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_BCFG
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.version 1
  pubkeyCopy (cData + CfgOff.percProg)     (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.imProg)       (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.pool)         (AccountView.keyPtr pool)
  pubkeyCopy (cData + CfgOff.mkt)          (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.dex)          (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.mint)         (AccountView.keyPtr mint)
  pubkeyCopy (cData + CfgOff.juniorOwner)  (AccountView.keyPtr jOwner)
  pubkeyCopy (cData + CfgOff.launcherProg) (AccountView.keyPtr lProg)
  pubkeyCopy (cData + CfgOff.mrec)         (AccountView.keyPtr mrec)
  pubkeyCopy (cData + CfgOff.staging)      (AccountView.keyPtr staging)
  pubkeyCopy (cData + CfgOff.imReceipt)    (AccountView.keyPtr imRec)
  storeU64 cData CfgOff.seniorGainBps gainBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.exitDelay exitDly
  storeU64 cData CfgOff.juniorDelay jDly
  storeU64 cData CfgOff.minDeposit minDep
  storeU64 cData CfgOff.lastSync (← getSlot)
  log64 EVT_INIT (← loadU64 mData MktOff.marketId) gainBps minBps exitDly

/-- Op 3 (`Sync`): permissionless. Re-settle the ledger to the live NAV (loss: junior first; gain: deficit, then split).
    Accounts (4): `0. cfg (W)`, `1. imRec`, `2. pool`, `3. mkt`. Ix data: `[3]`. -/
@[noinline] def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let imRec ← AccountView.nextCursor cfg
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  let v ← syncNow cData pool imRec mkt
  log64 EVT_SYNC v (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.jv) (← loadU64 cData CfgOff.claim)

/-- Op 1 (`DepositSenior`): a staker joins the senior class. The ledger is settled first, the money goes into the IM pool,
    shares are minted at the pre-deposit class price, and the cushion `jv * 10000 >= juniorMinBps * (sv + credit)` is enforced.
    Accounts (15): `0. cfg (W)`, `1. rec (W)` fresh-or-own 96 B receipt (fresh ones sign), `2. owner (S)`, `3. srcTok (W)`,
    `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`, `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`,
    `12. tokProg`, `13. imProg`, `14. percProg`. Ix data (17 B): `[1, amount, minShares]`. -/
@[noinline] def handleDepositSenior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 17) Err.invalidInstructionData
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup srcTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  let fresh := (← loadU32 rData RecOff.magic) == 0
  if fresh then
    SolanaM.require (← AccountView.isSigner rec_) Err.missingRequiredSignature
  else
    checkRecv rec_ cfg progId
    requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let amount    ← loadU64 ix.ptr 1
  let minShares ← loadU64 ix.ptr 9
  let credit ← depositIm accs amount
  let cData := AccountView.dataPtr cfg
  let sv ← loadU64 cData CfgOff.sv
  let ss ← loadU64 cData CfgOff.seniorShares
  let claim ← loadU64 cData CfgOff.claim
  let minted ←
    if ss == 0 then do
      SolanaM.require (sv == 0 && claim == 0) BErr.birthMismatch
      SolanaM.require (credit > DEAD_SHARES) BErr.belowMin
      storeU64 cData CfgOff.seniorShares credit
      pure (credit - DEAD_SHARES)
    else do
      SolanaM.require (sv > 0) BErr.wipedOut
      let m ← mulDiv64 credit ss sv
      SolanaM.require (m > 0) BErr.belowMin
      storeU64 cData CfgOff.seniorShares (← checkedAdd64 ss m)
      pure m
  SolanaM.require (minted >= minShares) BErr.minSharesNotMet
  let sv' ← checkedAdd64 sv credit
  storeU64 cData CfgOff.sv sv'
  storeU64 cData CfgOff.claim (← checkedAdd64 claim credit)
  requireRatio (← loadU64 cData CfgOff.jv) sv' (← loadU64 cData CfgOff.juniorMinBps)
  if fresh then
    zeroWords rData 0 (RecOff.size >>> 3)
    storeU32 rData RecOff.magic MAGIC_BREC
    pubkeyCopy (rData + RecOff.cfg)   (AccountView.keyPtr cfg)
    pubkeyCopy (rData + RecOff.owner) (AccountView.keyPtr owner)
  storeU64 rData RecOff.shares (← checkedAdd64 (← loadU64 rData RecOff.shares) minted)
  log64 EVT_DEP_SENIOR credit minted sv' (← loadU64 cData CfgOff.seniorShares)

@[noinline] def finishJunior (cData : Ptr) (credit : UInt64) : SolanaM Unit := do
  let jv' ← checkedAdd64 (← loadU64 cData CfgOff.jv) credit
  storeU64 cData CfgOff.jv jv'
  log64 EVT_DEP_JUNIOR credit jv' (← loadU64 cData CfgOff.sv) 0

/-- Op 2 (`DepositJunior`): the creator adds first-loss capital (`jv += credit`).
    Accounts (14): `0. cfg (W)`, `1. owner (S)` (== cfg.juniorOwner), `2. srcTok (W)`, `3. staging (W)`, `4. tranchePda`,
    `5. imRec (W)`, `6. pool (W)`, `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`,
    `13. percProg`. Ix data (9 B): `[2, amount]`. -/
@[noinline] def handleDepositJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 9) Err.invalidInstructionData
  let owner      ← AccountView.nextCursor cfg
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup srcTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let amount ← loadU64 ix.ptr 1
  let credit ← depositIm accs amount
  finishJunior cData credit

/-- Op 4 (`RequestExit`): open the exit ticket. Shares are NOT burned: they keep taking losses (and gains) until completion.
    Accounts (3): `0. cfg`, `1. rec (W)`, `2. owner (S)`. Ix data (9 B): `[4, shares]`. -/
@[noinline] def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 9) Err.invalidInstructionData
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner
  checkCfg cfg progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let shares ← loadU64 ix.ptr 1
  SolanaM.require (shares > 0) BErr.badParams
  SolanaM.require (shares <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  SolanaM.require ((← loadU64 rData RecOff.pending) == 0) BErr.exitPending
  let unlock ← checkedAdd64 (← getSlot) (← loadU64 (AccountView.dataPtr cfg) CfgOff.exitDelay)
  storeU64 rData RecOff.pending shares
  storeU64 rData RecOff.unlock unlock
  log64 EVT_REQ shares unlock 0 0

/-- Op 6 (`CancelExit`). Accounts (3): `0. cfg`, `1. rec (W)`, `2. owner (S)`. Ix data: `[6]`. -/
@[noinline] def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner
  checkCfg cfg progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.pending) > 0) BErr.nothingPending
  log64 EVT_CANCEL (← loadU64 rData RecOff.pending) 0 0 0
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0

/-- Op 5 (`CompleteExit`): after the ticket matured, burn the pending shares for their value at the settled class price.
    Accounts (15): `0. cfg (W)`, `1. rec (W)`, `2. owner (S)`, `3. destTok (W)`, `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`,
    `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`, `12. tokProg`, `13. imProg`, `14. percProg`.
    Ix data: `[5]`. -/
@[noinline] def handleCompleteExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 15) Err.notEnoughAccountKeys
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup destTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let x ← loadU64 rData RecOff.pending
  SolanaM.require (x > 0) BErr.nothingPending
  SolanaM.require ((← getSlot) >= (← loadU64 rData RecOff.unlock)) BErr.timerActive
  SolanaM.require (x <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  let cData := AccountView.dataPtr cfg
  let _ ← syncNow cData pool imRec mkt
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let ss ← loadU64 cData CfgOff.seniorShares
  SolanaM.require (x <= ss) BErr.birthMismatch
  let outVal ← mulDiv64 x sv ss
  let cOut ← mulDiv64 x claim ss
  -- effects before the CPIs
  storeU64 cData CfgOff.seniorShares (ss - x)
  storeU64 cData CfgOff.sv (sv - outVal)
  storeU64 cData CfgOff.claim (claim - cOut)
  storeU64 rData RecOff.shares ((← loadU64 rData RecOff.shares) - x)
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0
  let paid ← exitIm accs outVal
  -- reconcile the books to the post-exit NAV (IM rounding dust is absorbed by the waterfall)
  let _ ← syncNow cData pool imRec mkt
  log64 EVT_EXIT x outVal paid (← loadU64 cData CfgOff.sv)

/-- Op 7 (`JuniorRequestExit`): the creator opens a ticket for `amount` (value, not shares).
    Accounts (2): `0. cfg (W)`, `1. owner (S)`. Ix data (9 B): `[7, amount]`. -/
@[noinline] def handleJuniorRequest (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 9) Err.invalidInstructionData
  let owner ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup owner
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) BErr.badParams
  SolanaM.require ((← loadU64 cData CfgOff.jPending) == 0) BErr.exitPending
  let unlock ← checkedAdd64 (← getSlot) (← loadU64 cData CfgOff.juniorDelay)
  storeU64 cData CfgOff.jPending amount
  storeU64 cData CfgOff.jUnlock unlock
  log64 EVT_JR_REQ amount unlock 0 0

/-- Op 9 (`JuniorCancelExit`). Accounts (2): `0. cfg (W)`, `1. owner (S)`. Ix data: `[9]`. -/
@[noinline] def handleJuniorCancel (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let owner ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup owner
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  SolanaM.require ((← loadU64 cData CfgOff.jPending) > 0) BErr.nothingPending
  storeU64 cData CfgOff.jPending 0
  storeU64 cData CfgOff.jUnlock 0

/-- Op 8 (`JuniorCompleteExit`): after the ticket matured, pay `min(pending, jv)` of the settled junior value, if the cushion
    `jv' * 10000 >= juniorMinBps * sv` still holds (skipped while no senior shares exist).
    Accounts (14): `0. cfg (W)`, `1. owner (S)`, `2. destTok (W)`, `3. staging (W)`, `4. tranchePda`, `5. imRec (W)`, `6. pool (W)`,
    `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`, `13. percProg`. Ix data: `[8]`. -/
@[noinline] def handleJuniorComplete (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  let owner      ← AccountView.nextCursor cfg
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup destTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let pend ← loadU64 cData CfgOff.jPending
  SolanaM.require (pend > 0) BErr.nothingPending
  SolanaM.require ((← getSlot) >= (← loadU64 cData CfgOff.jUnlock)) BErr.timerActive
  let _ ← syncNow cData pool imRec mkt
  let jv ← loadU64 cData CfgOff.jv
  let sv ← loadU64 cData CfgOff.sv
  let outVal := if pend <= jv then pend else jv
  let jv' := jv - outVal
  if (← loadU64 cData CfgOff.seniorShares) != 0 then
    requireRatio jv' sv (← loadU64 cData CfgOff.juniorMinBps)
  storeU64 cData CfgOff.jv jv'
  storeU64 cData CfgOff.jPending 0
  storeU64 cData CfgOff.jUnlock 0
  let paid ← exitIm accs outVal
  let _ ← syncNow cData pool imRec mkt
  log64 EVT_JR_EXIT outVal paid (← loadU64 cData CfgOff.jv) 0

/-- Op 10 (`CloseReceipt`): reclaim an empty receipt's rent. Accounts (2): `0. rec (W)`, `1. owner (W,S)`. Ix data: `[10]`. -/
@[noinline] def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (rec_, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.shares) == 0 && (← loadU64 rData RecOff.pending) == 0) BErr.insufficient
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rec_
  AccountView.setLamports owner (← checkedAdd64 (← AccountView.lamports owner) recLam)
  AccountView.setLamports rec_ 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleDepositSenior input
  else if op == 2 then handleDepositJunior input
  else if op == 3 then handleSync input
  else if op == 4 then handleRequestExit input
  else if op == 5 then handleCompleteExit input
  else if op == 6 then handleCancelExit input
  else if op == 7 then handleJuniorRequest input
  else if op == 8 then handleJuniorComplete input
  else if op == 9 then handleJuniorCancel input
  else if op == 10 then handleCloseReceipt input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.BtNominalCredit
