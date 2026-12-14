/-
  Companions.EarnTranche
  Senior/junior Earn tranches with fungible SPL share mints over Toly's UNMODIFIED
  `Percolator.PercolatorVault` (percolator-lean d8dee78 + lean-svm 4adb202), written in the style of
  his companions (zero admin after init, client pre-created program-owned accounts that sign their own
  initialisation, PDA authority `["etrn", cfg, bump]`, raw CPIs, pure `Nat` model + theorems in the file).

  What this program is: the TRANCHE PDA is the depositor and receipt owner of ONE PercolatorVault receipt
  (PV owner = depositor signer, PV:1262, 1283-1287; the receipt account signs its first deposit, PV:1279).
  Users hold SPL tranche shares; PV never sees them.

  Waterfall (the RC rule, `vault_lp_v18.rs:80` `tranche_split`): with `C` the senior claim and `NAV` the value of
  the tranche's non-ticket PV shares,
      senior value = min(NAV, C),   junior value = NAV - senior value.
  `C` changes only at explicit events: a senior deposit (+a), a senior exit (-floor(s*C/S)), and a
  GAIN crystallisation at `Sync`: `C += floor((NAV - hw) * seniorTargetBps / 10^4)` where `hw` is the
  high-water mark of NAV (net of flows). Because the split is a function of `(NAV, C)` only, sync timing cannot
  move value between tranches; and gains below `hw` (loss recovery) never bump `C`.

  Exits: a user burns tranche shares into an `ExitTicket`; the tranche CPIs PV `RequestWithdrawVault` for
  `p = floor(q * pvTotalShares / pvCapital)` PV shares (q = the user's claim at the synced price). Those p PV
  shares leave the tranche's pool NAV and belong to the ticket (PV keeps them at risk and caps the upside at the
  request snapshot, PV:894-905); `CompleteExit` CPIs PV `WithdrawVault` for p after both delays and the user is paid
  exactly what PV pays. PV allows ONE pending request per receipt (PV:1599), so one ticket is open at a time.

  Instructions (1-byte opcode):
  0 InitTranche   1 Deposit   2 Sync   3 RequestExit   4 CompleteExit   5 CancelExit

  Error band 1000-1019, events 141-149 (specs/README.md).
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.PercolatorVault

namespace Companions.Variants.BadWaterfall

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Pure tranche model and proofs (0 `sorry`, 0 custom axioms)

All amounts are `Nat` quote atoms / shares. The runtime code below mirrors these functions step for step
(the link `UInt64` runtime -> `Nat` model is by structure, like Toly's `PercolatorVault` model, PV:128-443). -/

def BPS : Nat := 10_000

/-- Senior value: `min(NAV, C)` (RC `tranche_split`). -/
def seniorVal (nav claim : Nat) : Nat := min nav claim
/-- Junior value: the residual. -/
def juniorVal (nav claim : Nat) : Nat := nav - min nav claim

/-- **E1 (conservation)**: the two tranche values always add up to the NAV, for every `(NAV, C)`. -/
theorem tranche_conserves (nav claim : Nat) :
    seniorVal nav claim + juniorVal nav claim = nav := by
  unfold seniorVal juniorVal; omega

/-- **E2a (losses hit junior first)**: when NAV falls (same claim), senior value changes only after the junior
    value is 0, and a positive junior value implies the senior is whole. -/
theorem loss_senior_after_junior (nav0 nav1 claim : Nat) (h : nav1 ≤ nav0) :
    (seniorVal nav1 claim < seniorVal nav0 claim → juniorVal nav1 claim = 0) ∧
    (0 < juniorVal nav1 claim → seniorVal nav1 claim = claim ∧ seniorVal nav0 claim = claim) := by
  unfold seniorVal juniorVal; omega

/-- **E2a'**: the junior absorbs exactly `min(loss, junior)`, the senior only the excess. -/
theorem loss_split (nav loss claim : Nat) (h : loss ≤ nav) :
    juniorVal nav claim - juniorVal (nav - loss) claim ≤ loss ∧
    seniorVal nav claim - seniorVal (nav - loss) claim ≤ loss - (juniorVal nav claim - juniorVal (nav - loss) claim) := by
  unfold seniorVal juniorVal; omega

/-- Gain above the high-water mark (0 when NAV is at or below it). -/
def gainAbove (nav hw : Nat) : Nat := nav - hw

/-- Senior claim bump of one crystallisation: the senior's `bps` share of the new gain (floor; dust to junior). -/
def claimBump (nav hw bps : Nat) : Nat := (gainAbove nav hw) * bps / BPS

/-- One `Sync` step on the stored state `(claim, hw)`: bump the claim only if a senior holder exists,
    and raise the high-water mark. -/
def syncSt (nav hw claim bps ss : Nat) : Nat × Nat :=
  ((if ss = 0 then claim else claim + claimBump nav hw bps), max hw nav)

/-- **E2b (gains)**: the bump is the exact floor of the senior's share of the gain and never exceeds the gain,
    so the junior receives at least `gain - bump` (the rest of every gain). -/
theorem sync_bump_exact (nav hw bps : Nat) (hb : bps ≤ BPS) :
    claimBump nav hw bps * BPS ≤ gainAbove nav hw * bps ∧
    gainAbove nav hw * bps < (claimBump nav hw bps + 1) * BPS ∧
    claimBump nav hw bps ≤ gainAbove nav hw := by
  unfold claimBump
  refine ⟨Nat.div_mul_le_self _ _, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := gainAbove nav hw * bps) (b := BPS) (by decide)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  · have hm : gainAbove nav hw * bps ≤ gainAbove nav hw * BPS := Nat.mul_le_mul_left _ hb
    have := Nat.div_le_div_right (c := BPS) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this

/-- **Sync invariants**: after a step the high-water mark is at least the NAV, and `claim ≤ hw` is preserved
    (so the senior claim never exceeds the highest NAV ever synced, net of flows). -/
theorem sync_invariants (nav hw claim bps ss : Nat) (hb : bps ≤ BPS) (hc : claim ≤ hw) :
    nav ≤ (syncSt nav hw claim bps ss).2 ∧ (syncSt nav hw claim bps ss).1 ≤ (syncSt nav hw claim bps ss).2 := by
  have hbump := (sync_bump_exact nav hw bps hb).2.2
  unfold syncSt gainAbove at *
  by_cases hs : ss = 0
  · simp only [hs, if_true]; omega
  · simp only [hs, if_false]; omega

/-- **Crank-timing independence**: a second `Sync` at the same NAV changes nothing. -/
theorem sync_idempotent (nav hw claim bps ss : Nat) :
    syncSt nav (syncSt nav hw claim bps ss).2 (syncSt nav hw claim bps ss).1 bps ss =
      syncSt nav hw claim bps ss := by
  unfold syncSt claimBump gainAbove
  have h1 : nav - max hw nav = 0 := by omega
  have h2 : max (max hw nav) nav = max hw nav := by omega
  by_cases hs : ss = 0
  · simp [hs, h2]
  · simp [hs, h1, h2]

/-- **No double counting of a recovery**: while NAV is at or below the high-water mark the claim is unchanged. -/
theorem sync_no_bump_below_hw (nav hw claim bps ss : Nat) (h : nav ≤ hw) :
    (syncSt nav hw claim bps ss).1 = claim := by
  unfold syncSt claimBump gainAbove
  have : nav - hw = 0 := by omega
  by_cases hs : ss = 0 <;> simp [hs, this]

/-! #### Share pricing (E3, no dilution) — class level, floor rounding in favour of existing holders -/

/-- Shares minted for `a` into a class of `S` shares and value `V` (`V > 0`, `S > 0`): `floor(a*S/V)`. -/
def mintNat (a S V : Nat) : Nat := a * S / V

/-- Class claim of burning `s` of `S` shares at class value `V`: `floor(s*V/S)`. -/
def exitNat (s S V : Nat) : Nat := s * V / S

/-- **E3 (deposit, no dilution)**: after adding `a` of value and minting `mintNat a S V` shares, value per share
    does not fall: `V * (S + m) ≤ (V + a) * S`. Holds for the junior class (`V = Vj`) and, as claim per share,
    for the senior class (`V = C`). -/
theorem mint_no_dilution (a S V : Nat) (hV : 0 < V) :
    V * (S + mintNat a S V) ≤ (V + a) * S := by
  unfold mintNat
  have h : V * (a * S / V) ≤ a * S := Nat.mul_div_le (a * S) V
  calc V * (S + a * S / V) = V * S + V * (a * S / V) := Nat.mul_add _ _ _
    _ ≤ V * S + a * S := Nat.add_le_add_left h _
    _ = (V + a) * S := by rw [Nat.add_mul]

/-- **E3 (exit, no dilution)**: after burning `s ≤ S` shares and removing `exitNat s S V`, the remaining holders'
    value per share does not fall: `V * (S - s) ≤ (V - q) * S`. -/
theorem exit_no_dilution (s S V : Nat) (hs : s ≤ S) (hS : 0 < S) :
    V * (S - s) ≤ (V - exitNat s S V) * S := by
  unfold exitNat
  have hq : s * V / S * S ≤ s * V := Nat.div_mul_le_self _ _
  have hqV : s * V / S ≤ V := by
    have hm : s * V ≤ S * V := Nat.mul_le_mul_right V hs
    have := Nat.div_le_div_right (c := S) hm
    rwa [Nat.mul_div_cancel_left _ hS] at this
  rw [Nat.mul_sub, Nat.sub_mul]
  have h2 : s * V = V * s := Nat.mul_comm _ _
  have h3 : V * S - V * s ≤ V * S - s * V / S * S := by
    apply Nat.sub_le_sub_left; rw [← h2]; exact hq
  have h4 : S * V = V * S := Nat.mul_comm _ _
  omega

/-- A class never pays out more than it holds. -/
theorem exit_le_value (s S V : Nat) (hs : s ≤ S) (hS : 0 < S) : exitNat s S V ≤ V := by
  unfold exitNat
  have hm : s * V ≤ S * V := Nat.mul_le_mul_right V hs
  have := Nat.div_le_div_right (c := S) hm
  rwa [Nat.mul_div_cancel_left _ hS] at this

/-- **E3 (cross-class)**: a senior deposit of `a` (NAV and claim both rise by `a`) leaves the junior value
    unchanged, for every `(NAV, C)`. -/
theorem senior_deposit_junior_unchanged (nav claim a : Nat) :
    juniorVal (nav + a) (claim + a) = juniorVal nav claim := by
  unfold juniorVal; omega

/-- A junior deposit of `a` (NAV rises, claim fixed) leaves the senior value unchanged when the tranche is whole
    (`claim ≤ NAV`, the only state in which the program accepts deposits). -/
theorem junior_deposit_senior_unchanged (nav claim a : Nat) (h : claim ≤ nav) :
    seniorVal (nav + a) claim = seniorVal nav claim := by
  unfold seniorVal; omega

/-- A senior exit at a whole tranche pays exactly the claim slice (`Vs = C`), so the claim falls by the payout
    and the junior value is unchanged. -/
theorem senior_exit_healthy (nav claim s S : Nat) (h : claim ≤ nav) :
    exitNat s S (seniorVal nav claim) = exitNat s S claim := by
  unfold seniorVal; simp [Nat.min_eq_right h]

/-- An impaired senior (`NAV < C`) is paid at most its claim slice, so the claim is never reduced by less than
    what is paid (the per-share claim of the remaining holders cannot fall). -/
theorem senior_exit_impaired_le_slice (nav claim s S : Nat) :
    exitNat s S (seniorVal nav claim) ≤ exitNat s S claim := by
  unfold exitNat seniorVal
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s (Nat.min_le_right _ _))

/-- **E4 (solvency)**: for ANY set of holders of one class with `Σ shares ≤ S`, the sum of all exit claims is at
    most the class value. This is Toly's `pv_sum_withdrawals_solvent` (PV:419) instantiated at the class:
    `exitNat b S V = pvWithdrawPayoutNat b S V` for `S ≠ 0`. -/
theorem exit_sum_solvent (S V : Nat) (xs : List Nat) (hsum : xs.sum ≤ S) :
    (xs.map (fun b => PercolatorVault.pvWithdrawPayoutNat b S V)).sum ≤ V :=
  PercolatorVault.pv_sum_withdrawals_solvent S V xs hsum

theorem exitNat_eq_pv (s S V : Nat) (hS : S ≠ 0) :
    exitNat s S V = PercolatorVault.pvWithdrawPayoutNat s S V := by
  unfold exitNat PercolatorVault.pvWithdrawPayoutNat; simp [hS]

/-- PV shares reserved for a claim `q`: `p = floor(q * T / cap)` (T = PV totalShares, cap = PV realized capital). -/
def pvSharesFor (q T cap : Nat) : Nat := q * T / cap

/-- **E4 (ticket)**: the PV value of the reserved shares never exceeds the claim: `floor(p*cap/T) ≤ q`. -/
theorem ticket_value_le_claim (q T cap : Nat) (hT : 0 < T) (hcap : 0 < cap) :
    pvSharesFor q T cap * cap / T ≤ q := by
  unfold pvSharesFor
  have h1 : q * T / cap * cap ≤ q * T := Nat.div_mul_le_self _ _
  have := Nat.div_le_div_right (c := T) h1
  rwa [Nat.mul_div_cancel _ hT] at this

/-- **E3 (ticket)**: removing the `p` reserved PV shares lowers the pool NAV `floor(R*cap/T)` by at most the
    claim `q`: `floor(R*cap/T) ≤ floor((R-p)*cap/T) + q`, so the remaining holders are charged at most `q`. -/
theorem ticket_pool_charge_le_claim (R q T cap : Nat) (hT : 0 < T) (hcap : 0 < cap)
    (hp : pvSharesFor q T cap ≤ R) :
    R * cap / T ≤ (R - pvSharesFor q T cap) * cap / T + q := by
  have h1 : pvSharesFor q T cap * cap ≤ q * T := Nat.div_mul_le_self _ _
  have h2 : R * cap = (R - pvSharesFor q T cap) * cap + pvSharesFor q T cap * cap := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  have h3 : R * cap ≤ (R - pvSharesFor q T cap) * cap + q * T := by omega
  have h4 := Nat.div_le_div_right (c := T) h3
  rwa [Nat.add_mul_div_right _ _ hT] at h4

/-- **E5 (delay)**: a ticket unlocks at `max(PV unlock, request + withdrawDelay)`, so it can complete only after both. -/
def ticketUnlock (pvUnlock reqSlot wdDelay : Nat) : Nat := max pvUnlock (reqSlot + wdDelay)

theorem ticket_unlock_ge (pvUnlock reqSlot wdDelay now : Nat) (h : ticketUnlock pvUnlock reqSlot wdDelay ≤ now) :
    pvUnlock ≤ now ∧ reqSlot + wdDelay ≤ now := by
  unfold ticketUnlock at h; omega

/-! #### Junior cover (`juniorMinBps`) -/

/-- `ceil(x * bps / 10^4)`. -/
def ceilBps (x bps : Nat) : Nat := (x * bps + (BPS - 1)) / BPS

/-- The cover check: the junior value must be at least `ceil(C * minBps / 10^4)`. -/
def coverOk (vj claim minBps : Nat) : Bool := decide (ceilBps claim minBps ≤ vj)

/-- The cover check is sound: it implies `vj * 10^4 ≥ claim * minBps`. -/
theorem cover_ok_sound (vj claim minBps : Nat) (h : coverOk vj claim minBps = true) :
    claim * minBps ≤ vj * BPS := by
  unfold coverOk ceilBps at h
  have h' : (claim * minBps + (BPS - 1)) / BPS ≤ vj := of_decide_eq_true h
  have h2 : claim * minBps + (BPS - 1) < (vj + 1) * BPS := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < BPS)).mp (Nat.lt_succ_of_le h')
    exact this
  unfold BPS at *
  omega

/-! ### Constants, offsets, errors -/

def MAGIC_ETRN : UInt32 := 0x4E525445 -- "ETRN"
def MAGIC_ETKT : UInt32 := 0x544B5445 -- "ETKT"
def TAG_ETRN   : UInt32 := 0x6E727465 -- "etrn"
def EVT_INIT     : UInt64 := 141
def EVT_DEPOSIT  : UInt64 := 142
def EVT_SYNC     : UInt64 := 143
def EVT_REQUEST  : UInt64 := 144
def EVT_COMPLETE : UInt64 := 145
def EVT_CANCEL   : UInt64 := 146
def DEAD : UInt64 := 1_000 -- permanent dead shares per class (PV:DEAD_PV_SHARES)

namespace TErr
  def progMismatch   : UInt64 := 1000
  def dexMismatch    : UInt64 := 1001
  def mintMismatch   : UInt64 := 1002
  def pvMismatch     : UInt64 := 1003
  def badPda         : UInt64 := 1004
  def badParams      : UInt64 := 1005
  def impaired       : UInt64 := 1006
  def coverViolated  : UInt64 := 1007
  def sharesZero     : UInt64 := 1008
  def slippage       : UInt64 := 1009
  def ticketBusy     : UInt64 := 1010
  def ticketMismatch : UInt64 := 1011
  def delayActive    : UInt64 := 1012
  def badDestination : UInt64 := 1013
  def supplyMismatch : UInt64 := 1014
  def navMismatch    : UInt64 := 1015
  def exitTooSmall   : UInt64 := 1016
  def lastPvShare    : UInt64 := 1017
  def badTail        : UInt64 := 1018
  def notPending     : UInt64 := 1019
end TErr

/-! #### `TrancheCfg` (448 B) and `ExitTicket` (128 B) -/

namespace CfgOff
  def size            : UInt64 := 448
  def magic           : UInt64 := 0   -- u32 "ETRN"
  def version         : UInt64 := 4   -- u8 (1)
  def pdaBump         : UInt64 := 5   -- u8 (bump of ["etrn", cfg])
  def nVaults         : UInt64 := 6   -- u8 (1 in this version; layout reserves the multi-vault meta-vault GAP)
  def percProg        : UInt64 := 8
  def dex             : UInt64 := 40
  def quoteMint       : UInt64 := 72
  def pvProg          : UInt64 := 104
  def pvVault         : UInt64 := 136
  def pvReceipt       : UInt64 := 168
  def pvPortfolio     : UInt64 := 200
  def seniorMint      : UInt64 := 232
  def juniorMint      : UInt64 := 264
  def seniorTargetBps : UInt64 := 296 -- u64: senior share of NAV gains above the high-water mark
  def juniorMinBps    : UInt64 := 304 -- u64: min junior cover (junior value >= ceil(C * bps / 1e4))
  def withdrawDelay   : UInt64 := 312 -- u64: tranche delay in slots after a request (>= PV delay)
  def seniorShares    : UInt64 := 320 -- u64 (incl. dead shares)
  def juniorShares    : UInt64 := 328
  def seniorDead      : UInt64 := 336 -- u64 (shares counted but never minted)
  def juniorDead      : UInt64 := 344
  def seniorClaim     : UInt64 := 352 -- u64 C
  def hwNav           : UInt64 := 360 -- u64 high-water mark
  def navLast         : UInt64 := 368 -- u64 pool NAV at the last state change (informational)
  def lastSyncSlot    : UInt64 := 376
  def ticketOpen      : UInt64 := 384 -- u64 (0 / 1)
  def openTicket      : UInt64 := 392 -- Pubkey
  def ticketCount     : UInt64 := 424 -- u64
end CfgOff

namespace TktOff
  def size        : UInt64 := 128
  def magic       : UInt64 := 0   -- u32 "ETKT"
  def class_      : UInt64 := 4   -- u8 (0 senior, 1 junior)
  def cfg         : UInt64 := 8
  def owner       : UInt64 := 40  -- Pubkey (owner of the destination token account)
  def shares      : UInt64 := 72  -- u64 tranche shares burned
  def claim       : UInt64 := 80  -- u64 q at request
  def pvShares    : UInt64 := 88  -- u64 p
  def requestSlot : UInt64 := 96
  def unlockSlot  : UInt64 := 104
  def ticketNo    : UInt64 := 112
end TktOff

theorem tranche_layout_sizes_valid :
    CfgOff.ticketCount + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    TktOff.ticketNo + 8 ≤ TktOff.size ∧ TktOff.size % 8 == 0 ∧
    CfgOff.openTicket + 32 ≤ CfgOff.ticketCount := by
  decide

/-! ### Runtime helpers (the same shapes as `Companions.Launcher` / Toly's companions) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["etrn", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array. -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_ETRN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (copy of the 3-seed PDA check of
    `Companions.Launcher.verifyPda3` / Toly's `RewardModule.verifyRewAuthPda`, RM:524-544). -/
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
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_ETRN) PErr.invalidMagic

/-- The tranche PDA `["etrn", cfg, bump]` (bump from the cfg), not a signer in the outer transaction. -/
def checkTranchePda (cfg pda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner pda)) TErr.badPda
  verifyPda3 TAG_ETRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.pdaBump)
    progId (AccountView.keyPtr pda) TErr.badPda

/-- SPL token account `tok` (classic program) of mint `mintKey` whose token owner is `ownerKey`. -/
def checkTok (tok : AccountView) (mintKeyPtr ownerKeyPtr : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr tok)) err
  SolanaM.require ((← AccountView.dataLen tok) >= 165) err
  let t := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq t mintKeyPtr) err
  SolanaM.require (← pubkeyEq (t + 32) ownerKeyPtr) err
  SolanaM.require ((← loadU8 t 108) == 1) err

def tokAmount (tok : AccountView) : SolanaM UInt64 := loadU64 (AccountView.dataPtr tok) 64

/-- Pool NAV from the raw PV state: `floor((receipt.shares - receipt.pending) * (capital + lockedMm) / totalShares)`
    (the value of the tranche's non-ticket PV shares, PV withdrawal NAV = realised capital, PV:1389-1407).
    Freshness is NOT checked here: every caller either runs Toly's `loadFreshPvNav` or CPIs a PV instruction that
    does (PV deposit / request / withdraw), which reverts the whole transaction on stale legs. 0 before the first deposit. -/
@[noinline] def poolNavRaw (vData rData pData : Ptr) : SolanaM UInt64 := do
  if (← loadU32 rData PercolatorVault.PvRecOff.magic) != PercolatorVault.MAGIC_PVREC then pure 0
  else do
    let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
    let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
    let pend  ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
    let cap   ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
    SolanaM.require (recSh >= pend) TErr.pvMismatch
    if totSh == 0 then pure 0 else mulDiv64 (recSh - pend) cap totSh

/-- `Sync` step on the stored state (`syncSt`): bump the senior claim by the senior's share of the gain above the
    high-water mark (only if a senior holder exists) and raise the high-water mark. -/
@[noinline] def syncCfg (cData : Ptr) (nav : UInt64) : SolanaM Unit := do
  let hw    ← loadU64 cData CfgOff.hwNav
  let claim ← loadU64 cData CfgOff.seniorClaim
  let ss    ← loadU64 cData CfgOff.seniorShares
  let bps   ← loadU64 cData CfgOff.seniorTargetBps
  let gain  := if nav > hw then nav - hw else 0
  let bump  ← if ss == 0 then pure 0 else mulDiv64 gain bps BPS_DEN
  storeU64 cData CfgOff.seniorClaim (← checkedAdd64 claim bump)
  storeU64 cData CfgOff.hwNav (if nav > hw then nav else hw)

/-- Pins of the PV accounts a tranche instruction was given against the cfg. -/
def checkPvAccounts (cData : Ptr) (vault receipt vaultPfl percProg : AccountView) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr vault)    (cData + CfgOff.pvVault)     TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr receipt)  (cData + CfgOff.pvReceipt)   TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr vaultPfl) (cData + CfgOff.pvPortfolio) TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg)    TErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (cData + CfgOff.pvProg)) TErr.pvMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (cData + CfgOff.pvProg)) TErr.pvMismatch

/-- Forward `n` accounts of the caller's list (from `cur`) into CPI `metas`/`infos` with the caller's own
    writable / signer flags; index `pdaIdx` is the tranche PDA and is marked signer (the CPI signs it by seeds). -/
def fwdLoop (cur : AccountView) (metas infos : Ptr) (i n pdaIdx : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      requireNonDup cur
      let w ← AccountView.isWritable cur
      let s ← AccountView.isSigner cur
      writeMeta (metas + i * 16) cur (if w then 1 else 0) (if s || i == pdaIdx then 1 else 0)
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < n then
        let next ← AccountView.nextCursor cur
        fwdLoop next metas infos (i + 1) n pdaIdx
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- ONE outlined CPI into Toly's PercolatorVault (program `pvProg`) with EXACTLY `n` accounts (a literal at every call
    site: the sBPF spill check is interprocedural and needs the `sol_invoke_signed_c` account count to be a known
    constant, lean-svm SpillSafe.lean:301-310). The accounts are the caller's `n` accounts starting at `tail` (the PV
    account order of the op; the client builds them with Toly's own builders); position 2 (`depositor` / `owner`) is the
    tranche PDA signed by `["etrn", cfg, bump]`.
    Data: `[op, a1 (u64), a2 (u64)]` (17 B; PV reads `>= 9` B for withdraw / request and `>= 17` for deposit). -/
@[noinline] def cpiPv (pvProg tail : AccountView) (n : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n <= 16) TErr.badTail
  let buf ← stackAlloc 1296
  let metas := buf + 40
  let infos := buf + 296
  let data  := buf + 1192
  let sbuf  := buf + 1224
  storeU8  data 0 op
  storeU64 data 1 a1
  storeU64 data 9 a2
  fwdLoop tail metas infos 0 n 2
  writeInstruction buf (AccountView.keyPtr pvProg) metas n data 17
  let signersArr ← writeTrSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos n signersArr 1
  SolanaM.require (rc == 0) rc

/-- Dispatch the PV account count (3, or 5 .. 16, accounts from `tail`) to a literal-count `cpiPv`. -/
def cpiPvAny (pvProg tail : AccountView) (cnt : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  if cnt == 3 then cpiPv pvProg tail 3 op a1 a2 cfgKeyPtr bump
  else if cnt == 5 then cpiPv pvProg tail 5 op a1 a2 cfgKeyPtr bump
  else if cnt == 6 then cpiPv pvProg tail 6 op a1 a2 cfgKeyPtr bump
  else if cnt == 7 then cpiPv pvProg tail 7 op a1 a2 cfgKeyPtr bump
  else if cnt == 8 then cpiPv pvProg tail 8 op a1 a2 cfgKeyPtr bump
  else if cnt == 9 then cpiPv pvProg tail 9 op a1 a2 cfgKeyPtr bump
  else if cnt == 10 then cpiPv pvProg tail 10 op a1 a2 cfgKeyPtr bump
  else if cnt == 11 then cpiPv pvProg tail 11 op a1 a2 cfgKeyPtr bump
  else if cnt == 12 then cpiPv pvProg tail 12 op a1 a2 cfgKeyPtr bump
  else if cnt == 13 then cpiPv pvProg tail 13 op a1 a2 cfgKeyPtr bump
  else if cnt == 14 then cpiPv pvProg tail 14 op a1 a2 cfgKeyPtr bump
  else if cnt == 15 then cpiPv pvProg tail 15 op a1 a2 cfgKeyPtr bump
  else if cnt == 16 then cpiPv pvProg tail 16 op a1 a2 cfgKeyPtr bump
  else SolanaM.fail TErr.badTail

/-- Mint check for a share mint at `mintPtr`: the SPL supply equals `shares - dead` (the cfg ledger). -/
def checkSupply (mint : AccountView) (cData : Ptr) (sharesOff deadOff : UInt64) : SolanaM Unit := do
  let supply ← loadU64 (AccountView.dataPtr mint) 36
  let sh ← loadU64 cData sharesOff
  let dd ← loadU64 cData deadOff
  SolanaM.require (sh >= dd && supply == sh - dd) TErr.supplyMismatch

/-- Class pick: 0 = senior, 1 = junior (any other byte is refused). -/
def classOk (c : UInt8) : SolanaM Unit := SolanaM.require (c == 0 || c == 1) TErr.badParams

/-- `ceil(x * bps / 10^4)` on UInt64 (mirrors `ceilBps`). -/
def ceilBpsU (x bps : UInt64) : SolanaM UInt64 := mulDiv64Ceil x bps BPS_DEN

/-- Model of a deposit of `aEff` into class `cls`, applied to the cfg (after `syncCfg navPre`):
    - senior: genesis `(a - DEAD, a)`, else `m = floor(a*Ss/C)`; `C += a`; junior unchanged;
    - junior: `pvMintSharesNat a Sj Vj`;
    both require a whole tranche (`NAV >= C`) and `hw += a` (net-of-flow high-water mark).
    Returns the minted share count. The junior cover is enforced for senior deposits. -/
@[noinline] def applyDeposit (cData : Ptr) (cls : UInt8) (navPre navPost aEff : UInt64) : SolanaM UInt64 := do
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (navPre >= claim) TErr.impaired
  let hw ← loadU64 cData CfgOff.hwNav
  storeU64 cData CfgOff.hwNav (← checkedAdd64 hw aEff)
  if cls == 0 then
    let ss ← loadU64 cData CfgOff.seniorShares
    let (m, newTot) ← if ss == 0 then do
        SolanaM.require (claim == 0 && aEff > DEAD) TErr.sharesZero
        pure (aEff - DEAD, aEff)
      else do
        SolanaM.require (claim > 0) TErr.sharesZero
        let m ← mulDiv64 aEff ss claim
        pure (m, ← checkedAdd64 ss m)
    SolanaM.require (m > 0) TErr.sharesZero
    if ss == 0 then storeU64 cData CfgOff.seniorDead (newTot - m)
    storeU64 cData CfgOff.seniorShares newTot
    let claim' ← checkedAdd64 claim aEff
    storeU64 cData CfgOff.seniorClaim claim'
    -- junior cover after the deposit: Vj = NAV' - C' (unchanged by a senior deposit)
    let vj ← checkedSub64 navPost claim'
    let need ← ceilBpsU claim' (← loadU64 cData CfgOff.juniorMinBps)
    SolanaM.require (vj >= need) TErr.coverViolated
    pure m
  else
    let sj ← loadU64 cData CfgOff.juniorShares
    let vj ← checkedSub64 navPre claim
    let (m, newTot) ← if sj == 0 then do
        SolanaM.require (aEff > DEAD) TErr.sharesZero
        pure (aEff - DEAD, ← checkedAdd64 vj aEff)
      else do
        SolanaM.require (vj > 0) TErr.sharesZero
        let m ← mulDiv64 aEff sj vj
        pure (m, ← checkedAdd64 sj m)
    SolanaM.require (m > 0) TErr.sharesZero
    if sj == 0 then storeU64 cData CfgOff.juniorDead (newTot - m)
    storeU64 cData CfgOff.juniorShares newTot
    pure m

/-! ### Instructions -/

/-- Op 0 (`InitTranche`): one-shot immutable configuration. Accounts (11):
    `0. cfg (W,S)` fresh 448 B owned by this program, `1. percProg`, `2. dex`, `3. quoteMint`, `4. pvProg`,
    `5. pvVault` (Toly's PercolatorVault, owned by `pvProg`), `6. pvReceipt` (fresh 152 B owned by `pvProg`,
    magic 0: it signs its first deposit), `7. seniorMint`, `8. juniorMint` (fresh SPL mints, authority = the PDA,
    supply 0, no freeze authority, quote decimals), `9. tranchePda`, `10. pvPortfolio` (the vault's portfolio).
    Ix data (32 B): `[0, bump, pad×6, seniorTargetBps, juniorMinBps, withdrawDelay]`. -/
def handleInitTranche (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 32) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor cfg
  let dex      ← AccountView.nextCursor percProg
  let quote    ← AccountView.nextCursor dex
  let pvProg   ← AccountView.nextCursor quote
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let sMint    ← AccountView.nextCursor receipt
  let jMint    ← AccountView.nextCursor sMint
  let pda      ← AccountView.nextCursor jMint
  let pfl      ← AccountView.nextCursor pda
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup quote; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup sMint; requireNonDup jMint; requireNonDup pda
  requireNonDup pfl
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- Core Dex
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr quote) (AccountView.dataPtr dex + DexOff.quoteMint) TErr.mintMismatch
  -- the PV vault: Toly's, owned by pvProg, bound to this Core and dex
  PercolatorVault.checkPvVault vault (AccountView.keyPtr pvProg)
  let vData := AccountView.dataPtr vault
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (AccountView.keyPtr percProg) TErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (AccountView.keyPtr dex) TErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr pfl) TErr.pvMismatch
  -- the PV receipt: fresh, owned by pvProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (AccountView.keyPtr pvProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PercolatorVault.PvRecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr receipt) 0) == 0) Err.accountAlreadyInitialized
  -- parameters
  let bump ← loadU8 ix.ptr 1
  let targetBps ← loadU64 ix.ptr 8
  let minBps ← loadU64 ix.ptr 16
  let wdDelay ← loadU64 ix.ptr 24
  SolanaM.require (targetBps <= BPS_DEN && minBps <= BPS_DEN) TErr.badParams
  SolanaM.require (wdDelay >= (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) &&
                   wdDelay <= PercolatorVault.MAX_PV_WITHDRAW_DELAY) TErr.badParams
  -- the PDA
  SolanaM.require (!(← AccountView.isSigner pda)) TErr.badPda
  verifyPda3 TAG_ETRN (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr pda) TErr.badPda
  -- share mints: classic SPL, fresh, authority = PDA, no freeze, same decimals as the quote mint
  let qDec ← loadU8 (AccountView.dataPtr quote) 44
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr sMint) (AccountView.keyPtr jMint))) PErr.aliasedAccounts
  let mintOk (m : AccountView) : SolanaM Unit := do
    SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr m)) TErr.mintMismatch
    SolanaM.require ((← AccountView.dataLen m) == 82) TErr.mintMismatch
    let d := AccountView.dataPtr m
    SolanaM.require ((← loadU32 d 0) == 1) TErr.mintMismatch
    SolanaM.require (← pubkeyEq (d + 4) (AccountView.keyPtr pda)) TErr.mintMismatch
    SolanaM.require ((← loadU64 d 36) == 0) TErr.mintMismatch
    SolanaM.require ((← loadU8 d 44) == qDec) TErr.mintMismatch
    SolanaM.require ((← loadU8 d 45) == 1) TErr.mintMismatch
    SolanaM.require ((← loadU32 d 46) == 0) TErr.mintMismatch
  mintOk sMint
  mintOk jMint
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_ETRN
  storeU8  cData CfgOff.version 1
  storeU8  cData CfgOff.pdaBump bump
  storeU8  cData CfgOff.nVaults 1
  pubkeyCopy (cData + CfgOff.percProg)    (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)         (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.quoteMint)   (AccountView.keyPtr quote)
  pubkeyCopy (cData + CfgOff.pvProg)      (AccountView.keyPtr pvProg)
  pubkeyCopy (cData + CfgOff.pvVault)     (AccountView.keyPtr vault)
  pubkeyCopy (cData + CfgOff.pvReceipt)   (AccountView.keyPtr receipt)
  pubkeyCopy (cData + CfgOff.pvPortfolio) (AccountView.keyPtr pfl)
  pubkeyCopy (cData + CfgOff.seniorMint)  (AccountView.keyPtr sMint)
  pubkeyCopy (cData + CfgOff.juniorMint)  (AccountView.keyPtr jMint)
  storeU64 cData CfgOff.seniorTargetBps targetBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.withdrawDelay wdDelay
  log64 EVT_INIT targetBps minBps wdDelay 0

/-- Op 2 (`Sync`): permissionless. Accounts (>= 5): `0. cfg (W)`, `1. vault`, `2. receipt`, `3. vaultPfl`,
    `4. percProg`, then the open legs' `Market` accounts (read-only). Runs Toly's `loadFreshPvNav` (every open leg
    refreshed in this slot) and crystallises the gain above the high-water mark. Ix data: `[2]`. -/
def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let vault    ← AccountView.nextCursor cfg
  let receipt  ← AccountView.nextCursor vault
  let vaultPfl ← AccountView.nextCursor receipt
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup vault; requireNonDup receipt; requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkPvAccounts cData vault receipt vaultPfl percProg
  let slot ← getSlot
  let nMkts := n - 5
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (_, _) ← PercolatorVault.loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx slot 2
  let nav ← poolNavRaw (AccountView.dataPtr vault) (AccountView.dataPtr receipt) (AccountView.dataPtr vaultPfl)
  syncCfg cData nav
  storeU64 cData CfgOff.navLast nav
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_SYNC nav (← loadU64 cData CfgOff.seniorClaim) (← loadU64 cData CfgOff.hwNav) slot

/-- Op 1 (`Deposit`): `user` receives SPL tranche shares for quote atoms the SAME transaction staged into
    `trTok` (the PDA-owned staging token account) with an SPL `Transfer user -> trTok` placed immediately before this
    instruction (an in-program Transfer CPI would precede the PV CPI and make the account cursors of the PV tail
    untrackable for the sBPF spill check; atomicity of the transaction gives the same guarantee: nobody else's
    instruction can run between the two).
    Accounts (>= 15): `0. cfg (W)`, `1. user (S)`, `2. shareMint (W)`, `3. userShareTok (W)`, `4. pvProg`, then the
    PV `DepositVault` account list (PV:1246) exactly as Toly's `pvDeposit` builds it: `vault, receipt,
    tranchePda (depositor), trTok (W), dex, vaultPfl, mint, dexVault, tokProg, percProg, trailing legs / ammCtx / feeds`.
    Ix data (24 B): `[1, class, pad×6, amount, minSharesOut]`. -/
def handleDeposit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 24) Err.invalidInstructionData
  let user         ← AccountView.nextCursor cfg
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let pvProg       ← AccountView.nextCursor userShareTok
  let vault        ← AccountView.nextCursor pvProg
  let receipt      ← AccountView.nextCursor vault
  let pda          ← AccountView.nextCursor receipt
  let trTok        ← AccountView.nextCursor pda
  let dex          ← AccountView.nextCursor trTok
  let vaultPfl     ← AccountView.nextCursor dex
  let mint         ← AccountView.nextCursor vaultPfl
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt
  requireNonDup pda; requireNonDup trTok; requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let amount ← loadU64 ix.ptr 8
  let minOut ← loadU64 ix.ptr 16
  SolanaM.require (amount > 0) TErr.badParams
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) TErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok trTok (AccountView.keyPtr mint) (AccountView.keyPtr pda) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  -- share mint of the class and its ledger
  if cls == 0 then do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.seniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.seniorShares CfgOff.seniorDead
  else do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.juniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.juniorShares CfgOff.juniorDead
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  -- pre-state (freshness is enforced by the PV CPI below; a stale leg reverts the whole transaction)
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let preTok ← tokAmount trTok
  SolanaM.require (preTok >= amount) TErr.navMismatch -- the staged transfer must be there
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 5) 2 amount 0 (AccountView.keyPtr cfg) bump
  SolanaM.require ((← tokAmount trTok) == preTok - amount) TErr.navMismatch -- PV pulled exactly `amount`
  let navPost ← poolNavRaw vData rData pData
  SolanaM.require (navPost > navPre) TErr.navMismatch
  let aEff := navPost - navPre
  SolanaM.require (aEff <= amount) TErr.navMismatch -- a deposit can only lose PV rounding dust, never gain
  let m ← applyDeposit cData cls navPre navPost aEff
  SolanaM.require (m >= minOut) TErr.slippage
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_ETRN (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot (← getSlot)
  log64 EVT_DEPOSIT (cls.toUInt64) aEff m navPost

/-- Common ticket / cfg checks of `CompleteExit` and `CancelExit`. -/
def checkOpenTicket (cfg ticket : AccountView) (progId : Ptr) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  let t := AccountView.dataPtr ticket
  SolanaM.require ((← loadU32 t TktOff.magic) == MAGIC_ETKT) PErr.invalidMagic
  requireKeyEq (t + TktOff.cfg) (AccountView.keyPtr cfg) TErr.ticketMismatch
  SolanaM.require ((← loadU64 cData CfgOff.ticketOpen) == 1) TErr.notPending
  requireKeyEq (cData + CfgOff.openTicket) (AccountView.keyPtr ticket) TErr.ticketMismatch

/-- Close a ticket: zero it, tombstone it and return its rent to `wallet` (as `PercolatorVault.pvApplyWithdrawReceipt`). -/
def closeTicket (cData : Ptr) (ticket wallet : AccountView) : SolanaM Unit := do
  let t := AccountView.dataPtr ticket
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_CLOSED
  let tl ← AccountView.lamports ticket
  let wl ← AccountView.lamports wallet
  AccountView.setLamports wallet (← checkedAdd64 wl tl)
  AccountView.setLamports ticket 0
  storeU64 cData CfgOff.ticketOpen 0
  zeroWords cData CfgOff.openTicket 4

/-- Op 3 (`RequestExit`): the user burns `shares` of a class into an `ExitTicket`; the tranche queues the matching PV
    shares with PV `RequestWithdrawVault` (PV:1573). Only one ticket is open at a time (PV allows one pending request
    per receipt, PV:1599). Accounts (>= 12): `0. cfg (W)`, `1. ticket (W,S)` fresh `TktOff.size` B owned by this program,
    `2. user (S)`, `3. userShareTok (W)`, `4. shareMint (W)`, `5. tokProg`, `6. pvProg`, then the PV request list
    (Toly's `pvRequestWithdraw`): `vault, receipt, tranchePda (owner), vaultPfl, percProg, open legs' markets`.
    Ix data (24 B): `[3, class, pad×6, shares, minClaim]`. -/
def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 24) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let userShareTok ← AccountView.nextCursor user
  let shareMint    ← AccountView.nextCursor userShareTok
  let tokProg      ← AccountView.nextCursor shareMint
  let pvProg       ← AccountView.nextCursor tokProg
  let vault        ← AccountView.nextCursor pvProg
  let receipt      ← AccountView.nextCursor vault
  let pda          ← AccountView.nextCursor receipt
  let vaultPfl     ← AccountView.nextCursor pda
  let percProg     ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup userShareTok
  requireNonDup shareMint; requireNonDup tokProg; requireNonDup pvProg; requireNonDup vault
  requireNonDup receipt; requireNonDup pda; requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- the ticket: fresh, owned by this program, signs its own init
  SolanaM.require (← AccountView.isSigner ticket) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr ticket) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require ((← loadU64 cData CfgOff.ticketOpen) == 0) TErr.ticketBusy
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let shares ← loadU64 ix.ptr 8
  let minClaim ← loadU64 ix.ptr 16
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  checkTranchePda cfg pda progId
  PercolatorVault.checkSplTokenProg tokProg
  if cls == 0 then do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.seniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.seniorShares CfgOff.seniorDead
  else do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.juniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.juniorShares CfgOff.juniorDead
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let claim1 ← loadU64 cData CfgOff.seniorClaim
  let hw1    ← loadU64 cData CfgOff.hwNav
  let ss ← loadU64 cData CfgOff.seniorShares
  let sj ← loadU64 cData CfgOff.juniorShares
  let vs := if navPre < claim1 then navPre else claim1
  let vj := navPre -- (mutant: junior = whole NAV)
  let sx := if cls == 0 then ss else sj
  let vx := if cls == 0 then vs else vj
  SolanaM.require (shares > 0 && shares <= sx) TErr.badParams
  SolanaM.require (sx - shares >= DEAD) TErr.badParams -- the dead shares always stay (PV:1380 rule)
  let q ← mulDiv64 shares vx sx
  SolanaM.require (q > 0 && q >= minClaim) TErr.exitTooSmall
  if cls == 1 then
    -- junior cover: the junior value left after the exit must still cover `ceil(C * juniorMinBps / 10^4)`
    let need ← ceilBpsU claim1 (← loadU64 cData CfgOff.juniorMinBps)
    SolanaM.require (vj - q >= need) TErr.coverViolated
  -- PV shares reserved for the claim: p = floor(q * pvTotalShares / pvCapital) (so value(p) <= q)
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  SolanaM.require (cap > 0 && totSh > 0) TErr.pvMismatch
  let p ← mulDiv64 q totSh cap
  SolanaM.require (p > 0) TErr.exitTooSmall
  let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
  SolanaM.require (recSh > p) TErr.lastPvShare
  let bump ← loadU8 cData CfgOff.pdaBump
  -- PV request FIRST (the first CPI keeps the account cursors trackable), then the share burn
  cpiPvAny pvProg vault (n - 7) 5 p 0 (AccountView.keyPtr cfg) bump
  tokenBurn tokProg userShareTok shareMint user shares
  let slot ← getSlot
  let pvUnlock ← loadU64 rData PercolatorVault.PvRecOff.withdrawUnlockSlot
  let ownUnlock ← checkedAdd64 slot (← loadU64 cData CfgOff.withdrawDelay)
  let unlock := if pvUnlock > ownUnlock then pvUnlock else ownUnlock
  let navPost ← poolNavRaw vData rData pData
  -- state update (the model of `exitNat` / `ticket_pool_charge_le_claim`)
  if cls == 0 then do
    let slice ← mulDiv64 shares claim1 ss
    storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim1 slice)
    storeU64 cData CfgOff.seniorShares (ss - shares)
  else
    storeU64 cData CfgOff.juniorShares (sj - shares)
  let hw2 ← checkedSub64 hw1 q
  storeU64 cData CfgOff.hwNav (if hw2 > navPost then hw2 else navPost)
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  -- the ticket
  let tno ← checkedAdd64 (← loadU64 cData CfgOff.ticketCount) 1
  storeU64 cData CfgOff.ticketCount tno
  storeU64 cData CfgOff.ticketOpen 1
  pubkeyCopy (cData + CfgOff.openTicket) (AccountView.keyPtr ticket)
  let t := AccountView.dataPtr ticket
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_ETKT
  storeU8  t TktOff.class_ cls
  pubkeyCopy (t + TktOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (t + TktOff.owner) (AccountView.keyPtr user)
  storeU64 t TktOff.shares shares
  storeU64 t TktOff.claim q
  storeU64 t TktOff.pvShares p
  storeU64 t TktOff.requestSlot slot
  storeU64 t TktOff.unlockSlot unlock
  storeU64 t TktOff.ticketNo tno
  log64 EVT_REQUEST (cls.toUInt64) q p unlock

/-- Op 4 (`CompleteExit`): permissionless once `slot >= ticket.unlockSlot`; PV `WithdrawVault` (PV:1356) pays the
    ticket's owner token account exactly what PV pays (downside passes through, upside is capped by PV's request
    snapshot). Accounts (>= 15): `0. cfg (W)`, `1. ticket (W)`, `2. ownerWallet (W)` (rent refund; the ticket owner),
    `3. pvProg`, then the PV withdraw list (Toly's `pvWithdraw`): `vault, receipt, tranchePda (owner, W),
    destTok (W; token owner = ticket owner), dex, vaultPfl, vaultAuth, mint, dexVault, tokProg, percProg, legs / ammCtx / feeds`.
    Ix data: `[4]`. -/
def handleCompleteExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 1) Err.invalidInstructionData
  let ticket   ← AccountView.nextCursor cfg
  let wallet   ← AccountView.nextCursor ticket
  let pvProg   ← AccountView.nextCursor wallet
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  let destTok  ← AccountView.nextCursor pda
  let dex      ← AccountView.nextCursor destTok
  let vaultPfl ← AccountView.nextCursor dex
  let vaultAuth ← AccountView.nextCursor vaultPfl
  let mint     ← AccountView.nextCursor vaultAuth
  let dexVault ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor dexVault
  let percProg ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup ticket; requireNonDup wallet; requireNonDup pvProg; requireNonDup vault
  requireNonDup receipt; requireNonDup pda; requireNonDup destTok; requireNonDup dex; requireNonDup vaultPfl
  requireNonDup vaultAuth; requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable wallet) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr wallet) (t + TktOff.owner) TErr.ticketMismatch
  let slot ← getSlot
  SolanaM.require (slot >= (← loadU64 t TktOff.unlockSlot)) TErr.delayActive -- E5: both delays
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) TErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok destTok (AccountView.keyPtr mint) (t + TktOff.owner) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  let p ← loadU64 t TktOff.pvShares
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares) == p) TErr.ticketMismatch
  SolanaM.require ((← loadU64 rData PercolatorVault.PvRecOff.shares) > p) TErr.lastPvShare
  let preDest ← tokAmount destTok
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 4) 3 p 0 (AccountView.keyPtr cfg) bump
  let paid := (← tokAmount destTok) - preDest
  let claim ← loadU64 t TktOff.claim
  SolanaM.require (paid <= claim) TErr.navMismatch -- E4: value(p) <= claim, and PV caps the upside
  log64 EVT_COMPLETE (← loadU64 t TktOff.ticketNo) claim paid slot
  closeTicket cData ticket wallet
  storeU64 cData CfgOff.lastSyncSlot slot

/-- Op 5 (`CancelExit`): the ticket owner takes the position back: PV `CancelWithdrawVault` (PV:1624), and the
    ticket's PV shares re-enter the pool at the current NAV like an in-kind deposit into the same class (minted at the
    synced class price; refused while the tranche is impaired, `NAV < C`: complete the exit instead).
    Accounts (>= 13): `0. cfg (W)`, `1. ticket (W)`, `2. user (W,S)` (= ticket owner, gets the rent), `3. shareMint (W)`,
    `4. userShareTok (W)`, `5. tokProg`, `6. pvProg`, `7. vault (W)`, `8. receipt (W)`, `9. tranchePda`,
    `10. vaultPfl`, `11. percProg`, then the open legs' markets. Ix data: `[5]`. -/
def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 1) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let tokProg      ← AccountView.nextCursor userShareTok
  let pvProg       ← AccountView.nextCursor tokProg
  let vault        ← AccountView.nextCursor pvProg
  let receipt      ← AccountView.nextCursor vault
  let pda          ← AccountView.nextCursor receipt
  let vaultPfl     ← AccountView.nextCursor pda
  let percProg     ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup tokProg; requireNonDup pvProg; requireNonDup vault
  requireNonDup receipt; requireNonDup pda; requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable user) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr user) (t + TktOff.owner) TErr.ticketMismatch
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  checkTranchePda cfg pda progId
  PercolatorVault.checkSplTokenProg tokProg
  let cls ← loadU8 t TktOff.class_
  if cls == 0 then do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.seniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.seniorShares CfgOff.seniorDead
  else do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.juniorMint) TErr.mintMismatch
    checkSupply shareMint cData CfgOff.juniorShares CfgOff.juniorDead
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  -- fresh pool NAV (without the ticket's PV shares): Toly's freshness scan over the legs passed after `percProg`
  let slot ← getSlot
  let nMkts := n - 12
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (_, _) ← PercolatorVault.loadFreshPvNav vData vaultPfl percProg mCtx slot 2
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault 3 6 0 0 (AccountView.keyPtr cfg) bump
  let navPost ← poolNavRaw vData rData pData
  SolanaM.require (navPost > navPre) TErr.navMismatch
  let m ← applyDeposit cData cls navPre navPost (navPost - navPre)
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_ETRN (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_CANCEL (← loadU64 t TktOff.ticketNo) (navPost - navPre) m navPost
  closeTicket cData ticket user

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitTranche input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleSync input
  else if op == 3 then handleRequestExit input
  else if op == 4 then handleCompleteExit input
  else if op == 5 then handleCancelExit input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.BadWaterfall
