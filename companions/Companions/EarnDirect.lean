/-
  Companions.EarnDirect: Earn (senior / junior shares over one `PercolatorVault` position) that never uses the vault's withdraw queue.
  Built from what Earn v6 to v11 (`EarnTranche`) got wrong in seven council rounds. Design note: docs/earn-direct.md.

  1. No queue. A tranche can only be made on a vault without a withdraw delay, and this program never sends the vault a withdraw request. So
     there is nothing at the vault that a stranger could settle (upstream Op 9, percolator-lean#388).
  2. One ticket, one owner. An exit is `RequestExit`, the tranche's own wait, `Exit`. Only the owner signs, gives the least they accept and is
     paid in the same instruction by the vault itself (`WithdrawVault`). No batch, no schedule, no price fixed before the payment.
  3. One price. A share is worth its class's part of the vault's PAID capital, which is what the vault pays any holder. Profit
     the vault has not been paid blocks nothing and discounts nothing; it stays with those who stay.
  4. Juniors wait at most `juniorNotice`. Before that a junior exit must leave the seniors their cover; after it nothing a stranger deposits can
     hold it back.
  5. The program only knows tranches it made itself (own id, own magic): there is no older kind to serve.
  6. Every record holds lamports when it is written, so none can vanish and come back as something else (`requireFunded`, upstream #392).
  7. The high-water mark is a price of a vault share, not an amount of the tranche's money. Who comes or goes does not move it, so a junior who leaves
     with a loss leaves nothing behind for the seniors to earn back (council earn-direct-1224-r1). It never falls.

  Proven in `EarnDirectModel` (whole numbers) and `EarnDirectVerify` (this file's `UInt64` arithmetic returns those numbers, and `exitPlan` cannot
  fail in a state that can be reached). Loads, stores, account checks and CPIs are linked by reading and by the scenario tests.

  Instructions (1-byte opcode): 0 InitTranche, 1 Deposit, 2 Sync, 3 RequestExit, 4 Exit, 5 CancelExit, 8 InitPins.
  Errors: `DErr` (numbers shared with EarnTranche where the meaning is the same). Events 191 to 197.
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.PercolatorVault

namespace Companions.EarnDirect

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants, offsets, errors -/

def MAGIC_CFG  : UInt32 := 0x54524445 -- "EDRT"
def MAGIC_TKT  : UInt32 := 0x4B544445 -- "EDTK"
def MAGIC_PINS : UInt32 := 0x4E504445 -- "EDPN": the program-id pins singleton
def TAG_CFG    : UInt32 := 0x74726465 -- "edrt"
def TAG_PINS   : UInt32 := 0x6e706465 -- "edpn"
def EVT_INIT    : UInt64 := 191
def EVT_DEPOSIT : UInt64 := 192
def EVT_SYNC    : UInt64 := 193
def EVT_REQUEST : UInt64 := 194
def EVT_EXIT    : UInt64 := 195
def EVT_CANCEL  : UInt64 := 196
def EVT_PINS    : UInt64 := 197
/-- Shares of each class that nobody owns, from its first deposit on. -/
def DEAD : UInt64 := 1_000
/-- A week of 400 ms slots: the most a tranche may set for its own wait and for its deposit cycle. -/
def MAX_WAIT : UInt64 := 1_512_000
/-- 30 days: the most a tranche may set for the juniors' notice. -/
def MAX_NOTICE : UInt64 := 6_480_000
/-- A withdrawal from a vault with positions in `k` markets takes `12 + 2k` accounts, and `cpiPv` forwards 16 (council track-programs-r7). -/
def MAX_MARKETS : UInt8 := 2
/-- Rent-exempt minimum for the 72 B pins account: (128 + 72) * 3480 * 2. -/
def PINS_RENT : UInt64 := 1_392_000
/-- `BPFLoaderUpgradeab1e11111111111111111111111` as 4 LE `UInt64` words (copy of PositionCustody / BufferTranche). -/
def LOADER_UP_W0 : UInt64 := 0xb0a1884e91f6a802
def LOADER_UP_W1 : UInt64 := 0x2bae63f73e1510e2
def LOADER_UP_W2 : UInt64 := 0xd224c1163db9c200
def LOADER_UP_W3 : UInt64 := 0x00008004107a53c0

namespace DErr
  def progMismatch   : UInt64 := 1000
  def dexMismatch    : UInt64 := 1001
  def mintMismatch   : UInt64 := 1002
  def pvMismatch     : UInt64 := 1003
  def badPda         : UInt64 := 1004
  def badParams      : UInt64 := 1005
  def impaired       : UInt64 := 1006 -- a deposit while the tranche is worth less than the seniors' claim
  def coverViolated  : UInt64 := 1007 -- the seniors' cover: a senior deposit, or a junior exit before the notice is over
  def sharesZero     : UInt64 := 1008
  def slippage       : UInt64 := 1009 -- less than the owner's minimum
  def ticketMismatch : UInt64 := 1011
  def delayActive    : UInt64 := 1012 -- before the tranche's own wait is over
  def badDestination : UInt64 := 1013
  def navMismatch    : UInt64 := 1015
  def exitTooSmall   : UInt64 := 1016 -- the exit pays less than one atom (the ticket can be taken back)
  def badTail        : UInt64 := 1018
  def depositWindow  : UInt64 := 1100 -- a deposit outside the first `depositWindow` slots of a `depositEvery` cycle
  def notUpgradeAuth : UInt64 := 1102
  def badPins        : UInt64 := 1103
  def queuedVault    : UInt64 := 1116 -- the vault has a withdraw delay
  def manyMarkets    : UInt64 := 1118 -- the vault may trade more than `MAX_MARKETS` markets
  def belowMark      : UInt64 := 1119 -- a senior deposit while the price is further below the mark than the depositor accepts
  def matcherOpen    : UInt64 := 1120 -- the vault has no matcher yet: whoever holds its key could still choose one
end DErr

/-! #### `TrancheCfg` (448 B), `Ticket` (104 B), `Pins` (72 B) -/

namespace CfgOff
  def size            : UInt64 := 448
  def magic           : UInt64 := 0   -- u32 "EDRT"
  def version         : UInt64 := 4   -- u8 (1)
  def pdaBump         : UInt64 := 5   -- u8 (bump of ["edrt", cfg])
  def percProg        : UInt64 := 8
  def dex             : UInt64 := 40
  def quoteMint       : UInt64 := 72
  def pvProg          : UInt64 := 104
  def pvVault         : UInt64 := 136
  def pvReceipt       : UInt64 := 168
  def pvPortfolio     : UInt64 := 200
  def seniorMint      : UInt64 := 232
  def juniorMint      : UInt64 := 264
  def seniorTargetBps : UInt64 := 296 -- the seniors' share of their pro-rata part of a gain
  def juniorMinBps    : UInt64 := 304 -- the cover: junior value of at least this part of the senior claim
  def withdrawDelay   : UInt64 := 312 -- slots from RequestExit to Exit
  def juniorNotice    : UInt64 := 320 -- slots after which a junior exit no longer needs the cover
  def depositEvery    : UInt64 := 328 -- the deposit cycle, in slots
  def depositWindow   : UInt64 := 336 -- deposits only while slot % depositEvery < depositWindow
  def seniorShares    : UInt64 := 344 -- minted, asked back (tickets) and dead shares. Counted here, not read from the mint: who burns
  def juniorShares    : UInt64 := 352 --   shares with the token program gives up their value and changes nothing for others
  def seniorDead      : UInt64 := 360
  def juniorDead      : UInt64 := 368
  def seniorClaim     : UInt64 := 376
  def markCap         : UInt64 := 384 -- the high-water mark, a price of a vault share: the vault's paid capital ...
  def pendJ           : UInt64 := 392 -- junior shares in open tickets
  def ticketSeq       : UInt64 := 400
  def openTickets     : UInt64 := 408
  def navLast         : UInt64 := 416 -- informational
  def lastSlot        : UInt64 := 424 -- informational
  def markShares      : UInt64 := 432 -- ... over all its shares, both as they were at that price
  def reserved0       : UInt64 := 440
end CfgOff

namespace TktOff
  def size        : UInt64 := 104
  def magic       : UInt64 := 0   -- u32 "EDTK"
  def class_      : UInt64 := 4   -- u8 (0 senior, 1 junior)
  def cfg         : UInt64 := 8
  def owner       : UInt64 := 40
  def shares      : UInt64 := 72
  def requestSlot : UInt64 := 80
  def ticketNo    : UInt64 := 88
  def paid        : UInt64 := 96
end TktOff

namespace PinsOff
  def size     : UInt64 := 72
  def magic    : UInt64 := 0   -- u32 "EDPN"
  def bump     : UInt64 := 4   -- u8
  def percProg : UInt64 := 8   -- Toly's Core on this cluster
  def pvProg   : UInt64 := 40  -- the PercolatorVault on this cluster
end PinsOff

theorem layout_sizes_valid :
    CfgOff.juniorMint + 32 ≤ CfgOff.seniorTargetBps ∧ CfgOff.lastSlot + 8 ≤ CfgOff.reserved0 ∧ CfgOff.reserved0 + 8 ≤ CfgOff.size ∧
    CfgOff.size % 8 == 0 ∧ TktOff.owner + 32 ≤ TktOff.shares ∧ TktOff.paid + 8 ≤ TktOff.size ∧ TktOff.size % 8 == 0 ∧
    PinsOff.pvProg + 32 ≤ PinsOff.size ∧ PinsOff.size % 8 == 0 := by
  decide

/-! ### Runtime helpers (the same shapes as `Companions.Launcher` / Toly's companions) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

/-- The runtime drops an account that holds no lamports when the transaction ends. A config that vanishes can be made again at the same address,
    and tickets of the first one would be good for the second one's money. The dex, the vault, its portfolio and matcher context are checked by the programs that
    make them, the share mints by the token program. -/
def requireFunded (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports acc) != 0) Err.accountNotRentExempt

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["edrt", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array. -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_CFG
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
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_CFG) PErr.invalidMagic

/-- The tranche PDA `["edrt", cfg, bump]` (bump from the cfg), not a signer in the outer transaction. -/
def checkTranchePda (cfg pda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner pda)) DErr.badPda
  verifyPda3 TAG_CFG (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.pdaBump)
    progId (AccountView.keyPtr pda) DErr.badPda

/-- SPL token account `tok` (classic program) of mint `mintKey` whose token owner is `ownerKey`. -/
def checkTok (tok : AccountView) (mintKeyPtr ownerKeyPtr : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr tok)) err
  SolanaM.require ((← AccountView.dataLen tok) >= 165) err
  let t := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq t mintKeyPtr) err
  SolanaM.require (← pubkeyEq (t + 32) ownerKeyPtr) err
  SolanaM.require ((← loadU8 t 108) == 1) err

def tokAmount (tok : AccountView) : SolanaM UInt64 := loadU64 (AccountView.dataPtr tok) 64

/-! ### The money arithmetic (each function returns the number of the same name in `EarnDirectModel`: `EarnDirectVerify`) -/

/-- `navNat`: what `R` of the vault's `T` shares are worth on its paid capital. -/
def navU (R cap T : UInt64) : SolanaM UInt64 := do
  if T == 0 then return 0
  mulDiv64 R cap T

/-- `a * b / d`, or the largest `UInt64` if that does not fit; 0 for `d = 0`. Never fails, so no price can stop an exit here. -/
def satMulDiv (a b d : UInt64) : SolanaM UInt64 := do
  if d == 0 || b == 0 then return 0
  let t ← mulDiv64 (a % d) b d
  let q := a / d
  return if q <= (0xffffffffffffffff - t) / b then q * b + t else 0xffffffffffffffff

/-- `C + bumpNat ..`: the seniors' claim after the gain above the high-water mark is shared out. `hw` is what the tranche's vault shares are worth at
    the mark's price. Never more than the NAV, and never fails. -/
def claimU (nav hw claim bps ss sd : UInt64) : SolanaM UInt64 := do
  if ss <= sd || nav <= hw || hw == 0 || nav <= claim then return claim
  let p ← satMulDiv (nav - hw) claim hw
  let b ← mulDiv64 (if p < nav - hw then p else nav - hw) bps BPS_DEN
  return claim + (if b < nav - claim then b else nav - claim)

/-- `valNat` of `seniorVal` (class 0) or `juniorVal` (class 1): the value of `x` of the class's `n` shares. -/
def valueU (cls : UInt8) (x n nav claim : UInt64) : SolanaM UInt64 :=
  let vs := if nav < claim then nav else claim
  mulDiv64 x (if cls == 0 then vs else nav - vs) n

/-- What an exit of `x` of the class's `n` shares does, `nav` and `claim` synced: the value `v`, and the vault shares `q` that pay it (`burnNat`). -/
@[inline] def exitPlan (cls : UInt8) (x n nav claim T cap : UInt64) : SolanaM (UInt64 × UInt64) := do
  let v ← valueU cls x n nav claim
  SolanaM.require (v > 0) DErr.exitTooSmall
  let q ← mulDiv64 v T cap
  return (v, q)

/-- `firmNat`: the part of the juniors' value `vj` whose owners have not asked to leave. -/
def firmU (vj sj pj : UInt64) : SolanaM UInt64 := do
  if pj == 0 then return vj
  mulDiv64 (← checkedSub64 sj pj) vj sj

/-- The cover rule (`mayLeave`): `need = ceilBps claim minBps` is there. -/
def requireCover (vj claim minBps : UInt64) : SolanaM Unit := do
  SolanaM.require (vj >= (← mulDiv64Ceil claim minBps BPS_DEN)) DErr.coverViolated

/-! ### Vault state and CPIs -/

/-- The vault's paid capital: free capital and locked margin of its portfolio. -/
def paidCap (pData : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)

/-- The tranche's shares at the vault: 0 before the first deposit. -/
def receiptShares (rData : Ptr) : SolanaM UInt64 := do
  if (← loadU32 rData PercolatorVault.PvRecOff.magic) != PercolatorVault.MAGIC_PVREC then return 0
  loadU64 rData PercolatorVault.PvRecOff.shares

/-- The mark becomes the vault's price now, if that is higher (`R` of its `T` shares are worth `nav` now and less at the mark) and somebody has senior
    shares. It never falls: a senior who leaves after a loss and comes back finds the mark they left. -/
@[noinline] def raiseMark (cData : Ptr) (R cap T nav : UInt64) : SolanaM Unit := do
  if (← loadU64 cData CfgOff.seniorShares) > (← loadU64 cData CfgOff.seniorDead) then
    if nav > (← satMulDiv R (← loadU64 cData CfgOff.markCap) (← loadU64 cData CfgOff.markShares)) then
      storeU64 cData CfgOff.markCap cap
      storeU64 cData CfgOff.markShares T

/-- Share out the gain and raise the mark. Returns the claim. -/
@[noinline] def syncCfg (cData : Ptr) (R cap T nav : UInt64) : SolanaM UInt64 := do
  let hw ← satMulDiv R (← loadU64 cData CfgOff.markCap) (← loadU64 cData CfgOff.markShares)
  let claim ← claimU nav hw (← loadU64 cData CfgOff.seniorClaim) (← loadU64 cData CfgOff.seniorTargetBps)
    (← loadU64 cData CfgOff.seniorShares) (← loadU64 cData CfgOff.seniorDead)
  storeU64 cData CfgOff.seniorClaim claim
  raiseMark cData R cap T nav
  return claim

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The 32 bytes at `p` (4-aligned) equal the key at `q` (8 `u32` loads; copy of PositionCustody.key4Eq). -/
def key4Eq (p q : Ptr) : SolanaM Bool := do
  if (← loadU32 p 0)  != (← loadU32 q 0)  then return false
  if (← loadU32 p 4)  != (← loadU32 q 4)  then return false
  if (← loadU32 p 8)  != (← loadU32 q 8)  then return false
  if (← loadU32 p 12) != (← loadU32 q 12) then return false
  if (← loadU32 p 16) != (← loadU32 q 16) then return false
  if (← loadU32 p 20) != (← loadU32 q 20) then return false
  if (← loadU32 p 24) != (← loadU32 q 24) then return false
  return (← loadU32 p 28) == (← loadU32 q 28)

/-- The 32 bytes at an UNALIGNED `p` equal the key at `q` (copied to an aligned stack slot first). -/
-- repin: lean-svm's strict replay rejects the memcpy-to-stack + pubkeyEq form; the same 32-byte comparison as byte loads
-- (no alignment needed, no memory written; early exit as `key4Eq`).
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  if (← loadU8 p 0) != (← loadU8 q 0) then return false
  if (← loadU8 p 1) != (← loadU8 q 1) then return false
  if (← loadU8 p 2) != (← loadU8 q 2) then return false
  if (← loadU8 p 3) != (← loadU8 q 3) then return false
  if (← loadU8 p 4) != (← loadU8 q 4) then return false
  if (← loadU8 p 5) != (← loadU8 q 5) then return false
  if (← loadU8 p 6) != (← loadU8 q 6) then return false
  if (← loadU8 p 7) != (← loadU8 q 7) then return false
  if (← loadU8 p 8) != (← loadU8 q 8) then return false
  if (← loadU8 p 9) != (← loadU8 q 9) then return false
  if (← loadU8 p 10) != (← loadU8 q 10) then return false
  if (← loadU8 p 11) != (← loadU8 q 11) then return false
  if (← loadU8 p 12) != (← loadU8 q 12) then return false
  if (← loadU8 p 13) != (← loadU8 q 13) then return false
  if (← loadU8 p 14) != (← loadU8 q 14) then return false
  if (← loadU8 p 15) != (← loadU8 q 15) then return false
  if (← loadU8 p 16) != (← loadU8 q 16) then return false
  if (← loadU8 p 17) != (← loadU8 q 17) then return false
  if (← loadU8 p 18) != (← loadU8 q 18) then return false
  if (← loadU8 p 19) != (← loadU8 q 19) then return false
  if (← loadU8 p 20) != (← loadU8 q 20) then return false
  if (← loadU8 p 21) != (← loadU8 q 21) then return false
  if (← loadU8 p 22) != (← loadU8 q 22) then return false
  if (← loadU8 p 23) != (← loadU8 q 23) then return false
  if (← loadU8 p 24) != (← loadU8 q 24) then return false
  if (← loadU8 p 25) != (← loadU8 q 25) then return false
  if (← loadU8 p 26) != (← loadU8 q 26) then return false
  if (← loadU8 p 27) != (← loadU8 q 27) then return false
  if (← loadU8 p 28) != (← loadU8 q 28) then return false
  if (← loadU8 p 29) != (← loadU8 q 29) then return false
  if (← loadU8 p 30) != (← loadU8 q 30) then return false
  return (← loadU8 p 31) == (← loadU8 q 31)

/-- The initialised pins singleton (owned by this program, 72 B, magic "EDPN"; written by `InitPins`, which the
    upgrade authority signs). `percProg` and `pvProg` must be the pinned ids. -/
@[noinline] def checkPins (pins percProg pvProg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) DErr.badPins
  SolanaM.require ((← AccountView.dataLen pins) == PinsOff.size) DErr.badPins
  let d := AccountView.dataPtr pins
  SolanaM.require ((← loadU32 d PinsOff.magic) == MAGIC_PINS) DErr.badPins
  requireKeyEq (d + PinsOff.percProg) (AccountView.keyPtr percProg) DErr.badPins
  requireKeyEq (d + PinsOff.pvProg) (AccountView.keyPtr pvProg) DErr.badPins

/-- Seeds `["edpn", bump]` in `sbuf` (48 B): returns the 1-entry signer array. -/
def writePinsSeeds (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU32 sbuf 0 TAG_PINS
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (sbuf + 4); storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- System `Allocate` (opcode 8) of the pins PDA, signed by `["edpn", bump]`. -/
@[noinline] def cpiAllocPins (sysProg pins : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 PinsOff.size
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` (opcode 1) of the pins PDA to this program, signed by `["edpn", bump]`. -/
@[noinline] def cpiAssignPins (sysProg pins : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Pins of the PV accounts a tranche instruction was given against the cfg. -/
def checkPvAccounts (cData : Ptr) (vault receipt vaultPfl percProg : AccountView) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr vault)    (cData + CfgOff.pvVault)     DErr.pvMismatch
  requireKeyEq (AccountView.keyPtr receipt)  (cData + CfgOff.pvReceipt)   DErr.pvMismatch
  requireKeyEq (AccountView.keyPtr vaultPfl) (cData + CfgOff.pvPortfolio) DErr.pvMismatch
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg)    DErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (cData + CfgOff.pvProg)) DErr.pvMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (cData + CfgOff.pvProg)) DErr.pvMismatch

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

/-- ONE outlined CPI into Toly's PercolatorVault (program `pvProg`) with EXACTLY `n` accounts (a literal at each call
    site: the sBPF spill check is interprocedural and needs the `sol_invoke_signed_c` account count to be a known
    constant, lean-svm SpillSafe.lean:301-310). The accounts are the caller's `n` accounts starting at `tail` (the PV
    account order of the op; the client builds them with Toly's own builders); position 2 (`depositor` / `owner`) is the
    tranche PDA signed by `["edrt", cfg, bump]`.
    Data: `[op, a1 (u64), a2 (u64)]` (17 B; PV reads `>= 9` B for withdraw / request and `>= 17` for deposit). -/
@[noinline] def cpiPv (pvProg tail : AccountView) (n : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n <= 16) DErr.badTail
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

/-- `cpiPv` with a literal account count (10 .. 16). -/
def cpiPvAny (pvProg tail : AccountView) (cnt : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  if cnt == 10 then cpiPv pvProg tail 10 op a1 a2 cfgKeyPtr bump
  else if cnt == 11 then cpiPv pvProg tail 11 op a1 a2 cfgKeyPtr bump
  else if cnt == 12 then cpiPv pvProg tail 12 op a1 a2 cfgKeyPtr bump
  else if cnt == 13 then cpiPv pvProg tail 13 op a1 a2 cfgKeyPtr bump
  else if cnt == 14 then cpiPv pvProg tail 14 op a1 a2 cfgKeyPtr bump
  else if cnt == 15 then cpiPv pvProg tail 15 op a1 a2 cfgKeyPtr bump
  else if cnt == 16 then cpiPv pvProg tail 16 op a1 a2 cfgKeyPtr bump
  else SolanaM.fail DErr.badTail

/-- Class pick: 0 = senior, 1 = junior (any other byte is refused). -/
def classOk (c : UInt8) : SolanaM Unit := SolanaM.require (c == 0 || c == 1) DErr.badParams

def requireClassMint (cData : Ptr) (cls : UInt8) (mint : AccountView) : SolanaM Unit :=
  requireKeyEq (AccountView.keyPtr mint) (cData + (if cls == 0 then CfgOff.seniorMint else CfgOff.juniorMint)) DErr.mintMismatch

/-! ### Instructions -/

/-- Op 0 (`InitTranche`): makes a tranche, once; nothing in it can be changed later. Accounts (12):
    `0. cfg (W,S)` fresh 448 B owned by this program, `1. percProg`, `2. dex`, `3. quoteMint`, `4. pvProg`, `5. pvVault`,
    `6. pvReceipt` (fresh 152 B owned by `pvProg`; it signs its first deposit), `7. seniorMint`, `8. juniorMint` (fresh SPL mints,
    authority = the PDA, supply 0, no freeze authority, quote decimals), `9. tranchePda`, `10. pvPortfolio`, `11. pins`.
    Ix data (56 B): `[0, bump, pad×6, seniorTargetBps, juniorMinBps, withdrawDelay, juniorNotice, depositEvery, depositWindow]`.
    Limits: the vault has no withdraw delay (1116), at most 2 markets (1118) and its matcher is bound (1120);
    `vault lockup < withdrawDelay ≤ 7 days`; `2 * (depositWindow + lockup) ≤ depositEvery ≤ 7 days`, so exits are open at least half of
    every cycle (`lock_over`, `open_soon`); `2 * (withdrawDelay + depositEvery) ≤ juniorNotice ≤ 30 days` (`seniors_first`). -/
def handleInitTranche (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 56) Err.invalidInstructionData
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
  let pins     ← AccountView.nextCursor pfl
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup quote; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup sMint; requireNonDup jMint; requireNonDup pda
  requireNonDup pfl; requireNonDup pins
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  requireFunded cfg
  checkPins pins percProg pvProg progId
  -- Core Dex
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr quote) (AccountView.dataPtr dex + DexOff.quoteMint) DErr.mintMismatch
  -- the vault: no queue ever (no vault instruction writes the delay or the market list after its creation)
  PercolatorVault.checkPvVault vault (AccountView.keyPtr pvProg)
  let vData := AccountView.dataPtr vault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) == 0) DErr.queuedVault
  SolanaM.require ((← loadU8 vData PercolatorVault.PvOff.allowedCount) <= MAX_MARKETS) DErr.manyMarkets
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (AccountView.keyPtr percProg) DErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (AccountView.keyPtr dex) DErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr pfl) DErr.pvMismatch
  -- the vault's key can bind its matcher once and never again: that has to be over before anybody pays in
  SolanaM.require (!(← PercolatorVault.pvPubkeyIsZero (AccountView.dataPtr pfl + PflOff.matcherCtx))) DErr.matcherOpen
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (AccountView.keyPtr pvProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PercolatorVault.PvRecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr receipt) 0) == 0) Err.accountAlreadyInitialized
  requireFunded receipt
  -- parameters
  let bump ← loadU8 ix.ptr 1
  let targetBps ← loadU64 ix.ptr 8
  let minBps ← loadU64 ix.ptr 16
  let wait ← loadU64 ix.ptr 24
  let notice ← loadU64 ix.ptr 32
  let every ← loadU64 ix.ptr 40
  let window ← loadU64 ix.ptr 48
  let lockup ← loadU64 vData PercolatorVault.PvOff.lockupSlots
  SolanaM.require (targetBps <= BPS_DEN && minBps <= BPS_DEN) DErr.badParams
  SolanaM.require (wait > lockup && wait <= MAX_WAIT && every <= MAX_WAIT && notice <= MAX_NOTICE) DErr.badParams
  -- `lockup < wait` and `window ≤ every`, so none of these sums can overflow
  SolanaM.require (window >= 1 && window <= every && 2 * (window + lockup) <= every) DErr.badParams
  SolanaM.require (2 * (wait + every) <= notice) DErr.badParams
  -- the PDA
  SolanaM.require (!(← AccountView.isSigner pda)) DErr.badPda
  verifyPda3 TAG_CFG (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr pda) DErr.badPda
  -- share mints: classic SPL, fresh, authority = PDA, no freeze, same decimals as the quote mint
  let qDec ← loadU8 (AccountView.dataPtr quote) 44
  let mintOk (m : AccountView) : SolanaM Unit := do
    SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr m)) DErr.mintMismatch
    SolanaM.require ((← AccountView.dataLen m) == 82) DErr.mintMismatch
    let d := AccountView.dataPtr m
    SolanaM.require ((← loadU32 d 0) == 1) DErr.mintMismatch
    SolanaM.require (← pubkeyEq (d + 4) (AccountView.keyPtr pda)) DErr.mintMismatch
    SolanaM.require ((← loadU64 d 36) == 0) DErr.mintMismatch
    SolanaM.require ((← loadU8 d 44) == qDec) DErr.mintMismatch
    SolanaM.require ((← loadU8 d 45) == 1) DErr.mintMismatch
    SolanaM.require ((← loadU32 d 46) == 0) DErr.mintMismatch
  mintOk sMint
  mintOk jMint
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_CFG
  storeU8  cData CfgOff.version 1
  storeU8  cData CfgOff.pdaBump bump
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
  storeU64 cData CfgOff.withdrawDelay wait
  storeU64 cData CfgOff.juniorNotice notice
  storeU64 cData CfgOff.depositEvery every
  storeU64 cData CfgOff.depositWindow window
  log64 EVT_INIT targetBps minBps wait notice

/-- Op 2 (`Sync`): anybody. Shares out the gain above the mark. Exits and deposits do it themselves; this one is for the
    time between them. Accounts (>= 5): `0. cfg (W)`, `1. vault`, `2. receipt`, `3. vaultPfl`, `4. percProg`, then as in the vault's
    `WithdrawVault`: the open legs' `Market` accounts, and on a vault with open positions also `ammCtx` and one live feed per market.
    The vault's own rules for a price decide (`loadFreshPvNav` mode 2, and `pvCheckDepositSpotAligned` as `WithdrawVault`
    calls it: on a live market the mark must equal the feed), so nobody can share out a gain that is only an old or a lagging price. Ix data: `[2]`. -/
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
  -- the tranche's own deposits: whoever has the receipt's key could make one of their own with it before the first (a deposit and an exit need no
  -- such check, the vault makes it). Also refuses a tranche nobody has paid into yet.
  verifyPda3 TAG_CFG (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump) progId (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.owner)
    DErr.pvMismatch
  let vData := AccountView.dataPtr vault
  let pData := AccountView.dataPtr vaultPfl
  let slot ← getSlot
  let open_ := (← loadU64 pData PflOff.totalIm) != 0
  let nTail := n - 5
  SolanaM.require (!open_ || (nTail >= 3 && nTail % 2 == 1)) DErr.badTail
  let k := if open_ then (nTail - 1) >>> 1 else nTail
  let mktStart ← if k > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 k
  let _ ← PercolatorVault.loadFreshPvNav vData vaultPfl percProg mCtx slot 2
  PercolatorVault.pvCheckDepositSpotAligned vData vaultPfl percProg mCtx true
  let R ← receiptShares (AccountView.dataPtr receipt)
  let cap ← paidCap pData
  let T ← loadU64 vData PercolatorVault.PvOff.totalShares
  let nav ← navU R cap T
  let claim ← syncCfg cData R cap T nav
  storeU64 cData CfgOff.navLast nav
  storeU64 cData CfgOff.lastSlot slot
  log64 EVT_SYNC nav claim cap T

/-- A deposit of class `cls` on the synced config: the tranche's old vault shares are worth `navPre`, with the new ones `navPost`. The difference
    `aEff` is what the depositor pays for, never more than they paid in (`EarnDirectModel.credit_le_paid`). The first deposit of a class leaves `DEAD` shares. A senior deposit needs
    the cover from juniors who have not asked to leave (`firmU`). Returns the shares to mint. -/
@[noinline] def applyDeposit (cData : Ptr) (cls : UInt8) (navPre navPost aEff : UInt64) : SolanaM UInt64 := do
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (navPre >= claim) DErr.impaired
  if cls == 0 then
    let ss ← loadU64 cData CfgOff.seniorShares
    let m ← if ss == 0 then do
        SolanaM.require (claim == 0 && aEff > DEAD) DErr.sharesZero
        storeU64 cData CfgOff.seniorDead DEAD
        storeU64 cData CfgOff.seniorShares aEff
        pure (aEff - DEAD)
      else do
        SolanaM.require (claim > 0) DErr.sharesZero
        let m ← mulDiv64 aEff ss claim
        storeU64 cData CfgOff.seniorShares (← checkedAdd64 ss m)
        pure m
    SolanaM.require (m > 0) DErr.sharesZero
    let claim' ← checkedAdd64 claim aEff
    storeU64 cData CfgOff.seniorClaim claim'
    let firm ← firmU (← checkedSub64 navPost claim') (← loadU64 cData CfgOff.juniorShares) (← loadU64 cData CfgOff.pendJ)
    requireCover firm claim' (← loadU64 cData CfgOff.juniorMinBps)
    pure m
  else
    let sj ← loadU64 cData CfgOff.juniorShares
    let vj := navPre - claim
    let m ← if sj == 0 then do
        SolanaM.require (aEff > DEAD) DErr.sharesZero
        let tot ← checkedAdd64 vj aEff
        storeU64 cData CfgOff.juniorDead (tot - (aEff - DEAD))
        storeU64 cData CfgOff.juniorShares tot
        pure (aEff - DEAD)
      else do
        SolanaM.require (vj > 0) DErr.sharesZero
        let m ← mulDiv64 aEff sj vj
        storeU64 cData CfgOff.juniorShares (← checkedAdd64 sj m)
        pure m
    SolanaM.require (m > 0) DErr.sharesZero
    pure m

/-- Op 1 (`Deposit`): the vault takes `amount` from the user's own token account `userTok` (the user has approved the tranche PDA as its
    SPL delegate) and the user gets class shares for it. Only in the first `depositWindow` slots of a cycle (1100): a deposit
    restarts the vault's lockup for the whole receipt. The vault itself refuses deposits while it has unpaid profit or a price that is not the
    live one. Accounts (>= 15): `0. cfg (W)`, `1. user (S)`, `2. shareMint (W)`, `3. userShareTok (W)`, `4. pvProg`, then the vault's
    `DepositVault` list: `vault, receipt, tranchePda (depositor), userTok (W), dex, vaultPfl, mint, dexVault, tokProg, percProg,
    markets / ammCtx / feeds`. Ix data (32 B): `[1, class, pad×6, amount, minSharesOut, maxBelowMark]`: a senior deposit is refused (1119) while the mark is
    more than `maxBelowMark` bps above the vault's price, because the seniors get nothing of a gain up to the mark. -/
def handleDeposit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 32) Err.invalidInstructionData
  let user         ← AccountView.nextCursor cfg
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let pvProg       ← AccountView.nextCursor userShareTok
  let vault        ← AccountView.nextCursor pvProg
  let receipt      ← AccountView.nextCursor vault
  let pda          ← AccountView.nextCursor receipt
  let userTok      ← AccountView.nextCursor pda
  let dex          ← AccountView.nextCursor userTok
  let vaultPfl     ← AccountView.nextCursor dex
  let mint         ← AccountView.nextCursor vaultPfl
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt
  requireNonDup pda; requireNonDup userTok; requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let amount ← loadU64 ix.ptr 8
  let minOut ← loadU64 ix.ptr 16
  SolanaM.require (amount > 0) DErr.badParams
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) DErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) DErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) DErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok userTok (AccountView.keyPtr mint) (AccountView.keyPtr user) DErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  requireClassMint cData cls shareMint
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let slot ← getSlot
  let every ← loadU64 cData CfgOff.depositEvery
  SolanaM.require (every > 0 && slot % every < (← loadU64 cData CfgOff.depositWindow)) DErr.depositWindow
  -- the prices are fresh: the vault's own check in the CPI below reverts everything otherwise
  let R ← receiptShares rData
  let cap ← paidCap pData
  let T ← loadU64 vData PercolatorVault.PvOff.totalShares
  -- a senior joins the mark there is, and says how far below it the price may be (a tranche that never had a senior has none)
  if cls == 0 then
    SolanaM.require ((← satMulDiv T (← loadU64 cData CfgOff.markCap) (← loadU64 cData CfgOff.markShares)) <=
      (← satMulDiv cap (← checkedAdd64 BPS_DEN (← loadU64 ix.ptr 24)) BPS_DEN)) DErr.belowMark
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 5) 2 amount 0 (AccountView.keyPtr cfg) bump
  let R' ← receiptShares rData
  let cap' ← paidCap pData
  let T' ← loadU64 vData PercolatorVault.PvOff.totalShares
  -- the vault mints whole shares and keeps the rest of the money, which lifts its price: a gain of the shares the tranche already had, shared out
  -- like any other. The depositor gets what the new shares are worth at that price.
  let navOld ← navU R cap' T'
  let _ ← syncCfg cData R cap' T' navOld
  let navPost ← navU R' cap' T'
  SolanaM.require (navPost > navOld) DErr.navMismatch
  let aEff := navPost - navOld
  let m ← applyDeposit cData cls navOld navPost aEff
  SolanaM.require (m >= minOut) DErr.slippage
  raiseMark cData R' cap' T' navPost
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_CFG (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSlot slot
  log64 EVT_DEPOSIT (cls.toUInt64) aEff m navPost

/-- An open ticket of this tranche whose owner is `wallet`, who signs. -/
def checkTicket (cfg ticket wallet : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable wallet) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  let t := AccountView.dataPtr ticket
  SolanaM.require ((← loadU32 t TktOff.magic) == MAGIC_TKT) PErr.invalidMagic
  requireKeyEq (t + TktOff.cfg) (AccountView.keyPtr cfg) DErr.ticketMismatch
  requireKeyEq (t + TktOff.owner) (AccountView.keyPtr wallet) DErr.ticketMismatch

/-- Close a finished ticket; its rent goes back to the owner. -/
@[noinline] def closeTicket (cData : Ptr) (ticket wallet : AccountView) : SolanaM Unit := do
  let t := AccountView.dataPtr ticket
  storeU64 cData CfgOff.openTickets (← checkedSub64 (← loadU64 cData CfgOff.openTickets) 1)
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_CLOSED
  let tl ← AccountView.lamports ticket
  let wl ← AccountView.lamports wallet
  AccountView.setLamports wallet (← checkedAdd64 wl tl)
  AccountView.setLamports ticket 0

/-- Op 3 (`RequestExit`): the owner hands `shares` in for a ticket. The shares stay in the class, with its gains and losses, until the
    payment: no price is fixed, nothing is sent to the vault, and nobody else's exit is touched. Accounts (>= 6): `0. cfg (W)`,
    `1. ticket (W,S)` fresh 104 B owned by this program, `2. user (S)`, `3. userShareTok (W)`, `4. shareMint (W)`, `5. tokProg`.
    Ix data (16 B): `[3, class, pad×6, shares]`. -/
def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 16) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let userShareTok ← AccountView.nextCursor user
  let shareMint    ← AccountView.nextCursor userShareTok
  let tokProg      ← AccountView.nextCursor shareMint
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup userShareTok
  requireNonDup shareMint; requireNonDup tokProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner ticket) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr ticket) 0) == 0) Err.accountAlreadyInitialized
  requireFunded ticket
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let shares ← loadU64 ix.ptr 8
  SolanaM.require (shares > 0) DErr.badParams
  PercolatorVault.checkSplTokenProg tokProg
  requireClassMint cData cls shareMint
  tokenBurn tokProg userShareTok shareMint user shares
  if cls == 1 then
    storeU64 cData CfgOff.pendJ (← checkedAdd64 (← loadU64 cData CfgOff.pendJ) shares)
  storeU64 cData CfgOff.openTickets (← checkedAdd64 (← loadU64 cData CfgOff.openTickets) 1)
  let tno ← checkedAdd64 (← loadU64 cData CfgOff.ticketSeq) 1
  storeU64 cData CfgOff.ticketSeq tno
  let slot ← getSlot
  let t := AccountView.dataPtr ticket
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_TKT
  storeU8  t TktOff.class_ cls
  pubkeyCopy (t + TktOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (t + TktOff.owner) (AccountView.keyPtr user)
  storeU64 t TktOff.shares shares
  storeU64 t TktOff.requestSlot slot
  storeU64 t TktOff.ticketNo tno
  log64 EVT_REQUEST (cls.toUInt64) shares slot tno

/-- Op 5 (`CancelExit`): the owner takes the ticket's shares back, at any time, whatever state the vault is in. Accounts (7): `0. cfg (W)`,
    `1. ticket (W)`, `2. user (W,S)`, `3. shareMint (W)`, `4. userShareTok (W)`, `5. tokProg`, `6. tranchePda`. Ix data: `[5]`. -/
def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let tokProg      ← AccountView.nextCursor userShareTok
  let pda          ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup tokProg; requireNonDup pda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkTicket cfg ticket user progId
  let t := AccountView.dataPtr ticket
  checkTranchePda cfg pda progId
  PercolatorVault.checkSplTokenProg tokProg
  let cls ← loadU8 t TktOff.class_
  requireClassMint cData cls shareMint
  let s ← loadU64 t TktOff.shares
  if cls == 1 then
    storeU64 cData CfgOff.pendJ (← checkedSub64 (← loadU64 cData CfgOff.pendJ) s)
  let bump ← loadU8 cData CfgOff.pdaBump
  tokenMintToSigned tokProg shareMint userShareTok pda s TAG_CFG (AccountView.keyPtr cfg) bump
  log64 EVT_CANCEL (cls.toUInt64) s (← loadU64 t TktOff.ticketNo) 0
  closeTicket cData ticket user

/-- The books after the vault has paid: the shares leave the class, a senior takes the same part of the claim along. The mark is a price, so nobody's
    exit moves it. Before the junior's notice is over the seniors must keep their cover. -/
@[noinline] def settleExit (cData t : Ptr) (x navPost claim : UInt64) (slot : UInt64) : SolanaM Unit := do
  if (← loadU8 t TktOff.class_) == 0 then
    let ss ← loadU64 cData CfgOff.seniorShares
    let c ← mulDiv64 x claim ss
    storeU64 cData CfgOff.seniorShares (← checkedSub64 ss x)
    storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim c)
  else
    let sj ← loadU64 cData CfgOff.juniorShares
    storeU64 cData CfgOff.juniorShares (← checkedSub64 sj x)
    storeU64 cData CfgOff.pendJ (← checkedSub64 (← loadU64 cData CfgOff.pendJ) x)
    if slot < (← checkedAdd64 (← loadU64 t TktOff.requestSlot) (← loadU64 cData CfgOff.juniorNotice)) then
      requireCover (if navPost > claim then navPost - claim else 0) claim (← loadU64 cData CfgOff.juniorMinBps)

/-- Op 4 (`Exit`): pays the ticket, or `shares` of it, to its owner. Needs the owner's signature, the wait (1012), and nothing from anybody
    else. In one instruction: the class value `v` of the shares on the vault's paid capital now, the vault shares that are worth it, the
    vault's own `WithdrawVault` straight into the owner's token account, the books. The vault's rules are those for a direct holder who takes
    out the same amount in the same slot; when it refuses (510, 107, a stale price) it refuses them too (`direct_same`), and a smaller
    `shares` may pass. Accounts (>= 15): `0. cfg (W)`, `1. ticket (W)`, `2. owner (W,S)`, `3. pvProg`, then the vault's `WithdrawVault`
    list: `vault, receipt, tranchePda (W), destTok (W; the owner's), dex, vaultPfl, vaultAuth, mint, dexVault, tokProg, percProg,
    markets / ammCtx / feeds`. Ix data (17 B): `[4, shares (0 = all), minOut]`. -/
def handleExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 17) Err.invalidInstructionData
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
  requireNonDup cfg; requireNonDup ticket; requireNonDup wallet; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup pda; requireNonDup destTok; requireNonDup dex
  requireNonDup vaultPfl; requireNonDup vaultAuth; requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkTicket cfg ticket wallet progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) DErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) DErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) DErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok destTok (AccountView.keyPtr mint) (AccountView.keyPtr wallet) DErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  let slot ← getSlot
  SolanaM.require (slot >= (← checkedAdd64 (← loadU64 t TktOff.requestSlot) (← loadU64 cData CfgOff.withdrawDelay)))
    DErr.delayActive
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let b ← loadU64 t TktOff.shares
  let want ← loadU64 ix.ptr 1
  let x := if want == 0 || want > b then b else want
  let cls ← loadU8 t TktOff.class_
  let R ← receiptShares rData
  let cap ← paidCap pData
  let T ← loadU64 vData PercolatorVault.PvOff.totalShares
  let nav ← navU R cap T
  let claim ← syncCfg cData R cap T nav
  let (v, q) ← exitPlan cls x (← loadU64 cData (if cls == 0 then CfgOff.seniorShares else CfgOff.juniorShares)) nav claim T cap
  let preDest ← tokAmount destTok
  -- the prices above are fresh: the vault checks its positions in this CPI and reverts everything otherwise
  cpiPvAny pvProg vault (n - 4) 3 q 0 (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump)
  let paid ← checkedSub64 (← tokAmount destTok) preDest
  SolanaM.require (paid > 0) DErr.exitTooSmall
  SolanaM.require (paid >= (← loadU64 ix.ptr 9)) DErr.slippage
  let R' ← receiptShares rData
  let cap' ← paidCap pData
  let T' ← loadU64 vData PercolatorVault.PvOff.totalShares
  let navPost ← navU R' cap' T'
  -- those who stay pay at most `v` (`exit_nav`: always so with the vault's rounding)
  SolanaM.require ((← checkedAdd64 navPost v) >= nav) DErr.navMismatch
  settleExit cData t x navPost claim slot
  raiseMark cData R' cap' T' navPost
  storeU64 t TktOff.shares (b - x)
  storeU64 t TktOff.paid (← checkedAdd64 (← loadU64 t TktOff.paid) paid)
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSlot slot
  log64 EVT_EXIT (← loadU64 t TktOff.ticketNo) x paid (b - x)
  if x == b then closeTicket cData ticket wallet

/-- Op 8 (`InitPins`): one-shot. Creates the singleton PDA `["edpn", bump]` that pins Toly's Core and PercolatorVault
    program ids on this cluster; this program's upgrade authority signs it (ProgramData check, the
    PositionCustody v2 / BufferTranche v2 pattern). Accounts (7): `0. pins (W)`, `1. authority (W,S)`, `2. selfProg`,
    `3. progData`, `4. percProg`, `5. pvProg`, `6. sysProg`. Ix data: `[8, bump]`. -/
@[noinline] def handleInitPins (input : Ptr) : SolanaM Unit := do
  let (n, pins, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor pins
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let pvProg    ← AccountView.nextCursor percProg
  let sysProg   ← AccountView.nextCursor pvProg
  requireNonDup pins; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup pvProg; requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pins) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isSigner pins)) DErr.badPins
  -- the upgrade authority: selfProg = this program (`Program { programdata }`), progData = `ProgramData { slot, Some(auth) }`
  requireKeyEq (AccountView.keyPtr selfProg) progId DErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr selfProg)) DErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen selfProg) >= 36) DErr.notUpgradeAuth
  let spData := AccountView.dataPtr selfProg
  SolanaM.require ((← loadU32 spData 0) == 2) DErr.notUpgradeAuth
  SolanaM.require (← key4Eq (spData + 4) (AccountView.keyPtr progData)) DErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr progData)) DErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progData) >= 45) DErr.notUpgradeAuth
  let pdData := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 pdData 0) == 3 && (← loadU8 pdData 12) == 1) DErr.notUpgradeAuth
  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) DErr.notUpgradeAuth
  -- the pins: two distinct executable programs, neither of them this one
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) DErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr pvProg) progId)) DErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) DErr.progMismatch
  SolanaM.require (← AccountView.isExecutable pvProg) DErr.progMismatch
  -- one-shot creation: the runtime derives the PDA from the seeds, so a pins key that is not PDA["edpn", bump] fails
  -- the signed CPIs
  SolanaM.require ((← AccountView.dataLen pins) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  let curLam ← AccountView.lamports pins
  if curLam < PINS_RENT then
    systemTransfer sysProg authority pins (PINS_RENT - curLam)
  cpiAllocPins sysProg pins bump
  cpiAssignPins sysProg pins progId bump
  let d := AccountView.dataPtr pins
  zeroWords d 0 (PinsOff.size >>> 3)
  storeU32 d PinsOff.magic MAGIC_PINS
  storeU8  d PinsOff.bump bump
  pubkeyCopy (d + PinsOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (d + PinsOff.pvProg)   (AccountView.keyPtr pvProg)
  log64 EVT_PINS 0 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitTranche input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleSync input
  else if op == 3 then handleRequestExit input
  else if op == 4 then handleExit input
  else if op == 5 then handleCancelExit input
  else if op == 8 then handleInitPins input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.EarnDirect
