/-
  Companions.BetaGate
  Creator allowlist + launch caps for the launcher path: a companion program over the rewritten
  Core (market of 424 bytes, `Percolator/Records.lean`), in the style of its companions (client pre-created,
  self-signing config account; PDA-created records like `InsuranceModule.InitPool`; zero Core CPI).

  What Core cannot do (VERIFIED): anyone may create a market on Core directly (Op 2). So this gate applies to
  launches under a launcher config that pins it, not to Core. It touches no market or token funds (G4): it holds no token account and
  makes no Core CPI. The SOL it moves is a permit's rent.

  Instructions (1-byte opcode):
  0. `InitGate`         one-shot: caps, `open`, authority (Squads vault PDA), pins launcher + Core program ids.
  1. `GrantPermit`      authority: create the creator's `CreatorPermit` at the canonical PDA of `["bgpm", cfg, creator]`: the one
     address and bump that `sol_try_find_program_address` gives (theorems `BetaGateVerify.permit_address`, `one_permit_address`).
  2. `RevokePermit`     authority: `revoked = 1`. No op clears it, and `GrantPermit` refuses the address of a permit that is there.
  3. `SetCaps`          authority: beta tuning of the caps.
  4. `SetOpen`          authority: toggle `open` (0 = permits required).
  5. `RenounceAuthority` authority: `authority := 0`; from then on ops 1 to 5 are refused (GA freeze). A launch that passes the creator's permit still counts in it.
  6. `RecordLaunch`     called BY THE LAUNCHER (CPI) at the end of `LaunchMarket`. Authenticated by the
     launcher's own PDA signer `["lspl", rec.key, bump]` of the pinned launcher program (only that
     program can sign it, and only it calls this), so a call cannot be replayed or forged by a third
     party (a "record owned by the launcher" alone would be replayable: anyone could re-present the
     same record and burn a creator's quota). It reads the BORN Core market (not launcher-passed
     numbers), enforces the caps (G2) and, when `open == 0`, a valid permit (G1), then counts the launch
     in the creator's permit if the launch passes it. With `open == 1` it need not, and `revoked` and the limit are not asked.

  Security note (spec "Risk"): the authority is an admin key, which Toly's design avoids. It can only
  change launch policy for the launcher path, cannot touch existing markets or funds, and is renounceable.
-/
import LeanSVM
import Percolator.Layout
import Companions.CoreCompat
import Companions.Launcher

namespace Companions.BetaGate

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_GCFG   : UInt32 := 0x54414742 -- "BGAT"
def MAGIC_PERMIT : UInt32 := 0x4D504742 -- "BGPM"
def TAG_PERMIT   : UInt32 := 0x6D706762 -- "bgpm"
def EVT_INIT     : UInt64 := 101
def EVT_GRANT    : UInt64 := 102
def EVT_REVOKE   : UInt64 := 103
def EVT_CAPS     : UInt64 := 104
def EVT_OPEN     : UInt64 := 105
def EVT_RENOUNCE : UInt64 := 106
def EVT_RECORD   : UInt64 := 107

namespace GErr
  def notAuthority   : UInt64 := 920
  def permitMissing  : UInt64 := 921
  def permitRevoked  : UInt64 := 922
  def limitReached   : UInt64 := 923
  def capOi          : UInt64 := 924
  def capIm          : UInt64 := 925
  def capMove        : UInt64 := 926
  def capStaleness   : UInt64 := 927
  def capTradeFee    : UInt64 := 928
  def badParams      : UInt64 := 929
  def badLauncher    : UInt64 := 930
  def mktMismatch    : UInt64 := 931
  def cfgMismatch    : UInt64 := 932
  def badPermitAcct  : UInt64 := 933
  def badRent        : UInt64 := 934
end GErr

/-! ### Exact byte offsets: `GateCfg` (192 B), `CreatorPermit` (96 B) -/

namespace CfgOff
  def size                 : UInt64 := 192
  def magic                : UInt64 := 0   -- u32 "BGAT"
  def version              : UInt64 := 4   -- u8 (1)
  def open_                : UInt64 := 5   -- u8 (0 = permits required, 1 = anyone within caps)
  def authority            : UInt64 := 8   -- Pubkey (Squads vault PDA; all zero = renounced)
  def launcherProg         : UInt64 := 40  -- Pubkey (pinned launcher program id)
  def percProg             : UInt64 := 72  -- Pubkey (pinned Core program id)
  def maxOiCap             : UInt64 := 104 -- u64 (base units)
  def minImBps             : UInt64 := 112 -- u64
  def maxMoveBpsCap        : UInt64 := 120 -- u64
  def maxStalenessCap      : UInt64 := 128 -- u64
  def maxMarketsPerCreator : UInt64 := 136 -- u64
  def maxTradeFeeBps       : UInt64 := 144 -- u64
  def permitsGranted       : UInt64 := 152 -- u64 (telemetry)
end CfgOff

namespace PermitOff
  def size            : UInt64 := 96
  def magic           : UInt64 := 0   -- u32 "BGPM"
  def bump            : UInt64 := 4   -- u8
  def revoked         : UInt64 := 5   -- u8
  def cfg             : UInt64 := 8   -- Pubkey
  def creator         : UInt64 := 40  -- Pubkey
  def marketsLaunched : UInt64 := 72  -- u64
  def grantSlot       : UInt64 := 80  -- u64
  def lastLaunchSlot  : UInt64 := 88  -- u64
end PermitOff

/- Fields of the launcher's `MarketRecord` this gate reads (`Companions/Launcher.lean` `RecOff`:
    magic "PLMR" @0, splitBump @4, market @40, creator @72, marketId @104; record size 208 B).
    Only these offsets are relied on; `minLen` is the smallest record that contains them. -/
namespace LauncherRec
  def magic     : UInt32 := 0x524D4C50 -- "PLMR"
  def tagSplit  : UInt32 := 0x6C70736C -- "lspl": launcher's `["lspl", rec, bump]` PDA signer
  def splitBump : UInt64 := 4
  def market    : UInt64 := 40
  def creator   : UInt64 := 72
  def marketId  : UInt64 := 104
  def minLen    : UInt64 := 112
end LauncherRec

/- Cap / config parameters in instruction data (`InitGate` and `SetCaps`). -/
namespace CapIx
  def maxOiCap             : UInt64 := 8
  def minImBps             : UInt64 := 16
  def maxMoveBpsCap        : UInt64 := 24
  def maxStalenessCap      : UInt64 := 32
  def maxMarketsPerCreator : UInt64 := 40
  def maxTradeFeeBps       : UInt64 := 48
  def open_                : UInt64 := 56 -- InitGate only
  def setCapsLen           : UInt64 := 56
  def initLen              : UInt64 := 64
end CapIx

theorem gate_layout_sizes_valid :
    CfgOff.permitsGranted + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    PermitOff.lastLaunchSlot + 8 ≤ PermitOff.size ∧ PermitOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 ≤ CfgOff.maxOiCap ∧ PermitOff.creator + 32 ≤ PermitOff.marketsLaunched ∧
    LauncherRec.marketId + 8 ≤ LauncherRec.minLen ∧ CapIx.open_ + 1 ≤ CapIx.initLen := by
  decide

/-! ### The decision logic, as pure `UInt64` functions (the handlers call exactly these, so the
    theorems below are about the code that runs, not about a separate model). -/

/-- `0` iff the born market parameters are inside the caps; else the first violated cap's code (G2). -/
@[inline] def capVerdict (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64) : UInt64 :=
  if maxOi > capOi then GErr.capOi
  else if imBps < minIm then GErr.capIm
  else if maxMove > capMove then GErr.capMove
  else if staleness > capStale then GErr.capStaleness
  else if fee > capFee then GErr.capTradeFee
  else 0

/-- `0` iff the permit requirement is satisfied (G1). `bound` = the permit account is this gate's
    permit for this creator; with `open_ = 0` it must also be unrevoked and under the market limit. -/
@[inline] def permitVerdict (open_ : UInt8) (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64) : UInt64 :=
  if open_ != 0 then 0
  else if !bound then GErr.permitMissing
  else if revoked != 0 then GErr.permitRevoked
  else if launched >= maxMk then GErr.limitReached
  else 0

/-- The full launch decision: caps always (G2), permit when closed (G1). `0` = allowed. -/
@[inline] def launchVerdict (open_ : UInt8) (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64)
    (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64) : UInt64 :=
  let c := capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee
  if c != 0 then c else permitVerdict open_ bound revoked launched maxMk

/-- **G2** (`caps_enforced`): an allowed launch is inside every cap, whatever `open` is. -/
theorem caps_enforced (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64) :
    capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee = 0 →
    maxOi ≤ capOi ∧ minIm ≤ imBps ∧ maxMove ≤ capMove ∧ staleness ≤ capStale ∧ fee ≤ capFee := by
  unfold capVerdict
  intro h
  by_cases h1 : capOi < maxOi
  · simp [h1, GErr.capOi] at h
  by_cases h2 : imBps < minIm
  · simp [h1, h2, GErr.capIm] at h
  by_cases h3 : capMove < maxMove
  · simp [h1, h2, h3, GErr.capMove] at h
  by_cases h4 : capStale < staleness
  · simp [h1, h2, h3, h4, GErr.capStaleness] at h
  by_cases h5 : capFee < fee
  · simp [h1, h2, h3, h4, h5, GErr.capTradeFee] at h
  exact ⟨UInt64.not_lt.mp h1, UInt64.not_lt.mp h2, UInt64.not_lt.mp h3, UInt64.not_lt.mp h4, UInt64.not_lt.mp h5⟩

/-- **G2'**: conversely a launch inside all caps passes the cap check (the gate does not over-refuse). -/
theorem caps_complete (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64)
    (h1 : maxOi ≤ capOi) (h2 : minIm ≤ imBps) (h3 : maxMove ≤ capMove) (h4 : staleness ≤ capStale)
    (h5 : fee ≤ capFee) :
    capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee = 0 := by
  unfold capVerdict
  have e1 : ¬ capOi < maxOi := UInt64.not_lt.mpr h1
  have e2 : ¬ imBps < minIm := UInt64.not_lt.mpr h2
  have e3 : ¬ capMove < maxMove := UInt64.not_lt.mpr h3
  have e4 : ¬ capStale < staleness := UInt64.not_lt.mpr h4
  have e5 : ¬ capFee < fee := UInt64.not_lt.mpr h5
  simp [e1, e2, e3, e4, e5]

/-- **G1** (`closed_requires_permit`): with `open = 0` an allowed launch has a bound, unrevoked permit
    that is still under the market limit. -/
theorem closed_requires_permit (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64) :
    permitVerdict 0 bound revoked launched maxMk = 0 →
    bound = true ∧ revoked = 0 ∧ launched < maxMk := by
  unfold permitVerdict
  intro h
  by_cases hb : bound = true
  · by_cases hr : revoked = 0
    · by_cases hl : launched < maxMk
      · exact ⟨hb, hr, hl⟩
      · have : launched ≥ maxMk := UInt64.not_lt.mp hl
        simp [hb, hr, this, GErr.limitReached] at h
    · simp [hb, hr, GErr.permitRevoked] at h
  · simp [hb, GErr.permitMissing] at h

/-- **G1'** (`open_skips_permit`): with `open ≠ 0` no permit is needed (caps still apply via `launchVerdict`). -/
theorem open_skips_permit (open_ : UInt8) (h : open_ ≠ 0) (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64) :
    permitVerdict open_ bound revoked launched maxMk = 0 := by
  unfold permitVerdict
  simp [h]

/-- **G1+G2 combined** (`launch_allowed_sound`): an allowed launch satisfies "caps ok ∧ (open ∨ valid permit)". -/
theorem launch_allowed_sound (open_ : UInt8) (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64)
    (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64) :
    launchVerdict open_ bound revoked launched maxMk maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee = 0 →
    (maxOi ≤ capOi ∧ minIm ≤ imBps ∧ maxMove ≤ capMove ∧ staleness ≤ capStale ∧ fee ≤ capFee) ∧
    (open_ ≠ 0 ∨ (bound = true ∧ revoked = 0 ∧ launched < maxMk)) := by
  unfold launchVerdict
  intro h
  by_cases hc : capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee = 0
  · have hcb : (capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee != 0) = false := by
      simp [hc]
    simp only [hcb] at h
    refine ⟨caps_enforced _ _ _ _ _ _ _ _ _ _ hc, ?_⟩
    by_cases ho : open_ = 0
    · subst ho
      exact Or.inr (closed_requires_permit bound revoked launched maxMk h)
    · exact Or.inl ho
  · have hcb : (capVerdict maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee != 0) = true := by
      simp [hc]
    simp only [hcb] at h
    exact absurd h hc

/-- **G1+G2 complete** (`launch_allowed_complete`): conversely, caps ok and (open or valid permit) is allowed. -/
theorem launch_allowed_complete (open_ : UInt8) (bound : Bool) (revoked : UInt8) (launched maxMk : UInt64)
    (maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee : UInt64)
    (hc : maxOi ≤ capOi ∧ minIm ≤ imBps ∧ maxMove ≤ capMove ∧ staleness ≤ capStale ∧ fee ≤ capFee)
    (hp : open_ ≠ 0 ∨ (bound = true ∧ revoked = 0 ∧ launched < maxMk)) :
    launchVerdict open_ bound revoked launched maxMk maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee = 0 := by
  unfold launchVerdict
  have h0 := caps_complete maxOi imBps maxMove staleness fee capOi minIm capMove capStale capFee hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  simp only [h0]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  rcases hp with ho | ⟨hb, hr, hl⟩
  · exact open_skips_permit open_ ho bound revoked launched maxMk
  · have hge : ¬ launched ≥ maxMk := by simpa using hl
    unfold permitVerdict
    simp [hb, hr, hge]

/-- **Counter bound** (`count_within_limit`): a counted launch on a closed gate never takes
    `marketsLaunched` past `maxMarketsPerCreator`, and the `+ 1` cannot wrap. -/
theorem count_within_limit (launched maxMk : UInt64) (h : launched < maxMk) :
    launched + 1 ≤ maxMk ∧ launched ≤ launched + 1 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have hm : maxMk.toNat < 2 ^ 64 := maxMk.toNat_lt
  have hn : (launched + 1).toNat = launched.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega)⟩

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- All 32 bytes zero. -/
def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`: Toly's 3-seed
    `[tag, key, bump]` PDA check (`RewardModule.verifyRewAuthPda`, RM:524-544), as in `Launcher.verifyPda3`.
    Here it proves the signer is the launcher's `["lspl", rec, bump]` PDA. The account must ALSO be a
    signer, so the runtime has already proven the digest is off-curve and signed by the launcher. -/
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

/-- Seeds `["bgpm", cfgKey, creatorKey, bump]` in `sbuf` (88 B): returns the 1-entry signer array. -/
def writePermitSeeds (sbuf : Ptr) (cfgKeyPtr creatorKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 72
  storeU32 sbuf 0 TAG_PERMIT
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;          storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;     storeU64 seedsArr 24 32
  storeU64 seedsArr 32 creatorKeyPtr; storeU64 seedsArr 40 32
  storeU64 seedsArr 48 (sbuf + 4);    storeU64 seedsArr 56 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 4
  return signersArr

/-- PDA-signed `System::Allocate` (opcode 8) of `permit` (same shape as `InsuranceModule.systemAllocateInsPoolSigned`). -/
@[noinline] def sysAllocatePermit (sysProg permit : AccountView) (space : UInt64)
    (cfgKeyPtr creatorKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 224
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas permit 1 1
  writeAccountInfo infos permit
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writePermitSeeds sbuf cfgKeyPtr creatorKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- PDA-signed `System::Assign` (opcode 1) of `permit` to `newOwnerKeyPtr` (this program). -/
@[noinline] def sysAssignPermit (sysProg permit : AccountView) (newOwnerKeyPtr : Ptr)
    (cfgKeyPtr creatorKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwnerKeyPtr
  writeMeta metas permit 1 1
  writeAccountInfo infos permit
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writePermitSeeds sbuf cfgKeyPtr creatorKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- `permitKey` and `bump` must be the canonical address and bump of `["bgpm", cfg, creator]` under this program. Some lower bumps give
    addresses this program can sign for too, and a permit there would have its own `revoked` byte and its own count. Only `GrantPermit` checks
    this: `RecordLaunch` takes a permit that an older build granted at such an address, if the program was upgraded in place. -/
@[noinline] def requirePermitPda (cfgKeyPtr creatorKeyPtr : Ptr) (bump : UInt8) (progId permitKeyPtr : Ptr) : SolanaM Unit := do
  let buf ← Launcher.derivePdaL TAG_PERMIT cfgKeyPtr creatorKeyPtr 32 progId GErr.badPermitAcct
  SolanaM.require (← pubkeyEq (buf + 72) permitKeyPtr) GErr.badPermitAcct
  SolanaM.require ((← loadU8 buf 4) == bump) GErr.badPermitAcct

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_GCFG) PErr.invalidMagic

/-- `authority` signed and is the (not renounced) configured authority. -/
def requireAuthority (cfg authority : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (!(← keyIsZero (cData + CfgOff.authority))) GErr.notAuthority
  requireKeyEq (AccountView.keyPtr authority) (cData + CfgOff.authority) GErr.notAuthority

/-- A permit of THIS gate (owned by this program, exact size, magic, bound to `cfg`). -/
def checkPermit (permit cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr permit) progId) GErr.badPermitAcct
  SolanaM.require ((← AccountView.dataLen permit) == PermitOff.size) GErr.badPermitAcct
  SolanaM.require ((← loadU32 (AccountView.dataPtr permit) PermitOff.magic) == MAGIC_PERMIT) GErr.badPermitAcct
  requireKeyEq (AccountView.dataPtr permit + PermitOff.cfg) (AccountView.keyPtr cfg) GErr.cfgMismatch

/-- Sanity of the cap numbers (what Core would accept anyway; stops nonsense like `minImBps = 0`). -/
def validCaps (maxOi minIm maxMove stale fee : UInt64) : Bool :=
  maxOi > 0 && minIm >= 1 && minIm <= 10_000 && maxMove >= 1 && maxMove <= 10_000 && stale >= 1 && fee <= 1000

/-- Copy the five caps + market limit from ix data at `CapIx` offsets into the cfg, validated. -/
def writeCaps (cData ixPtr : Ptr) : SolanaM Unit := do
  let maxOi  ← loadU64 ixPtr CapIx.maxOiCap
  let minIm  ← loadU64 ixPtr CapIx.minImBps
  let maxMv  ← loadU64 ixPtr CapIx.maxMoveBpsCap
  let stale  ← loadU64 ixPtr CapIx.maxStalenessCap
  let maxMk  ← loadU64 ixPtr CapIx.maxMarketsPerCreator
  let fee    ← loadU64 ixPtr CapIx.maxTradeFeeBps
  SolanaM.require (validCaps maxOi minIm maxMv stale fee) GErr.badParams
  storeU64 cData CfgOff.maxOiCap maxOi
  storeU64 cData CfgOff.minImBps minIm
  storeU64 cData CfgOff.maxMoveBpsCap maxMv
  storeU64 cData CfgOff.maxStalenessCap stale
  storeU64 cData CfgOff.maxMarketsPerCreator maxMk
  storeU64 cData CfgOff.maxTradeFeeBps fee

/-! ### Instructions -/

/-- Op 0 (`InitGate`): one-shot. Accounts (4): `0. cfg (W, S)` fresh 192 B owned by this program,
    `1. authority` (nonzero; Squads vault PDA), `2. launcherProg`, `3. percProg`.
    Ix data (64 B): `[0, pad×7, maxOiCap, minImBps, maxMoveBpsCap, maxStalenessCap, maxMarketsPerCreator,
    maxTradeFeeBps, open:u8, pad×7]`. -/
def handleInitGate (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= CapIx.initLen) Err.invalidInstructionData
  let authority ← AccountView.nextCursor cfg
  let launcher  ← AccountView.nextCursor authority
  let percProg  ← AccountView.nextCursor launcher
  requireNonDup cfg; requireNonDup authority; requireNonDup launcher; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- the authority must be a real key (all zero = renounced; a gate born renounced would be unusable)
  SolanaM.require (!(← keyIsZero (AccountView.keyPtr authority))) GErr.badParams
  let open_ ← loadU8 ix.ptr CapIx.open_
  SolanaM.require (open_ <= 1) GErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  writeCaps cData ix.ptr
  storeU32 cData CfgOff.magic MAGIC_GCFG
  storeU8  cData CfgOff.version 1
  storeU8  cData CfgOff.open_ open_
  pubkeyCopy (cData + CfgOff.authority)    (AccountView.keyPtr authority)
  pubkeyCopy (cData + CfgOff.launcherProg) (AccountView.keyPtr launcher)
  pubkeyCopy (cData + CfgOff.percProg)     (AccountView.keyPtr percProg)
  log64 EVT_INIT open_.toUInt64 (← loadU64 cData CfgOff.maxOiCap) (← loadU64 cData CfgOff.maxMarketsPerCreator) 0

/-- Op 1 (`GrantPermit`). Accounts (6): `0. cfg (W)`, `1. authority (S)`, `2. permit (W)` the system-owned,
    empty canonical PDA `["bgpm", cfg, creator, bump]`, `3. creator`, `4. payer (S, W)`, `5. sysProg`.
    Ix data (16 B): `[1, bump:u8, pad×6, rentLamports:u64]`. Cannot re-grant (PDA already used). -/
def handleGrantPermit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 16) Err.invalidInstructionData
  let authority ← AccountView.nextCursor cfg
  let permit    ← AccountView.nextCursor authority
  let creator   ← AccountView.nextCursor permit
  let payer     ← AccountView.nextCursor creator
  let sysProg   ← AccountView.nextCursor payer
  requireNonDup cfg; requireNonDup authority; requireNonDup permit; requireNonDup creator
  requireNonDup sysProg
  -- The rent payer may be the authority itself (slot 4 a duplicate of slot 1): a Squads vault PDA can sign only for
  -- itself, so under K4 (authority = Squads vault) the vault must be able to pay. Any other duplicate is refused.
  let payerAcc ← AccountView.resolveDup payer 1 authority PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  requireAuthority cfg authority
  SolanaM.require (← AccountView.isSigner payerAcc) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payerAcc) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable permit) Err.invalidAccountData
  checkSystemProg sysProg
  SolanaM.require (!(← AccountView.isSigner permit)) GErr.badPermitAcct
  -- 1-lamport pre-funding of the PDA cannot block the grant (same as `InsuranceModule.handleInitPool`):
  -- it must be an uncreated System-owned 0-byte account.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr permit) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen permit) == 0) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  requirePermitPda (AccountView.keyPtr cfg) (AccountView.keyPtr creator) bump progId (AccountView.keyPtr permit)
  let rentLamports ← loadU64 ix.ptr 8
  -- rent exemption for 96 B: (128 + 96) * 3480 * 2
  SolanaM.require (rentLamports >= 1_559_040) GErr.badRent
  let curLam ← AccountView.lamports permit
  if curLam < rentLamports then
    systemTransfer sysProg payerAcc permit (rentLamports - curLam)
  sysAllocatePermit sysProg permit PermitOff.size (AccountView.keyPtr cfg) (AccountView.keyPtr creator) bump
  sysAssignPermit sysProg permit progId (AccountView.keyPtr cfg) (AccountView.keyPtr creator) bump
  let pData := AccountView.dataPtr permit
  zeroWords pData 0 (PermitOff.size >>> 3)
  storeU32 pData PermitOff.magic MAGIC_PERMIT
  storeU8  pData PermitOff.bump bump
  pubkeyCopy (pData + PermitOff.cfg)     (AccountView.keyPtr cfg)
  pubkeyCopy (pData + PermitOff.creator) (AccountView.keyPtr creator)
  storeU64 pData PermitOff.grantSlot (← getSlot)
  let cData := AccountView.dataPtr cfg
  let pg ← checkedAdd64 (← loadU64 cData CfgOff.permitsGranted) 1
  storeU64 cData CfgOff.permitsGranted pg
  log64 EVT_GRANT 0 0 pg 0

/-- Op 2 (`RevokePermit`). Accounts (3): `0. cfg`, `1. authority (S)`, `2. permit (W)`. Ix data: `[2]`. -/
def handleRevokePermit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let authority ← AccountView.nextCursor cfg
  let permit    ← AccountView.nextCursor authority
  requireNonDup cfg; requireNonDup authority; requireNonDup permit
  checkCfg cfg progId
  requireAuthority cfg authority
  SolanaM.require (← AccountView.isWritable permit) Err.invalidAccountData
  checkPermit permit cfg progId
  storeU8 (AccountView.dataPtr permit) PermitOff.revoked 1
  log64 EVT_REVOKE 0 0 0 0

/-- Op 3 (`SetCaps`). Accounts (2): `0. cfg (W)`, `1. authority (S)`. Ix data (56 B): `[3, pad×7, caps…]`
    (same offsets as `InitGate`). Affects only future launches. -/
def handleSetCaps (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= CapIx.setCapsLen) Err.invalidInstructionData
  let authority ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup authority
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  requireAuthority cfg authority
  let cData := AccountView.dataPtr cfg
  writeCaps cData ix.ptr
  log64 EVT_CAPS (← loadU64 cData CfgOff.maxOiCap) (← loadU64 cData CfgOff.minImBps)
    (← loadU64 cData CfgOff.maxTradeFeeBps) (← loadU64 cData CfgOff.maxMarketsPerCreator)

/-- Op 4 (`SetOpen`). Accounts (2): `0. cfg (W)`, `1. authority (S)`. Ix data (2 B): `[4, open ∈ {0,1}]`. -/
def handleSetOpen (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup authority
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  requireAuthority cfg authority
  let open_ ← loadU8 ix.ptr 1
  SolanaM.require (open_ <= 1) GErr.badParams
  storeU8 (AccountView.dataPtr cfg) CfgOff.open_ open_
  log64 EVT_OPEN open_.toUInt64 0 0 0

/-- Op 5 (`RenounceAuthority`): irreversible GA freeze. Accounts (2): `0. cfg (W)`, `1. authority (S)`. Ix data: `[5]`. -/
def handleRenounce (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let authority ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup authority
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  requireAuthority cfg authority
  let cData := AccountView.dataPtr cfg
  zeroWords cData CfgOff.authority 4
  log64 EVT_RENOUNCE 0 0 0 0

/-- Op 6 (`RecordLaunch`): CPI from the launcher at the end of `LaunchMarket`.
    Accounts (5): `0. cfg`, `1. permit (W)` (this creator's permit PDA; may be an empty/foreign account
    when `open = 1`), `2. launcherSig (S)` = the launcher's `["lspl", rec, bump]` PDA, `3. rec` (launcher
    `MarketRecord`, owner = pinned launcher), `4. mkt` (the BORN Core market). Ix data: `[6]`. -/
def handleRecordLaunch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let permit ← AccountView.nextCursor cfg
  let sig    ← AccountView.nextCursor permit
  let rec_   ← AccountView.nextCursor sig
  let mkt    ← AccountView.nextCursor rec_
  requireNonDup cfg; requireNonDup permit; requireNonDup sig; requireNonDup rec_; requireNonDup mkt
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- (1) the caller is the pinned launcher: `rec` is its record, `sig` is its PDA for that record and signed.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) (cData + CfgOff.launcherProg)) GErr.badLauncher
  SolanaM.require ((← AccountView.dataLen rec_) >= LauncherRec.minLen) GErr.badLauncher
  let rData := AccountView.dataPtr rec_
  SolanaM.require ((← loadU32 rData 0) == LauncherRec.magic) GErr.badLauncher
  SolanaM.require (← AccountView.isSigner sig) GErr.badLauncher
  verifyPda3 LauncherRec.tagSplit (AccountView.keyPtr rec_) (← loadU8 rData LauncherRec.splitBump)
    (cData + CfgOff.launcherProg) (AccountView.keyPtr sig) GErr.badLauncher
  -- (2) the market is the launcher's market for that record (Core-written birth fields).
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) GErr.mktMismatch
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) GErr.mktMismatch
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) GErr.mktMismatch
  requireKeyEq (AccountView.keyPtr mkt) (rData + LauncherRec.market) GErr.mktMismatch
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 rData LauncherRec.marketId)) GErr.mktMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr sig) GErr.mktMismatch
  -- (3) is `permit` this creator's permit of THIS gate?
  let mut bound := false
  let mut revoked : UInt8 := 0
  let mut launched : UInt64 := 0
  if (← pubkeyEq (AccountView.ownerPtr permit) progId) && (← AccountView.dataLen permit) == PermitOff.size then
    let pData := AccountView.dataPtr permit
    if (← loadU32 pData PermitOff.magic) == MAGIC_PERMIT &&
       (← pubkeyEq (pData + PermitOff.cfg) (AccountView.keyPtr cfg)) &&
       (← pubkeyEq (pData + PermitOff.creator) (rData + LauncherRec.creator)) then
      bound := true
      revoked ← loadU8 pData PermitOff.revoked
      launched ← loadU64 pData PermitOff.marketsLaunched
  -- (4) decision: caps always (G2), permit when closed (G1).
  let verdict := launchVerdict (← loadU8 cData CfgOff.open_) bound revoked launched
    (← loadU64 cData CfgOff.maxMarketsPerCreator)
    (← loadU64 mData MktOff.maxOi) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.maxMoveBps)
    (← loadU64 mData MktOff.maxStaleness) (← loadU64 mData MktOff.tradeFeeBps)
    (← loadU64 cData CfgOff.maxOiCap) (← loadU64 cData CfgOff.minImBps) (← loadU64 cData CfgOff.maxMoveBpsCap)
    (← loadU64 cData CfgOff.maxStalenessCap) (← loadU64 cData CfgOff.maxTradeFeeBps)
  SolanaM.require (verdict == 0) verdict
  -- (5) count it against the creator's permit (when there is one).
  if bound then
    SolanaM.require (← AccountView.isWritable permit) Err.invalidAccountData
    let pData := AccountView.dataPtr permit
    let cnt ← checkedAdd64 launched 1
    storeU64 pData PermitOff.marketsLaunched cnt
    storeU64 pData PermitOff.lastLaunchSlot (← getSlot)
  log64 EVT_RECORD (← loadU64 mData MktOff.marketId) (if bound then launched + 1 else 0) (← loadU8 cData CfgOff.open_).toUInt64 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitGate input
  else if op == 1 then handleGrantPermit input
  else if op == 2 then handleRevokePermit input
  else if op == 3 then handleSetCaps input
  else if op == 4 then handleSetOpen input
  else if op == 5 then handleRenounce input
  else if op == 6 then handleRecordLaunch input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.BetaGate
