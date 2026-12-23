/-
  Companions.LongTailVault (LTV) v7 (PROD-027: creator lock 1128 and RC v8 cfg only 1129, docs/ltv-spec.md section 1). v6 notes (council lean-ltv-r4, owner decision PROD-017, lane lean-ltv-fix4: CREATOR-ONLY beta. InitRoot and
  InitVault refuse the exit lane (1127), so no new cfg can book exitLane = 1, and `EXIT_LANE_ON = false` makes every withdrawal take the
  RC's records gate (gate 0) and refuses outside money (1125) also on a cfg an older ELF wrote with exitLane = 1. The v5 exit-lane code below is kept for the joint LTV + RC v8 round but is UNREACHABLE: see "v6" notes.
  v5 = council lean-ltv-r3 fixes, ELF b1d0b280: seniors exit through the RC's EXIT LANE, the junior keeps the records gate, outside money only
  where the root declares an exit lane; v4 = FeedRelay fix round 6, ELF d59f029b: relay cfg version
  1124 + Pyth only 1120; v3 = council lean-ltv-r2 fixes, ELF 1961ea2c; v2 = fd21cd5, ELF e171a6e3; v1 = fdf188a, ELF ef20e485)
  The creator-junior / senior waterfall over the RiskController-owned long-tail LP portfolio, as a thin
  companion over UNMODIFIED Toly Core (`percolator-lean` d8dee78). Spec: docs/ltv-spec.md (canonical statement of the interface,
  what gate 0 does and does not promise, and the residuals; this header does not restate it).

  What it does (and what it does NOT do):
  - The LP capital is a Core portfolio owned by the RiskController PDA (RC v1.1, `Companions/RiskController.lean`).
    RC lets only its `lpAuth` withdraw (`handleLpWithdraw`); this program's PDA `ltvPda = PDA["pltv", cfg, bump]`
    IS that `lpAuth` (InitVault checks it), so the ONLY way capital leaves the LP is through the waterfall below.
  - v2 (r1 #5): a one-shot `LtvRoot` written only by this program's UPGRADE AUTHORITY pins the canonical Core, RC and
    FeedRelay program ids; InitVault refuses any other `percProg` / `rcProg` / relay program, so a cfg owned by this
    program always sits on the genuine Core + RC (the depositor's signature is only ever forwarded to the pinned Core).
  - v2 (r1 #4): the market must be priced by a smoothed FeedRelay TWAP: `mkt.oracleAuth == PDA["frly", relayCfg]` of the
    pinned FeedRelay, relay mode 1 bound to this market, EWMA on (`1 <= ewmaAlphaBps <= 5000`). The oracle authority is
    frozen at market birth in Core, so the check at InitVault holds for the life of the vault.
  - v3 (r2 #1): the relay's SOURCE is pinned too: `LtvRoot` v2 (272 B) also carries the oracle guardian and up to three
    allowed source-owner programs (Pyth receiver, Switchboard); InitVault refuses a relay whose `sourceOwner` is not on that
    list (1120), whose guardian is not the root's (1121) or whose source age / confidence terms exceed the canonical bounds
    (1122), so a creator cannot price an `allowOutside` vault off a self-owned source. Same chain as Launcher v6.
    It also pins the RC's dial setter (`riskAuth`) to the root's `dialAuth` (1123; zero = frozen), so nobody but the protocol
    can raise lambda under the seniors (r2 #4).
  - Deposits are plain Core Op 6 into the LP portfolio, signed by the depositor (Core's deposit is permissionless,
    `Core/VaultOps.lean:36-58`); the LTV measures the delta of `lp.capital` and books claims.
  - V (vault value) = `lp.capital + lp.totalLockedMm` read live from Core (same notion as RC's `C_m`), priced only on
    Core's post-oracle state (v2, r1 #6: every open LP leg refreshed this slot AND matching the live market `entryK == kSide`,
    post-oracle flag, exact cached margin: Core's own `checkAllLegsFreshLoop` with the bound market as context, as Core Op 7
    does). Deposits and junior withdrawals with an open LP also need a non-stale oracle (`age <= maxStaleness`).
    Senior value `min(V, C)`, junior value `V - min(V, C)` (v2.2 `vault_lp_v18.rs:80`): the creator junior absorbs
    every loss first, gains above `C` accrue to the junior.
  - v2 (r1 veto B): the junior floor is charged on the LIVE senior claim (C minus the 1,000 dead shares' claim), so once no
    live senior share is left the junior can withdraw everything (docs/ltv-spec.md section 1: "residual >= minJunior or 0").
  - v2 (r1 #8): while the LP holds an open position the junior must also leave the LP's Core initial margin (`totalIm`) in
    the vault, so a loss the smoothed mark has not booked yet cannot be shifted to the seniors by a junior exit.
  - Shares are receipt accounts (`ShareAcct`, program-owned), not an SPL mint: nothing on the money path needs a token CPI.
  - Not built (docs/ltv-spec.md section 1): rescue (impaired deposits at NAV) and capacity bonds; v2 refuses senior deposits while V < C.
  - v5 (council lean-ltv-r3 veto 1): the LTV depends on the RC only through the narrow interface RC-LTV-1 (docs/ltv-spec.md section 2), never on RC
    internals beyond the fields below (no rcfg size equality, no W reads). v7 (PROD-027) reads exactly three more rcfg fields: the version byte and the two record sums:
    * header: rcfg owned by the root-pinned rcProg, `dataLen >= 456` (v7), magic "PLRC" @0, bump @4, version byte @7 == 6 (v7: RC v8 only,
      refused with 1129 otherwise), percProg @8, dex @40, market @72, LP @104, riskAuth @136, lpAuth @168 (identical in RC v2 .. v8);
    * v7 creator lock: `requireRcRecordsClosed` on the two `cpiRcWithdraw` callers, rules in docs/ltv-spec.md section 1 and R30d / R30h;
    * RC op 5 LpWithdraw: the 11 fixed accounts, then up to 2 RC-specific accounts the client passes after the LTV's own list, forwarded
      verbatim (never as signers); data `[5, src = 0 (the LP), gate, 0×5, amount @8]`;
    * `gate = 1` is the EXIT LANE: the RC applies NO record / W / covers gate to its lpAuth, only Core's own withdraw rule (Op 7:
      `capital - amount + lockedMm >= totalIm`) holds.
      `gate = 0` is the RC's normal records gate. An RC that ignores the gate byte would silently gate seniors on records, so the LTV
      sends gate 1 only when the upgrade-authority root declares (`exitLane = 1`) that its pinned rcProg implements it.
    * v6 (council lean-ltv-r4 veto A6, PROD-017): everything in this list that depends on `exitLane = 1` is UNREACHABLE. The r4 Attacker
      showed that ANY RC-gate bypass for LP capital (the junior once no live senior is left, and a senior lane payout too) can strip the LP
      under RC holders, whose closes Core then refuses (107 / 108). InitRoot refuses exitLane = 1 and InitVault refuses a root carrying it
      (both 1127), so every new cfg books exitLane = 0; and every use of the byte is conjoined with `EXIT_LANE_ON = false`, so also a cfg
      an older ELF wrote with exitLane = 1 sends gate 0 on every LTV withdrawal (senior and junior) and takes no outside money.
    * (v5, dormant) Seniors (ExecRedeem) use the exit lane; the junior (WithdrawJunior) keeps the records gate while any live senior share exists
      (council r3: "put the W limit on the junior") and takes the lane once none is left (self-attack SA1b). The junior's own rule (floor + Core IM) then means no junior withdrawal can take capacity a senior needs, and the junior
      is frozen while any senior is blocked (theorems `junior_leaves_senior_capacity`, `junior_frozen_while_senior_blocked`).
    * InitVault refuses `allowOutside = 1` unless the root declares an exit lane (1125); with v6 no root can, so every vault is
      creator-only: only the junior owner may DepositSenior (a cfg with exitLane = 0 refuses other money, 1125). The r3 hedged-pair lock
      therefore reaches only the creator's own capital, both her junior and her own senior shares (docs/ltv-spec.md R30d / PROD-015).
    * v6 residual R30f (stated, latent in creator-only): the junior has no cooldown and is priced on any Core-fresh mark, so a junior owner
      can withdraw ahead of a move larger than junior + IM and leave the loss on the seniors. In a creator-only vault every senior share
      is the creator's own, so this only moves her money between her own tranches; it must be closed before outside money is re-enabled.
  - v5 (r3 R27, self-attack SA3): an ExecRedeem on a stale mark (oracle older than Core's maxStaleness, or market not ACTIVE) with an
    open LP lands only when the junior covers the LP's whole Core IM (`V - min(V, IM) ≥ min(V, C)`); then it pays exactly what it would
    after any unbooked loss ≤ IM (`stale_gate_exact`), so no loss moves onto stayers and nothing moves to the junior. Otherwise it waits
    (1126) for a fresh mark or a flat LP: anyone may StartWindDown a stale market and ClearDeadLeg the LP's leg (Core ops 14 / 13).
  - v5 (r3 G1): the relay must be Pyth (v4, 1120); Switchboard is refused before any other relay check. allowlist slots 0..2 all count.
  - Residual stated, not hidden (docs/ltv-spec.md R30b): Core's margin on the LP's LIVE legs cannot leave while they are open (Core 107).
    The v7 creator lock (R30d), the holders' residual (R30h) and the RC version rule (R30i) are in docs/ltv-spec.md only.
    Details and tests: docs/ltv-spec.md sections 3-5.

  Instructions (1-byte opcode), error band 1040-1059 (+ v3 1120-1123, v4 1124, v5 1125-1126, v6 1127), events 161-169. v2 appends accounts at the END of v1 lists:
  0 InitVault      `[cfg(W,S fresh 320 B), payer(S), percProg, dex, mkt, lpPfl, rcProg, rcfg, ltvPda, root, relayCfg]`
                   data `[0, bump, allowOutside, pad5, cooldown@8, floorBps@16, minJunior@24, juniorOwner@32(32)]` (64 B)
  1 DepositSenior  `[cfg(W), holder(W; fresh 128 B signs on first use), depositor(S), depositorTok(W), percProg, dex(W), lpPfl(W),
                    mint, vaultPda(W), tokProg, mkt]`, data `[1, pad7, amount@8]`
  2 DepositJunior  `[cfg(W), juniorOwner(S), tok(W), percProg, dex(W), lpPfl(W), mint, vaultPda(W), tokProg]`, data `[2, pad7, amount@8]`
  3 RequestRedeem  `[cfg(W), holder(W), owner(S), lpPfl]`, data `[3, pad7, shares@8]`
  4 CancelRedeem   `[cfg(W), holder(W), owner(S)]`, data `[4]`
  5 ExecRedeem     `[cfg(W), holder(W), owner(S), ltvPda, rcProg, rcfg, rcPda, percProg, dex(W), lpPfl(W), destTok(W), mint, vaultPda(W), tokProg, mkt,
                    ..≤2 RC extras]`, data `[5]` (v5: RC gate = cfg.exitLane)
  6 WithdrawJunior `[cfg(W), juniorOwner(S), ltvPda, rcProg, rcfg, rcPda, percProg, dex(W), lpPfl(W), destTok(W), mint, vaultPda(W), tokProg, mkt,
                    ..≤2 RC extras]`, data `[6, pad7, amount@8]` (v5: RC records gate, always)
  7 InitRoot       `[root(W,S fresh 312 B), authority(S), selfProg, programData, percProg, rcProg, feedRelayProg]`,
                   data `[7, pad7, oracleGuardian@8, dialAuth@40, feedOwner0@72, feedOwner1@104, feedOwner2@136, exitLane@168, pad7]` (176 B; v5)
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels
import Companions.FeedRelay

namespace Companions.LongTailVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_LTV   : UInt32 := 0x56544C50 -- "PLTV"
def MAGIC_SHARE : UInt32 := 0x48534C50 -- "PLSH"
def TAG_LTV     : UInt32 := 0x76746c70 -- "pltv"
def MAGIC_RCFG  : UInt32 := 0x43524C50 -- RiskController cfg "PLRC"
def MAGIC_ROOT  : UInt32 := 0x52544C50 -- "PLTR"
def EVT_INIT      : UInt64 := 161
def EVT_DEP_SR    : UInt64 := 162
def EVT_DEP_JR    : UInt64 := 163
def EVT_REQ       : UInt64 := 164
def EVT_REDEEM    : UInt64 := 165
def EVT_JR_WD     : UInt64 := 166
def EVT_CANCEL    : UInt64 := 167
def EVT_ROOT      : UInt64 := 168

/-- Genesis dead shares: the first senior deposit mints `x` shares of which 1,000 are owned by nobody (vl: 1,000 dead shares). -/
def DEAD_SHARES : UInt64 := 1000
/-- Minimum redemption cooldown (v2.2: ≥ 150 slots). -/
def MIN_COOLDOWN : UInt64 := 150
/-- Long-tail price smoothing the vault demands of its FeedRelay (Toly `ewmaBlendU64` weight on the new price, bps):
    at least 1 (smoothing on) and at most 50% per crank. -/
def MAX_RELAY_ALPHA : UInt64 := 5000
/-- v3 (council lean-ltv-r2 #1): canonical source terms the vault demands of its relay (same numbers as Launcher v6
    `CANON_MAX_AGE_SECS/SLOTS`, `CANON_MAX_CONF_BPS`): a Pyth source at most 60 s old (Switchboard: 150 slots), confidence at
    most 200 bps of the price. -/
def CANON_MAX_AGE_SECS  : UInt64 := 60
def CANON_MAX_AGE_SLOTS : UInt64 := 150
def CANON_MAX_CONF_BPS  : UInt64 := 200
/-- v7 (PROD-027): the rcfg bytes the LTV reads end at 456 (`rcShort` @448 + 8). Every RC v8 cfg (version byte 6) is 504 B or larger; the header
    fields (lpAuth @168 + 32 = 200) are unchanged since RC v2, but v7 also reads `rcLong` @440, `rcShort` @448 and the version byte @7, and
    requires version 6 (`RC_VERSION`), so RC v2 .. v7b cfgs (version byte != 6) are refused with `LErr.rcVersion`. -/
def RC_HDR_MIN : UInt64 := 456
/-- v7 (PROD-027, R30i on chain): the RC cfg version byte @7 the LTV accepts (RC v8: stress lock + receivers). -/
def RC_VERSION : UInt8 := 6
def RC_VERSION_OFF : UInt64 := 7
/-- v7: RC cfg `rcLong` @440 / `rcShort` @448: the sums of the open holder records (raw-basis units, RC `CfgOff.rcLong` / `rcShort`). -/
def RC_LONG_OFF  : UInt64 := 440
def RC_SHORT_OFF : UInt64 := 448
/-- v7 (LOW-1, joint with RC v8d): the RC cfg's dex @40 and marketId @232 (RC `CfgOff`), read to tell a live bound market from a closed one. -/
def RC_DEX_OFF : UInt64 := 40
def RC_MARKETID_OFF : UInt64 := 232
/-- v5 (RC-LTV-1): LpWithdraw gate byte (data[2]): 0 = the RC's records gate, 1 = the exit lane (Core's own withdraw rule only). -/
def GATE_RECORDS   : UInt8 := 0
def GATE_EXIT_LANE : UInt8 := 1
/-- v6 (PROD-017, self-attack 4 A4): the exit lane is OFF in this build. Every use of `cfg.exitLane` is conjoined with this constant, so
    a cfg that already carries exitLane = 1 (written by the v5 ELF at the same program id before an in-place upgrade) is treated as 0:
    gate 0 for every withdrawal and no outside deposits. The dormant v5 branches stay in the source for the joint LTV + RC v8 round. -/
def EXIT_LANE_ON : Bool := false

-- Error band 1040-1059 (docs/ltv-spec.md).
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
  def badOracle      : UInt64 := 1058 -- v2: market not priced by a smoothed FeedRelay (mode 1) of the pinned relay program
  def notAuthorized  : UInt64 := 1059 -- v2: InitRoot not signed by this program's upgrade authority
  -- v3 band extension 1120-1129 (1040-1059 is full; 1060-1119 belong to other companions)
  def badSource      : UInt64 := 1120 -- v3: the relay's pinned source owner is not on the root's allowlist / (v4) source type not Pyth V2
  def badGuardian    : UInt64 := 1121 -- v3: the relay's guardian is not the root's oracle guardian
  def badTerms       : UInt64 := 1122 -- v3: relay source age / confidence terms outside the canonical bounds
  def badDialAuth    : UInt64 := 1123 -- v3 (r2 #4): the RC's riskAuth (dial setter) is not the root's dialAuth
  def badRelayVer    : UInt64 := 1124 -- v4 (FeedRelay fix round 6, council lean-feedrelay-r6 #5): relay cfg version is not FeedRelay.RELAY_VERSION
  def noExitLane     : UInt64 := 1125 -- v5 (council lean-ltv-r3 veto 1): allowOutside = 1 on a root whose RC has no exit lane
  def staleHold      : UInt64 := 1126 -- v5 (self-attack SA3): stale / non-ACTIVE mark, open LP, junior below the LP's IM: the exit waits
  def rcRecordsOpen  : UInt64 := 1128 -- v7 (council lean-ltv-r6 veto A2, PROD-027): creator-side withdrawal while the RC cfg has open holder records (rcLong + rcShort > 0) and the market is not RESOLVED / TOMBSTONED
  def rcVersion      : UInt64 := 1129 -- v7 (PROD-027): the rcfg is not an RC v8 cfg (version byte @7 != 6)
  def laneOff        : UInt64 := 1127 -- v6 (council lean-ltv-r4 veto A6, PROD-017): the exit lane is off for the creator-only beta (InitRoot exitLane = 1, InitVault on such a root)
end LErr

/-! ### Exact byte offsets: `LtvCfg` (320 B) -/
namespace CfgOff
  def size         : UInt64 := 320
  def magic        : UInt64 := 0    -- u32 "PLTV"
  def bump         : UInt64 := 4    -- u8 bump of ltvPda = PDA["pltv", cfg, bump]
  def allowOutside : UInt64 := 5    -- u8: 1 = senior deposits from anyone; 0 = only the junior owner (RC27-3 long-tail rule)
  def version      : UInt64 := 6    -- u8 = 3 (v5)
  def exitLane     : UInt64 := 7    -- u8 (v5): copy of root.exitLane at InitVault: 1 = seniors exit on the RC's exit lane (gate 1)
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

/-! ### Exact byte offsets: `LtvRoot` (312 B, v5): the canonical program ids, written once by the upgrade authority -/
namespace RootOff
  def size          : UInt64 := 312
  def magic         : UInt64 := 0    -- u32 "PLTR"
  def version       : UInt64 := 4    -- u8 = 3 (v3: oracle pins; v5: exit lane)
  def percProg      : UInt64 := 8    -- canonical Core
  def rcProg        : UInt64 := 40   -- canonical RiskController
  def feedRelayProg : UInt64 := 72   -- canonical FeedRelay
  def authority     : UInt64 := 104  -- upgrade authority that wrote it (info)
  def createdSlot   : UInt64 := 136
  def oracleGuardian : UInt64 := 144 -- v3: the only guardian (halt key) a relay may have (production: the protocol's Squads vault)
  def dialAuth      : UInt64 := 176  -- v3 (r2 #4): the only `riskAuth` (RC dial setter: lambda, kink, tiers) a vault's RC may have; zero = RC dials frozen
  def feedOwner0    : UInt64 := 208  -- v3: allowed relay source owners (Pyth receiver, Switchboard); a zero entry is unused
  def feedOwner1    : UInt64 := 240
  def feedOwner2    : UInt64 := 272
  def exitLane      : UInt64 := 304  -- v5: u8, 1 = the upgrade authority declares that `rcProg` implements the RC-LTV-1 exit lane (gate 1)
end RootOff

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
    ShOff.cfg + 32 = ShOff.owner ∧ ShOff.owner + 32 = ShOff.shares ∧
    RootOff.percProg + 32 = RootOff.rcProg ∧
    RootOff.rcProg + 32 = RootOff.feedRelayProg ∧ RootOff.feedRelayProg + 32 = RootOff.authority ∧
    RootOff.authority + 32 = RootOff.createdSlot ∧ RootOff.createdSlot + 8 = RootOff.oracleGuardian ∧
    RootOff.oracleGuardian + 32 = RootOff.dialAuth ∧ RootOff.dialAuth + 32 = RootOff.feedOwner0 ∧ RootOff.feedOwner0 + 32 = RootOff.feedOwner1 ∧
    RootOff.feedOwner1 + 32 = RootOff.feedOwner2 ∧ RootOff.feedOwner2 + 32 = RootOff.exitLane ∧ RootOff.exitLane + 8 = RootOff.size ∧
    CfgOff.version + 1 = CfgOff.exitLane ∧ CfgOff.exitLane + 1 = CfgOff.percProg ∧ RC_HDR_MIN = RC_SHORT_OFF + 8 ∧ RC_LONG_OFF + 8 = RC_SHORT_OFF ∧ RC_VERSION_OFF + 1 = 8 := by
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

/-! ### v2 (council lean-ltv-r1): live claim, junior-exit guards, and the waterfall as a state machine

  Veto B was a liveness bug the pointwise lemmas above could not see: the 1,000 dead shares kept `C >= 1000` for ever, so the
  floor `⌈C·floor⌉ > 0` made a zero junior residual impossible. v2 charges the floor on the LIVE claim only, and the theorems
  below are stated over every op sequence (`ltvRun`), not one op. -/

def DEAD : Nat := 1000

/-- Claim of the live (non-dead) senior shares: `C - min(C, ⌊DEAD·C/S⌋)`, 0 when `S = 0` (runtime `liveClaim`). -/
def liveClaimN (c s : Nat) : Nat := if s = 0 then 0 else c - min c (DEAD * c / s)

/-- The junior-withdrawal decision (runtime `jrCoverOk && jrResidualOk`): `a ≤ j`, `j - a ≥ need`, `j - a = 0 ∨ j - a ≥ mj`. -/
def jrOkN (j a need mj : Nat) : Bool :=
  decide (a ≤ j) && decide (need ≤ j - a) && (decide (j - a = 0) || decide (mj ≤ j - a))

theorem liveClaim_le (c s : Nat) : liveClaimN c s ≤ c := by
  unfold liveClaimN; split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- At par (`S = C ≥ DEAD`) the live claim is `C - 1000`: exactly the claim of the shares people hold. -/
theorem liveClaim_par (c : Nat) (h : DEAD ≤ c) : liveClaimN c c = c - DEAD := by
  unfold liveClaimN
  have hc : c ≠ 0 := by unfold DEAD at h; omega
  have hpos : 0 < c := Nat.pos_of_ne_zero hc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Nat.mul_div_cancel DEAD hpos, Nat.min_eq_right h]

/-- Waterfall state (Nat): `v` = V, `c` = C, `s` = S (incl. dead), `held` = live shares of all holders (free + pending). -/
structure LtvSt where
  v : Nat
  c : Nat
  s : Nat
  held : Nat

/-- The six money ops plus any market move of V (trading PnL, donations, fees: Core decides V, the LTV only reads it). -/
inductive LtvOp where
  | depSenior (x : Nat)
  | depJunior (x : Nat)
  | redeem (sh pay : Nat)
  | wdJunior (a im : Nat)
  | market (v' : Nat)

/-- One op with the runtime's guards; a refused op leaves the state unchanged (the tx reverts). -/
def ltvStep (fl mj : Nat) (st : LtvSt) : LtvOp → LtvSt
  | .depSenior x =>
      let tot := if st.s = 0 then x else depShares x st.s st.c
      let mine := if st.s = 0 then x - DEAD else tot
      if st.c ≤ st.v ∧ (st.s = 0 → DEAD < x) ∧ floorReq (liveClaimN (st.c + x) (st.s + tot)) fl ≤ st.v - st.c then
        ⟨st.v + x, st.c + x, st.s + tot, st.held + mine⟩
      else st
  | .depJunior x => ⟨st.v + x, st.c, st.s, st.held⟩
  | .redeem sh pay =>
      if sh ≤ st.held ∧ pay ≤ payoutOf sh st.v st.c st.s then
        ⟨st.v - pay, st.c - claimOf sh st.c st.s, st.s - sh, st.held - sh⟩
      else st
  | .wdJunior a im =>
      if jrOkN (juniorVal st.v st.c) a (floorReq (liveClaimN st.c st.s) fl + im) mj then
        ⟨st.v - a, st.c, st.s, st.held⟩
      else st
  | .market v' => ⟨v', st.c, st.s, st.held⟩

def ltvRun (fl mj : Nat) (st : LtvSt) (ops : List LtvOp) : LtvSt := ops.foldl (ltvStep fl mj) st

/-- The book invariant: shares are par claim (`S = C`), and `S` is the live shares plus the 1,000 dead (or the vault never had
    a senior: `S = 0`, no holder). -/
def ltvInv (st : LtvSt) : Prop := st.s = st.c ∧ ((st.s = 0 ∧ st.held = 0) ∨ st.s = st.held + DEAD)

theorem ltvInv_genesis (v : Nat) : ltvInv ⟨v, 0, 0, 0⟩ := by
  unfold ltvInv; simp

theorem ltvInv_zero {st : LtvSt} (h : ltvInv st) (hs : st.s = 0) : st.held = 0 := by
  rcases h.2 with ⟨_, h2⟩ | h2
  · exact h2
  · have : DEAD = 1000 := rfl
    omega

theorem ltvInv_pos {st : LtvSt} (h : ltvInv st) (hs : st.s ≠ 0) : st.s = st.held + DEAD := by
  rcases h.2 with ⟨h1, _⟩ | h2
  · exact absurd h1 hs
  · exact h2

/-- **THEOREM 8 (`ltvStep_inv`)**: every op (accepted or refused) keeps the book invariant. -/
theorem ltvStep_inv (fl mj : Nat) (st : LtvSt) (op : LtvOp) (h : ltvInv st) : ltvInv (ltvStep fl mj st op) := by
  have hsc : st.s = st.c := h.1
  cases op with
  | depSenior x =>
      by_cases hs : st.s = 0
      · have hc : st.c = 0 := by omega
        have hheld : st.held = 0 := ltvInv_zero h hs
        simp only [ltvStep, hs, ite_true]
        split
        · rename_i hg
          have hd : DEAD < x := hg.2.1 trivial
          unfold ltvInv
          refine ⟨by simp only; omega, Or.inr ?_⟩
          simp only
          omega
        · exact h
      · have hpos : 0 < st.c := by omega
        have hds : depShares x st.s st.c = x := by rw [hsc]; exact deposit_par x st.c hpos
        have h2 : st.s = st.held + DEAD := ltvInv_pos h hs
        simp only [ltvStep, hs, ite_false, hds]
        split
        · unfold ltvInv
          refine ⟨by simp only; omega, Or.inr ?_⟩
          simp only
          omega
        · exact h
  | depJunior x => exact h
  | redeem sh pay =>
      simp only [ltvStep]
      split
      · rename_i hg
        have hsh := hg.1
        by_cases hs : st.s = 0
        · have hheld : st.held = 0 := ltvInv_zero h hs
          have h0 : sh = 0 := by omega
          subst h0
          have hcl : claimOf 0 st.c st.s = 0 := by unfold claimOf; simp
          rw [hcl]
          unfold ltvInv
          simp only [Nat.sub_zero]
          exact h
        · have hpos : 0 < st.c := by omega
          have hcl : claimOf sh st.c st.s = sh := by rw [hsc]; exact redeem_par sh st.c hpos
          have h2 : st.s = st.held + DEAD := ltvInv_pos h hs
          rw [hcl]
          unfold ltvInv
          refine ⟨by simp only; omega, Or.inr ?_⟩
          simp only
          omega
      · exact h
  | wdJunior a im =>
      simp only [ltvStep]
      split
      · exact h
      · exact h
  | market v' => exact h

/-- **THEOREM 9 (`ltvRun_inv`)**: after ANY sequence of ops from a vault with no senior yet, the invariant holds. -/
theorem ltvRun_inv (fl mj : Nat) : ∀ (ops : List LtvOp) (st : LtvSt), ltvInv st → ltvInv (ltvRun fl mj st ops)
  | [], st, h => h
  | op :: rest, st, h => by
      unfold ltvRun; simp only [List.foldl]
      exact ltvRun_inv fl mj rest (ltvStep fl mj st op) (ltvStep_inv fl mj st op h)

/-- **THEOREM 10 (`junior_full_exit`, council lean-ltv-r1 veto B)**: in every reachable state with no live senior share left
    and a flat LP (`im = 0`) the junior can withdraw its WHOLE value: the guard accepts `a = V - min(V, C)` leaving 0. -/
theorem junior_full_exit (fl mj : Nat) (st : LtvSt) (h : ltvInv st) (hh : st.held = 0) :
    jrOkN (juniorVal st.v st.c) (juniorVal st.v st.c) (floorReq (liveClaimN st.c st.s) fl + 0) mj = true := by
  have hlive : liveClaimN st.c st.s = 0 := by
    by_cases hs : st.s = 0
    · unfold liveClaimN; simp [hs]
    · have h2 := ltvInv_pos h hs
      have hsD : st.s = DEAD := by omega
      have hcD : st.c = DEAD := by have := h.1; omega
      rw [hsD, hcD]; decide
  rw [hlive]
  have hf : floorReq 0 fl = 0 := by unfold floorReq; simp
  rw [hf]
  unfold jrOkN
  simp

/-- Corollary over runs: from genesis, after any ops, once every live share has been redeemed the junior can fully exit. -/
theorem junior_full_exit_run (fl mj v0 : Nat) (ops : List LtvOp) (hh : (ltvRun fl mj ⟨v0, 0, 0, 0⟩ ops).held = 0) :
    let st := ltvRun fl mj ⟨v0, 0, 0, 0⟩ ops
    jrOkN (juniorVal st.v st.c) (juniorVal st.v st.c) (floorReq (liveClaimN st.c st.s) fl + 0) mj = true :=
  junior_full_exit fl mj _ (ltvRun_inv fl mj ops _ (ltvInv_genesis v0)) hh

/-- While live seniors exist (`held > 0`, floor ≥ 1 bps) the floor is positive, so the junior can never leave 0. -/
theorem floor_binds_with_live_seniors (fl : Nat) (st : LtvSt) (h : ltvInv st) (hh : 0 < st.held) (hfl : 1 ≤ fl) :
    0 < floorReq (liveClaimN st.c st.s) fl := by
  have hsc : st.s = st.c := h.1
  have hs0 : st.s ≠ 0 := fun hs => by have := ltvInv_zero h hs; omega
  have hs : st.s = st.held + DEAD := ltvInv_pos h hs0
  have hD : DEAD ≤ st.c := by omega
  have hl : liveClaimN st.c st.s = st.held := by rw [hsc, liveClaim_par st.c hD]; omega
  rw [hl]; unfold floorReq
  have : 1 ≤ st.held * fl := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **THEOREM 11 (`jr_keeps_im`)**: an accepted junior withdrawal leaves at least the LP's Core initial margin plus the floor
    (r1 #8: a loss the smoothed mark has not booked yet stays on the junior). -/
theorem jr_keeps_im (j a f im mj : Nat) (h : jrOkN j a (f + im) mj = true) : f + im ≤ j - a ∧ a ≤ j := by
  unfold jrOkN at h; simp at h; omega

/-! #### v5 (council lean-ltv-r3 veto 1): seniors on the RC exit lane, the junior behind them

  On the exit lane (RC-LTV-1 gate 1) the RC applies nothing of its own to an lpAuth withdrawal, so a senior payment is refused only by
  Core's Op 7 rule (`Core/VaultOps.lean:90-93`): `amount ≤ capital` and `capital - amount + lockedMm ≥ totalIm`. With the LTV's
  `V = capital + lockedMm`, records, W, hedged pairs and record shaping cannot refuse it: a flat LP (`lk = im = 0`) pays any
  `pay ≤ capital`. `lk ≤ im` is Core's own relation on fresh legs (per-leg lockedMm = cachedMm ≤ cachedIm, mmBps ≤ imBps). -/

/-- Core Op 7's own withdraw rule on the LP portfolio, in the LTV's terms (`cap` = capital, `lk` = totalLockedMm, `im` = totalIm). -/
def coreWdOkN (cap lk im pay : Nat) : Prop := pay ≤ cap ∧ im ≤ cap - pay + lk

/-- A flat LP (no live leg: `lk = im = 0`) refuses no exit-lane payment up to its capital, whatever the RC's records say. -/
theorem flat_lp_exit_lane (cap pay : Nat) (h : pay ≤ cap) : coreWdOkN cap 0 0 pay := by
  unfold coreWdOkN; omega

/-- **THEOREM 14 (`junior_leaves_senior_capacity`)**: after any junior withdrawal the LTV accepts, a senior payment up to the WHOLE
    senior claim still passes Core's rule: the junior can never take capacity the seniors need (r3 veto 1, X3b). -/
theorem junior_leaves_senior_capacity (cap lk im c f a mj pay : Nat) (hlk : lk ≤ im)
    (hj : jrOkN (juniorVal (cap + lk) c) a (f + im) mj = true) (hpay : pay ≤ c) (ha : 0 < a) :
    coreWdOkN (cap - a) lk im pay := by
  have h := jr_keeps_im _ _ _ _ _ hj
  unfold juniorVal at h; unfold coreWdOkN; omega

/-- **THEOREM 15 (`junior_frozen_while_senior_blocked`)**: while ANY senior payment `pay ≤ C` is refused by Core's rule, every junior
    withdrawal is refused by the LTV (council r3: the junior "must not withdraw while seniors wait"). -/
theorem junior_frozen_while_senior_blocked (cap lk im c f a mj pay : Nat) (hlk : lk ≤ im) (hpay : pay ≤ c)
    (hblk : ¬ coreWdOkN cap lk im pay) (ha : 0 < a) : jrOkN (juniorVal (cap + lk) c) a (f + im) mj = false := by
  cases h : jrOkN (juniorVal (cap + lk) c) a (f + im) mj
  · rfl
  · have h2 := jr_keeps_im _ _ _ _ _ h
    unfold juniorVal at h2
    exact absurd (by unfold coreWdOkN; omega) hblk

/-- v5 (r3 R27): the value a senior exit is priced on while the mark is stale and the LP is open: `V - min(V, IM)`. -/
def staleValN (v im : Nat) : Nat := v - min v im

/-- **THEOREM 16 (`stale_payout_le_after_loss`)**: a stale-mark senior payout is never more than the same shares' payout after ANY
    unbooked loss `l ≤ IM` (the junior IM cushion's own bound), so a stale exit cannot move such a loss onto the seniors who stay. -/
theorem stale_payout_le_after_loss (sh v c s im l : Nat) (hl : l ≤ im) :
    payoutOf sh (staleValN v im) c s ≤ payoutOf sh (v - l) c s := by
  unfold payoutOf staleValN
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  omega

/-- **THEOREM 17 (`stale_gate_exact`)**: when the v5 stale gate passes (`min(V, C) ≤ V - min(V, IM)`: the junior covers the LP's
    whole IM), the payout at `V` EQUALS the payout after any unbooked loss `l ≤ IM`, so a stale exit takes exactly its share under
    every IM-bounded outcome: no loss moves onto the seniors who stay and no haircut moves to the junior (self-attack SA3). -/
theorem stale_gate_exact (sh v c s im l : Nat) (hg : min v c ≤ staleValN v im) (hl : l ≤ im) :
    payoutOf sh (v - l) c s = payoutOf sh v c s := by
  unfold staleValN at hg
  have : min (v - l) c = min v c := by omega
  unfold payoutOf; rw [this]

/-- A fresh mark (or a flat LP) is not haircut: `staleValN v 0 = v`. -/
theorem stale_val_flat (v : Nat) : staleValN v 0 = v := by unfold staleValN; omega

/-- The runtime junior-withdrawal decisions (`UInt64`, called verbatim by `handleWithdrawJunior`). -/
-- repin: the pure Bool/UInt64 helpers below are @[inline] (attribute only) so lean-svm's strict replay certifies their call sites
@[inline] def jrCoverOk (j a need : UInt64) : Bool := a <= j && need <= j - a
@[inline] def jrResidualOk (r mj : UInt64) : Bool := r == 0 || mj <= r

@[inline] def minU64 (a b : UInt64) : UInt64 := if a < b then a else b

/-! #### r2 #8: the senior deposit / redeem decisions as the runtime evaluates them, linked to the `Nat` state machine
  The three guards of `handleDepositSenior` (called verbatim there) and the payout / bookkeeping of `handleExecRedeem`.
  `mulDiv64` is the one primitive with no machine-checked spec in lean-svm at the pin (a 128-bit divide), so the theorems take
  its result as an explicit HYPOTHESIS about the returned value (`need.toNat = floorReq …`, `claimRed.toNat = claimOf …`); every
  other step (u64 compare, subtract, `min`) is proven equal to the model here, not tested. -/
@[inline] def depSolventU (v c : UInt64) : Bool := c <= v
@[inline] def depGenesisU (s amount : UInt64) : Bool := s != 0 || DEAD_SHARES < amount
@[inline] def depCoverU (v c need : UInt64) : Bool := need <= v - c

/-- **THEOREM 12 (`dep_guards_toNat`)**: the runtime's three deposit guards accept exactly what `ltvStep (.depSenior x)` accepts,
    given the junior-cover amount `need` the runtime computed equals the model's `floorReq (liveClaimN (C+x) (S+tot)) fl`. -/
theorem dep_guards_toNat (v c s amount need total : UInt64) (fl : Nat)
    (hneed : need.toNat = floorReq (liveClaimN (c.toNat + amount.toNat) (s.toNat + total.toNat)) fl) :
    (depSolventU v c && depGenesisU s amount && depCoverU v c need) = true ↔
      (c.toNat ≤ v.toNat ∧ (s.toNat = 0 → DEAD < amount.toNat) ∧
        floorReq (liveClaimN (c.toNat + amount.toNat) (s.toNat + total.toNat)) fl ≤ v.toNat - c.toNat) := by
  unfold depSolventU depGenesisU depCoverU
  have hD : DEAD_SHARES.toNat = DEAD := rfl
  by_cases hcv : c ≤ v
  · have hcv' : c.toNat ≤ v.toNat := UInt64.le_iff_toNat_le.mp hcv
    have hsub : (v - c).toNat = v.toNat - c.toNat := UInt64.toNat_sub_of_le v c hcv
    have hs0 : (s != 0) = true ↔ s.toNat ≠ 0 := by
      constructor
      · intro h hz; have : s = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
        simp [this] at h
      · intro h; simp only [bne_iff_ne, ne_eq]; intro hz; exact h (by rw [hz]; rfl)
    simp only [UInt64.le_iff_toNat_le, hsub, hcv, hcv', decide_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hD, ← hneed]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨trivial, ?_, h2⟩ ; intro hz; rcases h1 with h | h
      · exact absurd hz (hs0.mp h)
      · exact h
    · rintro ⟨_, h1, h2⟩; refine ⟨?_, h2⟩
      by_cases hz : s.toNat = 0
      · exact Or.inr (h1 hz)
      · exact Or.inl (hs0.mpr hz)
  · have hn : ¬ c.toNat ≤ v.toNat := fun h => hcv (UInt64.le_iff_toNat_le.mpr h)
    simp [UInt64.le_iff_toNat_le, hn]

/-- The runtime payout: `min(request-time value, value now)`. -/
theorem minU64_toNat (a b : UInt64) : (minU64 a b).toNat = min a.toNat b.toNat := by
  unfold minU64
  by_cases h : a < b
  · have h' := UInt64.lt_iff_toNat_lt.mp h; simp [h, Nat.min_eq_left (Nat.le_of_lt h')]
  · have h' : b.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
    simp [h, Nat.min_eq_right h']

/-- v5 (r3 R27): runtime of `staleValN` (called verbatim by `handleExecRedeem`). -/
@[inline] def staleValU (v im : UInt64) : UInt64 := v - minU64 v im

theorem staleValU_toNat (v im : UInt64) : (staleValU v im).toNat = staleValN v.toNat im.toNat := by
  unfold staleValU staleValN
  have hle : minU64 v im ≤ v := by
    unfold minU64; split
    · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
    · rename_i h; exact UInt64.not_lt.mp h
  rw [UInt64.toNat_sub_of_le v _ hle, minU64_toNat]

/-- **THEOREM 13 (`redeem_books_toNat`)**: `handleExecRedeem`'s bookkeeping (`C - claimRed`, `S - sh`, payout `min(req, now)`) equals
    `ltvStep (.redeem sh pay)` of the model, given `mulDiv64` returned the model's `claimOf` / `payoutOf` values. -/
theorem redeem_books_toNat (fl mj : Nat) (v c s sh reqVal nowVal claimRed : UInt64) (held : Nat)
    (hheld : sh.toNat ≤ held) (hsS : sh.toNat ≤ s.toNat)
    (hnow : nowVal.toNat = payoutOf sh.toNat v.toNat c.toNat s.toNat)
    (hcl : claimRed.toNat = claimOf sh.toNat c.toNat s.toNat) :
    ltvStep fl mj ⟨v.toNat, c.toNat, s.toNat, held⟩ (.redeem sh.toNat (minU64 reqVal nowVal).toNat) =
      ⟨v.toNat - (minU64 reqVal nowVal).toNat, (c - claimRed).toNat, (s - sh).toNat, held - sh.toNat⟩ := by
  have hpay : (minU64 reqVal nowVal).toNat ≤ payoutOf sh.toNat v.toNat c.toNat s.toNat := by
    rw [minU64_toNat, ← hnow]; exact Nat.min_le_right _ _
  have hclc : claimRed.toNat ≤ c.toNat := by
    rw [hcl]; unfold claimOf
    rcases Nat.eq_zero_or_pos s.toNat with hz | hpos
    · have : sh.toNat = 0 := by omega
      simp [this]
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right c.toNat hsS)
  have hc : (c - claimRed).toNat = c.toNat - claimRed.toNat := UInt64.toNat_sub_of_le c claimRed (UInt64.le_iff_toNat_le.mpr hclc)
  have hs : (s - sh).toNat = s.toNat - sh.toNat := UInt64.toNat_sub_of_le s sh (UInt64.le_iff_toNat_le.mpr hsS)
  simp only [ltvStep, hheld, hpay, and_self, ite_true, hc, hs, hcl]

/-- The runtime decision IS the Nat guard of the state machine (no model gap on this decision). -/
theorem jr_guards_toNat (j a need mj : UInt64) :
    (jrCoverOk j a need && jrResidualOk (j - a) mj) = jrOkN j.toNat a.toNat need.toNat mj.toNat := by
  unfold jrCoverOk jrResidualOk jrOkN
  by_cases hle : a ≤ j
  · have hsub : (j - a).toNat = j.toNat - a.toNat := UInt64.toNat_sub_of_le j a hle
    have hle' : a.toNat ≤ j.toNat := UInt64.le_iff_toNat_le.mp hle
    have heq : ((j - a) == 0) = decide (j.toNat - a.toNat = 0) := by
      rw [← hsub, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
    simp only [UInt64.le_iff_toNat_le, hsub, heq, hle', decide_true, Bool.true_and]
  · have hn : ¬ a.toNat ≤ j.toNat := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
    simp [UInt64.le_iff_toNat_le, hn]

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

/-- #392 (a record written or bound from an account with 0 lamports is deleted by the runtime at the end of the
    transaction, while its effect stays): a caller-supplied record must hold lamports before any store or bind.
    `lamports > 0` is enough, the runtime refuses a data account below the rent-exempt minimum. -/
def requireFunded (a : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports a) != 0) Err.accountNotRentExempt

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

/-- Some LP leg holds an open position (side ≠ flat). -/
-- repin: strict replay rejects a Bool-returning loop with an early `return true`; the result is carried in a UInt64 `acc`
-- (0 = no open leg yet, 1 = an open leg seen). The loads are pure, so scanning the remaining legs after a hit changes nothing.
def anyOpenLegLoop (lpData idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return acc
  else
    let lp := Core.Kernels.legPtrAt lpData idx
    let hit := (← Leg.get_active lp) != 0 && (← Leg.get_side lp) != SIDE_FLAT
    anyOpenLegLoop lpData (idx + 1) (if hit then 1 else acc)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- v2 (r1 #6): `V` is priced on Core's live post-oracle state. Every open LP leg was refreshed in the current slot AND
    matches the bound market (`entryK == kSide`, post-oracle flag, exact cached margin, fully locked): Core's own
    `checkAllLegsFreshLoop` with the market as `freshCtx`, exactly as Core Op 7 (`VaultOps.lean:81-89`). A flat LP passes.
    `needOracle` (deposits, junior withdrawals): with an open LP the market must be ACTIVE and its oracle not stale
    (Core's `checkOracleFresh`, error 106), so nobody prices a deposit or a junior exit on an old mark; a flat LP's V does not
    depend on the mark and passes. Returns whether the LP is open. -/
def requirePriced (lpData : Ptr) (percProg mkt : AccountView) (now : UInt64) (needOracle : Bool) : SolanaM Unit := do -- repin: was `SolanaM Bool` returning isOpen (callers read it with `anyOpenLegLoop` instead)
  let ctx ← stackAlloc Core.Kernels.FreshCtx.size
  Core.Kernels.FreshCtx.set_progId ctx (AccountView.keyPtr percProg)
  Core.Kernels.FreshCtx.set_mktArr ctx 0
  Core.Kernels.FreshCtx.set_nArr ctx 0
  -- the bound market account itself is the one-entry "trail" (an input-region account, non-dup checked by the caller)
  Core.Kernels.FreshCtx.set_trailStart ctx mkt
  Core.Kernels.FreshCtx.set_trailCnt ctx 1
  Core.Kernels.checkAllLegsFreshLoop lpData ctx now 0 true
  let isOpen := (← anyOpenLegLoop lpData 0 0) != 0
  if needOracle && isOpen then
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData 0) == MAGIC_MARKET) PErr.invalidMagic
    SolanaM.require ((← loadU8 mData Market.statusOff) == STATUS_ACTIVE) PErr.oracleStale
    Core.Kernels.checkOracleFresh mData now

/-- v5 (r3 R27): Core's own oracle staleness as a value (`Core.Kernels.checkOracleFresh` refuses on exactly `age > maxStaleness`),
    or the market not ACTIVE. `mkt` is the cfg-bound Core market (key-checked by `checkOut`). -/
def markStale (mkt : AccountView) (now : UInt64) : SolanaM Bool := do
  let mData := AccountView.dataPtr mkt
  let lastSlot ← Market.get_lastOracleSlot mData
  let maxStale ← Market.get_maxStaleness mData
  let age := if now >= lastSlot then now - lastSlot else 0
  let st ← loadU8 mData Market.statusOff
  return age > maxStale || st != STATUS_ACTIVE

/-- Mutable waterfall read `(C, S)`. -/
def getC (cData : Ptr) : SolanaM UInt64 := loadU64 cData CfgOff.seniorClaim
def getS (cData : Ptr) : SolanaM UInt64 := loadU64 cData CfgOff.shares


/-- `⌈C·floorBps/1e4⌉` (runtime of `floorReq`). -/
def floorNeed (c fl : UInt64) : SolanaM UInt64 := mulDiv64Ceil c fl 10000

/-- Junior value `V - min(V, C)`. -/
@[inline] def juniorValue (v c : UInt64) : UInt64 := v - minU64 v c

/-- v2 (veto B): claim of the live senior shares `C - min(C, ⌊1000·C/S⌋)` (runtime of `liveClaimN`). -/
def liveClaim (c s : UInt64) : SolanaM UInt64 := do
  if s == 0 then return 0
  let d ← mulDiv64 DEAD_SHARES c s
  return c - minU64 c d

/-- `p` holds the BPF upgradeable loader id `BPFLoaderUpgradeab1e11111111111111111111111` (same words as Launcher v5). -/
def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

/-- `authority` signs and is the upgrade authority of THIS program (Launcher v5 F2 / PositionCustody v2 pattern):
    `progAcc` = this program (loader `Program { programdata }`), `programData` = its `ProgramData { slot, Some(authority) }`. -/
def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) LErr.notAuthorized
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen programData) >= 45) LErr.notAuthorized
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) LErr.notAuthorized
  SolanaM.require ((← loadU8 pd 12) == 1) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) LErr.notAuthorized

/-- A genuine `LtvRoot` of this program (only `InitRoot`, signed by the upgrade authority, can write the magic). -/
def checkRoot (root : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr root) progId) LErr.progMismatch
  SolanaM.require ((← AccountView.dataLen root) == RootOff.size) LErr.progMismatch
  let rt := AccountView.dataPtr root
  SolanaM.require ((← loadU32 rt RootOff.magic) == MAGIC_ROOT) LErr.progMismatch
  return rt

/-- `keyPtr` equals a NONZERO allowlist entry at `base + off` (a zero entry is unused: it would otherwise match the System program id). -/
def allowEntry (base : Ptr) (off : UInt64) (keyPtr : Ptr) : SolanaM Bool := do
  if ← Core.Kernels.pubkeyIsZero (base + off) then return false
  pubkeyEq (base + off) keyPtr

/-- v2 (r1 #4) + v3 (r2 #1): the market is priced by a smoothed FeedRelay TWAP of the PINNED relay program, whose SOURCE is a real
    oracle network feed: relay cfg owned by `root.feedRelayProg`, mode 1 (the relay is `oracleAuth`), bound to this market
    instance and the pinned Core, EWMA on (`1 ≤ alpha ≤ MAX_RELAY_ALPHA`), Core's birth-frozen
    `mkt.oracleAuth == PDA["frly", relayCfg, pdaBump]` under the relay program (same chain as Launcher v5 `checkRelayOracle`), and
    - v3: the relay's pinned `sourceOwner` is on the root's allowlist (`feedOwner0..2`, written once by the upgrade authority),
      else a creator who owns the source account's program picks the mark (1120);
    - v4 (FeedRelay fix round 6, council lean-feedrelay-r6 #5 / G3): the relay cfg is the relay's current version (`RELAY_VERSION` = 3,
      1124) and its source type is Pyth V2 only (1120), the relay's own accepted set (`FeedRelay.relayAcceptsType`): the relay refuses a
      Switchboard or older cfg on every Push and Crank, so such a market would freeze. Both are checked right after the magic, before the
      PDA chain (ci/check-ltv-relay-native.lean runs them);
    - v3: `relay.guardian == root.oracleGuardian` (the guardian holds the halt key; a creator-held guardian could freeze or
      unfreeze the mark) (1121);
    - v3: `maxSourceAge ≤ canon` and `maxConfBps ≤ 200` (1122; same bounds as Launcher v6). A Pyth source's feed id is pinned
      by `InitRelay` itself (FeedRelay.lean:569). -/
def checkRelayOracle (rt : Ptr) (relay mkt : AccountView) (mData : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr relay) (rt + RootOff.feedRelayProg)) LErr.badOracle
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) LErr.badOracle
  let rData := AccountView.dataPtr relay
  SolanaM.require ((← loadU32 rData FeedRelay.CfgOff.magic) == FeedRelay.MAGIC_FRLY) LErr.badOracle
  -- v4 (council lean-feedrelay-r6 #5): the relay's current cfg version and its accepted source set (Pyth push feeds only)
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelayVer
  let sType ← loadU8 rData FeedRelay.CfgOff.sourceType
  SolanaM.require (FeedRelay.relayAcceptsType sType) LErr.badSource
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.mode) == 1) LErr.badOracle
  requireKeyEq (rData + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) LErr.badOracle
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.marketId) == (← Market.get_marketId mData)) LErr.badOracle
  requireKeyEq (rData + FeedRelay.CfgOff.percProg) (rt + RootOff.percProg) LErr.badOracle
  let alpha ← loadU64 rData FeedRelay.CfgOff.ewmaAlphaBps
  SolanaM.require (alpha >= 1 && alpha <= MAX_RELAY_ALPHA) LErr.badOracle
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rData FeedRelay.CfgOff.pdaBump)
    (rt + RootOff.feedRelayProg) (mData + Market.oracleAuthOff) LErr.badOracle
  -- v3 (r2 #1): the source is a real oracle-network feed and the halt key is the protocol's
  let own := rData + FeedRelay.CfgOff.sourceOwner
  let ok0 ← allowEntry rt RootOff.feedOwner0 own
  let ok1 ← allowEntry rt RootOff.feedOwner1 own
  let ok2 ← allowEntry rt RootOff.feedOwner2 own
  SolanaM.require (ok0 || ok1 || ok2) LErr.badSource
  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (rt + RootOff.oracleGuardian) LErr.badGuardian
  let age ← loadU64 rData FeedRelay.CfgOff.maxSourceAge
  SolanaM.require (age >= 1 && age <= CANON_MAX_AGE_SECS) LErr.badTerms   -- v4: Pyth only (publish-time seconds)
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.maxConfBps) <= CANON_MAX_CONF_BPS) LErr.badTerms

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

/-- RiskController op 5 `LpWithdraw`: the 11 fixed accounts `[rcfg, percProg, dex(W), lpPfl(W), rcPda, lpAuth = ltvPda (S), destTok(W), mint,
    vaultPda(W), tokProg, mkt]`, then up to 2 RC-specific extras (RC v8: the two receivers) forwarded verbatim, never as signers; data
    `[5, src = 0, gate, 0×5, amount @8]` (16 B). The LTV PDA signs as the RC's `lpAuth`. The RC PDA is not derived here: we pass the account
    the client supplied as `rcPda` and the RC checks it against `rcfg`. The only RC-state check the LTV itself makes before this call is
    `requireRcRecordsClosed` (v7); `checkOut`, the pricing and the waterfall checks also run first. -/
@[noinline] def cpiRcWithdraw (rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt x1 x2 : AccountView)
    (nx amount : UInt64) (gate : UInt8) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  -- v5 (RC-LTV-1): 11 fixed accounts + `nx ≤ 2` RC-specific extras forwarded verbatim (never as signers); data
  -- `[5, src 0 = the LP, gate, 0×5, amount]` (every pad byte written: an RC may read them)
  let buf ← stackAlloc 1088
  let metas := buf + 40
  let infos := buf + 256
  let data  := buf + 984
  let sbuf  := buf + 1000
  storeU64 data 0 0
  storeU8  data 0 5
  storeU8  data 2 gate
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
  if nx >= 1 then
    writeMeta (metas + 176) x1 (if (← AccountView.isWritable x1) then 1 else 0) 0
    writeAccountInfo (infos + 616) x1
  if nx >= 2 then
    writeMeta (metas + 192) x2 (if (← AccountView.isWritable x2) then 1 else 0) 0
    writeAccountInfo (infos + 672) x2
  let signersArr ← writeLtvSeeds sbuf cfgKeyPtr bump
  -- literal account counts per branch (the certifier bounds every CPI descriptor)
  let rc ← if nx >= 2 then do
      writeInstruction buf (AccountView.keyPtr rcProg) metas 13 data 16
      sysInvokeSignedC buf infos 13 signersArr 1
    else if nx >= 1 then do
      writeInstruction buf (AccountView.keyPtr rcProg) metas 12 data 16
      sysInvokeSignedC buf infos 12 signersArr 1
    else do
      writeInstruction buf (AccountView.keyPtr rcProg) metas 11 data 16
      sysInvokeSignedC buf infos 11 signersArr 1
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
  SolanaM.require (n >= 11 && ix.len >= 64) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor cfg
  let percProg ← AccountView.nextCursor payer
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpPfl    ← AccountView.nextCursor mkt
  let rcProg   ← AccountView.nextCursor lpPfl
  let rcfg     ← AccountView.nextCursor rcProg
  let ltvPda   ← AccountView.nextCursor rcfg
  let root     ← AccountView.nextCursor ltvPda
  let relay    ← AccountView.nextCursor root
  requireNonDup cfg; requireNonDup payer; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lpPfl; requireNonDup rcProg; requireNonDup rcfg; requireNonDup ltvPda; requireNonDup root
  requireNonDup relay
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  requireFunded cfg
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) (AccountView.keyPtr percProg))) LErr.progMismatch
  -- v2 (r1 #5): Core and RC are the canonical programs pinned in the upgrade-authority root
  let rt ← checkRoot root progId
  requireKeyEq (AccountView.keyPtr percProg) (rt + RootOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr rcProg)   (rt + RootOff.rcProg)   LErr.progMismatch
  -- Core accounts: genuine, same dex
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + Market.dexOff) (AccountView.keyPtr dex) LErr.bindMismatch
  SolanaM.require ((← loadU8 mData Market.statusOff) == STATUS_ACTIVE) LErr.badOracle
  -- v2 (r1 #4): priced by a smoothed FeedRelay TWAP of the pinned relay program
  checkRelayOracle rt relay mkt mData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  let lData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 lData 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  requireKeyEq (PortfolioHeader.ptr_dex lData) (AccountView.keyPtr dex) LErr.bindMismatch
  -- RiskController cfg: genuine (owner = rcProg), bound to the same market / dex / LP, lpAuth = our PDA
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) (AccountView.keyPtr rcProg)) Err.illegalOwner
  -- v7 (PROD-027): the LTV reads the fixed header plus `rcLong` / `rcShort` and the version byte, and requires an RC v8 cfg (version byte 6,
  -- at least 456 B); an older RC cfg (v2 / v3 / v7b: version != 6) is refused with 1129 (R30i, docs/ltv-spec.md)
  SolanaM.require ((← AccountView.dataLen rcfg) >= RC_HDR_MIN) Err.invalidAccountData
  let rData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU32 rData 0) == MAGIC_RCFG) PErr.invalidMagic
  SolanaM.require ((← loadU8 rData RC_VERSION_OFF) == RC_VERSION) LErr.rcVersion
  requireKeyEq (rData + 8)   (AccountView.keyPtr percProg) LErr.bindMismatch
  requireKeyEq (rData + 40)  (AccountView.keyPtr dex)      LErr.bindMismatch
  requireKeyEq (rData + 72)  (AccountView.keyPtr mkt)      LErr.bindMismatch
  requireKeyEq (rData + 104) (AccountView.keyPtr lpPfl)   LErr.bindMismatch
  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch
  -- v3 (r2 #4): the dial setter (lambda, kink, tiers: the LP's worst-case size N) is the protocol's key, or the dials are frozen
  requireKeyEq (rData + 136) (rt + RootOff.dialAuth)       LErr.badDialAuth
  -- the LP portfolio owner is the RC PDA["plrc", rcfg, rcBump] under rcProg: only the RC can move this capital
  verifyPda3 0x63726c70 (AccountView.keyPtr rcfg) (← loadU8 rData 4) (AccountView.keyPtr rcProg)
    (PortfolioHeader.ptr_owner lData) LErr.bindMismatch
  -- #392: the accounts whose addresses the cfg binds below hold lamports (rcfg and lpPfl are third-party records)
  requireFunded rcfg; requireFunded lpPfl; requireFunded mkt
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
  -- v5 (council lean-ltv-r3 veto 1): outside money only where the root declares the pinned RC's exit lane
  let lane ← loadU8 rt RootOff.exitLane
  -- v6 (council lean-ltv-r4 veto A6, PROD-017): creator-only beta: no vault on a root that declares the exit lane (also a root written by
  -- an older ELF), so cfg.exitLane is always 0 below and every withdrawal of this vault takes the RC's records gate
  SolanaM.require (lane == 0) LErr.laneOff
  SolanaM.require (allow == 0 || lane == 1) LErr.noExitLane
  SolanaM.require (cd >= MIN_COOLDOWN && cd <= 10000000) LErr.badParams
  SolanaM.require (fl >= 1000 && fl <= 10000) LErr.badParams
  SolanaM.require (mj > 0) LErr.badParams
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (ix.ptr + 32))) LErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_LTV
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.allowOutside allow
  storeU8  cData CfgOff.version 3
  storeU8  cData CfgOff.exitLane lane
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
  requireFunded holder
  let hData := AccountView.dataPtr holder
  zeroWords hData 0 (ShOff.size >>> 3)
  storeU32 hData ShOff.magic MAGIC_SHARE
  pubkeyCopy (hData + ShOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (hData + ShOff.owner) (AccountView.keyPtr owner)

/-- Op 1 `DepositSenior`. -/
def handleDepositSenior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 16) Err.invalidInstructionData
  let holder    ← AccountView.nextCursor cfg
  let depositor ← AccountView.nextCursor holder
  let srcTok    ← AccountView.nextCursor depositor
  let percProg  ← AccountView.nextCursor srcTok
  let dex       ← AccountView.nextCursor percProg
  let lpPfl     ← AccountView.nextCursor dex
  let mint      ← AccountView.nextCursor lpPfl
  let vaultPda  ← AccountView.nextCursor mint
  let tokProg   ← AccountView.nextCursor vaultPda
  let mkt       ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup holder; requireNonDup depositor; requireNonDup srcTok; requireNonDup percProg
  requireNonDup dex; requireNonDup lpPfl; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg
  requireNonDup mkt
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkCore percProg dex lpPfl cData
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) LErr.bindMismatch
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  -- RC27-3: closed to outside money unless the cfg allows it
  let allow ← loadU8 cData CfgOff.allowOutside
  let isJr ← pubkeyEq (AccountView.keyPtr depositor) (cData + CfgOff.juniorOwner)
  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed
  -- v5: outside money only into a cfg booked on the exit lane (a v2 / v3 cfg reads exitLane = 0: no new outside money behind a records gate)
  -- v6: EXIT_LANE_ON = false, so only the junior owner may deposit, also into a legacy cfg carrying exitLane = 1 (self-attack 4 SA1)
  SolanaM.require (isJr || (EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1)) LErr.noExitLane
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
  requirePriced lpData percProg mkt now true
  let v ← lpValue lpData
  let c ← getC cData
  let s ← getS cData
  SolanaM.require (depSolventU v c) LErr.impaired
  -- shares for the depositor / total
  let total ← if s == 0 then pure amount else mulDiv64 amount s c
  -- repin: a pure `let` (was `← if .. then pure (..) else pure total`; same value, no monadic join)
  let mine := if s == 0 then (if amount > DEAD_SHARES then amount - DEAD_SHARES else 0) else total
  SolanaM.require (depGenesisU s amount) LErr.genesis
  SolanaM.require (s == 0 || c != 0) LErr.bindMismatch
  SolanaM.require (mine > 0) LErr.zeroShares
  -- junior cover after the deposit: V' - C' = V - C must cover ceil(liveC' * floor) (v2: live claim, dead shares excluded)
  let c2 ← checkedAdd64 c amount
  let s2 ← checkedAdd64 s total
  let need ← floorNeed (← liveClaim c2 s2) (← loadU64 cData CfgOff.floorBps)
  SolanaM.require (depCoverU v c need) LErr.juniorCover
  -- Core Op 6 (the depositor's signature passes through), then read back
  let capBefore ← PortfolioHeader.get_capital lpData
  cpiDeposit percProg dex lpPfl depositor srcTok mint vaultPda tokProg amount
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter == capBefore + amount) LErr.ioMismatch
  storeU64 cData CfgOff.seniorClaim c2
  storeU64 cData CfgOff.shares s2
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
  let val ← mulDiv64 sh (minU64 v c) s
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

/-- v7 (PROD-027) pure guard: a creator-side withdrawal may go to the RC only when the RC cfg holds no open holder record
    (`rcLong = 0 ∧ rcShort = 0`) or the market is final (RESOLVED or TOMBSTONED). WINDDOWN is not final. Core a653dcf never writes status 3; the TOMBSTONED
    case is kept as a defensive branch, not a reachable release state (docs/ltv-spec.md section 1). -/
@[inline] def rcLockOk (rcLong rcShort : UInt64) (status : UInt8) : Bool :=
  (rcLong == 0 && rcShort == 0) || status == STATUS_RESOLVED || status == STATUS_TOMBSTONED

theorem rcLockOk_refuses (l s : UInt64) (st : UInt8) (h : l ≠ 0 ∨ s ≠ 0) (h2 : st ≠ STATUS_RESOLVED) (h3 : st ≠ STATUS_TOMBSTONED) :
    rcLockOk l s st = false := by
  unfold rcLockOk
  have e2 : (st == STATUS_RESOLVED) = false := by simpa using h2
  have e3 : (st == STATUS_TOMBSTONED) = false := by simpa using h3
  rw [e2, e3]
  rcases h with h | h
  · have : (l == 0) = false := by simpa using h
    simp [this]
  · have : (s == 0) = false := by simpa using h
    simp [this]

theorem rcLockOk_allows_flat (st : UInt8) : rcLockOk 0 0 st = true := by simp [rcLockOk]
theorem rcLockOk_allows_final_resolved (l s : UInt64) : rcLockOk l s STATUS_RESOLVED = true := by simp [rcLockOk]
theorem rcLockOk_allows_final_tombstoned (l s : UInt64) : rcLockOk l s STATUS_TOMBSTONED = true := by
  simp [rcLockOk, STATUS_TOMBSTONED, STATUS_RESOLVED]
theorem rcLockOk_refuses_winddown (l : UInt64) (h : l ≠ 0) : rcLockOk l 0 STATUS_WINDDOWN = false :=
  rcLockOk_refuses l 0 _ (Or.inl h) (by decide) (by decide)

/-- v7 (LOW-1, joint with RC v8d) pure model: the status the lock reads. A CLOSED bound market (`live = false`) is read as RESOLVED:
    final, so the lock is released; a live one is read as it is. -/
@[inline] def lockStatus (live : Bool) (st : UInt8) : UInt8 := if live then st else STATUS_RESOLVED

theorem lock_closed_released (l s : UInt64) (st : UInt8) : rcLockOk l s (lockStatus false st) = true := by
  simp [lockStatus, rcLockOk]
theorem lock_live_unchanged (l s : UInt64) (st : UInt8) : rcLockOk l s (lockStatus true st) = rcLockOk l s st := by
  simp [lockStatus]
theorem lock_live_refuses (l s : UInt64) (st : UInt8) (h : l ≠ 0 ∨ s ≠ 0) (h2 : st ≠ STATUS_RESOLVED) (h3 : st ≠ STATUS_TOMBSTONED) :
    rcLockOk l s (lockStatus true st) = false := by
  rw [lock_live_unchanged]; exact rcLockOk_refuses l s st h h2 h3

/-- v7 (LOW-1, joint with RC v8d): the status the lock reads (`lockStatus live st`). The account at the bound market key (`checkOut`
    binds the key) is LIVE when it is still the market the RC cfg bound: owned by Core (`percProg`, bound by `checkOut`), Market.size
    bytes, MAGIC_MARKET, market.dex == the RC cfg's dex and market.marketId == the RC cfg's marketId; then its status byte is
    returned. Otherwise the market is CLOSED (deleted by Core CloseAccount, a tombstone in the same transaction, or a different
    market re-created at the key) and RESOLVED is returned. Data is read only after owner and size passed; early returns as in the
    RC (`boundMktClosed`, same predicate). Why it cannot be closed for a live market: docs/ltv-spec.md section 1 "Closed market". -/
@[noinline] def boundMktStatus (percProg mkt : AccountView) (rData : Ptr) : SolanaM UInt8 := do
  if !(← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) then return lockStatus false 0
  if (← AccountView.dataLen mkt) != Market.size then return lockStatus false 0
  let mData := AccountView.dataPtr mkt
  if (← loadU32 mData 0) != MAGIC_MARKET then return lockStatus false 0
  if !(← pubkeyEq (mData + Market.dexOff) (rData + RC_DEX_OFF)) then return lockStatus false 0
  if (← Market.get_marketId mData) != (← loadU64 rData RC_MARKETID_OFF) then return lockStatus false 0
  return lockStatus true (← loadU8 mData Market.statusOff)

/-- v7 (PROD-027, council lean-ltv-r6 veto A2): the creator-side withdrawal lock. Called by both ops that send RC `LpWithdraw`
    (6 WithdrawJunior, 5 ExecRedeem: the only two `cpiRcWithdraw` callers; in a creator-only vault the senior shares are the creator's
    money too). The bound rcfg must be an RC v8 cfg (owner `rcProg`, at least 456 B, version byte 6: else 1129) and refuses with 1128
    while `rcLong + rcShort > 0` unless the bound market is RESOLVED or TOMBSTONED, or (LOW-1) CLOSED (`boundMktStatus`: read as
    RESOLVED, `lock_closed_released`). The market account is key-bound to the cfg by `checkOut`. -/
def requireRcRecordsClosed (rcProg rcfg percProg mkt : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) (AccountView.keyPtr rcProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) >= RC_HDR_MIN) Err.invalidAccountData
  let rData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU8 rData RC_VERSION_OFF) == RC_VERSION) LErr.rcVersion
  let l ← loadU64 rData RC_LONG_OFF
  let s ← loadU64 rData RC_SHORT_OFF
  let st ← boundMktStatus percProg mkt rData
  SolanaM.require (rcLockOk l s st) LErr.rcRecordsOpen

/-- Op 5 `ExecRedeem`: after the cooldown, pay `min(reqValue, ⌊sh·min(V',C)/S⌋)` from the LP through the RC, `V' = V` (fresh mark or
    flat LP) or `V - min(V, IM)` (stale mark, open LP; v5 R27). Through the RC's records gate (gate 0): v6 (PROD-017) no cfg can book
    exitLane = 1 (InitRoot / InitVault 1127) and `EXIT_LANE_ON = false` overrides a legacy cfg's byte, so the v5 exit-lane branch below
    is unreachable. Dormant v5 branch, NOT safe as written:
    a lane payout skips the records bound and can leave RC holders' closes refused by Core (council lean-ltv-r4 finding 2). -/
def handleExecRedeem (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && n <= 17) Err.invalidInstructionData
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
  -- v5 (RC-LTV-1): up to 2 RC-specific accounts after our own list, forwarded to LpWithdraw
  let x1 ← if n >= 16 then AccountView.nextCursor mkt else pure mkt
  let x2 ← if n >= 17 then AccountView.nextCursor x1 else pure mkt
  if n >= 16 then requireNonDup x1
  if n >= 17 then requireNonDup x2
  checkOut cfg ltvPda rcProg rcfg percProg dex lpPfl destTok mint tokProg mkt owner progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkHolder holder cfg owner progId
  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)
  let hData := AccountView.dataPtr holder
  let sh ← loadU64 hData ShOff.reqShares
  SolanaM.require (sh > 0) LErr.noRequest
  let now ← getSlot
  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown
  let lpData := AccountView.dataPtr lpPfl
  requirePriced lpData percProg mkt now false
  let isOpen := (← anyOpenLegLoop lpData 0 0) != 0 -- repin: was the Bool result of requirePriced (a pure re-read of the same legs)
  let v ← lpValue lpData
  -- v5 (r3 R27 + self-attack SA3): on a stale or non-ACTIVE mark with an open LP the exit lands only when the junior covers the
  -- LP's whole Core IM (`V - min(V, IM) ≥ min(V, C)`, theorem `stale_gate_exact`: the payout then equals the payout after any
  -- unbooked loss ≤ IM, and nothing moves to the junior). Otherwise the request waits (1126) for a fresh mark or a flat LP
  -- (anyone may StartWindDown a stale market and ClearDeadLeg the LP's leg there).
  let stale ← if isOpen then markStale mkt now else pure false
  let c ← getC cData
  let imNow ← PortfolioHeader.get_totalIm lpData
  SolanaM.require (!stale || staleValU v imNow >= minU64 v c) LErr.staleHold
  let s ← getS cData
  let nowVal ← mulDiv64 sh (minU64 v c) s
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
  -- v6: always gate 0: InitVault writes cfg.exitLane = 0 and EXIT_LANE_ON = false also for a cfg an older ELF wrote with 1 (PROD-017);
  -- the v5 lane branch is dormant until the joint LTV + RC v8 round
  let gate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS
  cpiRcWithdraw rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt x1 x2 (n - 15) pay gate
    (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.bump)
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter + pay == capBefore) LErr.ioMismatch
  log64 EVT_REDEEM sh pay claimRed v

/-- Op 6 `WithdrawJunior` (creator): `a ≤ V - min(V,C)`, junior stays `≥ ⌈C·floor⌉ + IM` and `≥ minJunior` (or zero); the RC's records
    gate applies (gate 0). v6 (PROD-017): always gate 0 (`EXIT_LANE_ON = false`; no new cfg can book exitLane = 1 either). The dormant v5 branch (lane once no live
    senior is left) is exactly the council lean-ltv-r4 veto A6 path (the creator strips the LP under RC holders) and must not be re-enabled
    without the joint LTV + RC v8 redesign. -/
def handleWithdrawJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && n <= 16 && ix.len >= 16) Err.invalidInstructionData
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
  let x1 ← if n >= 15 then AccountView.nextCursor mkt else pure mkt
  let x2 ← if n >= 16 then AccountView.nextCursor x1 else pure mkt
  if n >= 15 then requireNonDup x1
  if n >= 16 then requireNonDup x2
  checkOut cfg ltvPda rcProg rcfg percProg dex lpPfl destTok mint tokProg mkt jr progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner jr) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized
  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)
  let a ← loadU64 ix.ptr 8
  SolanaM.require (a > 0) LErr.badParams
  let now ← getSlot
  let lpData := AccountView.dataPtr lpPfl
  requirePriced lpData percProg mkt now true
  let v ← lpValue lpData
  let c ← getC cData
  let j := juniorValue v c
  -- v2: floor on the LIVE claim (veto B: no dead-share lock) + the LP's Core IM while it is open (r1 #8; 0 when flat)
  let live ← liveClaim c (← getS cData)
  let fl ← floorNeed live (← loadU64 cData CfgOff.floorBps)
  let need ← checkedAdd64 fl (← PortfolioHeader.get_totalIm lpData)
  SolanaM.require (jrCoverOk j a need) LErr.juniorCover
  let j2 := j - a
  SolanaM.require (jrResidualOk j2 (← loadU64 cData CfgOff.minJunior)) LErr.minJunior
  let net ← loadU64 cData CfgOff.juniorNet
  storeU64 cData CfgOff.juniorNet (if a < net then net - a else 0)
  storeU64 cData CfgOff.cumJuniorPaid (← checkedAdd64 (← loadU64 cData CfgOff.cumJuniorPaid) a)
  let capBefore ← PortfolioHeader.get_capital lpData
  -- v6: always gate 0 (EXIT_LANE_ON = false, PROD-017). Dormant v5 branch: lane once no live senior is left; council lean-ltv-r4
  -- veto A6 showed that this strips the LP under RC holders (their covered exits refused by Core 107 / 108), so it stays unreachable
  let jGate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS
  cpiRcWithdraw rcProg rcfg percProg dex lpPfl rcPda ltvPda destTok mint vaultPda tokProg mkt x1 x2 (n - 14) a jGate
    (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.bump)
  let capAfter ← PortfolioHeader.get_capital lpData
  SolanaM.require (capAfter + a == capBefore) LErr.ioMismatch
  log64 EVT_JR_WD a j2 v c

/-- Op 7 `InitRoot` (v2, r1 #5; v3, r2 #1): one-shot root pinning the canonical Core, RiskController and FeedRelay program ids and
    (v3) the oracle policy: the one guardian a relay may have and the (up to three) program ids that may own a relay's source
    account (Pyth receiver, Switchboard). Only this program's upgrade authority may write it, so every `LtvRoot` owned by this
    program id is authorised; InitVault requires one.
    Accounts (7): `0. root (W, S)` fresh 312 B owned by this program, `1. authority (S)`, `2. selfProg`, `3. programData`,
    `4. percProg`, `5. rcProg`, `6. feedRelayProg` (all three executable, distinct, not this program).
    Ix data (176 B): `[7, 0×7, oracleGuardian:32, dialAuth:32, feedOwner0:32, feedOwner1:32, feedOwner2:32, exitLane:u8, 0×7]`; guardian
    and `feedOwner0` nonzero (`dialAuth` zero = every vault's RC must have frozen dials); v5 `exitLane` ∈ {0, 1}: 1 = the authority
    declares that `rcProg` implements the RC-LTV-1 exit lane (docs/ltv-spec.md section 2); v6 (PROD-017): 1 is refused (1127), the creator-only beta
    has no exit lane. -/
def handleInitRoot (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 176) Err.invalidInstructionData
  let authority ← AccountView.nextCursor root
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let rcProg    ← AccountView.nextCursor percProg
  let relayProg ← AccountView.nextCursor rcProg
  requireNonDup root; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup rcProg; requireNonDup relayProg
  SolanaM.require (← AccountView.isSigner root) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr root) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen root) == RootOff.size) Err.invalidAccountData
  requireFunded root
  SolanaM.require ((← loadU32 (AccountView.dataPtr root) RootOff.magic) == 0) Err.accountAlreadyInitialized
  requireUpgradeAuthority selfProg progData authority progId
  SolanaM.require (← AccountView.isExecutable percProg) LErr.progMismatch
  SolanaM.require (← AccountView.isExecutable rcProg) LErr.progMismatch
  SolanaM.require (← AccountView.isExecutable relayProg) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr relayProg) progId)) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr rcProg) (AccountView.keyPtr percProg))) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr relayProg) (AccountView.keyPtr percProg))) LErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr relayProg) (AccountView.keyPtr rcProg))) LErr.progMismatch
  -- v3: oracle policy (guardian + source-owner allowlist), nonzero where required
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (ix.ptr + 8))) LErr.badParams
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (ix.ptr + 72))) LErr.badParams
  -- v5: the upgrade authority declares whether the pinned rcProg implements the RC-LTV-1 exit lane (0 / 1)
  let lane ← loadU8 ix.ptr 168
  SolanaM.require (lane <= 1) LErr.badParams
  -- v6 (council lean-ltv-r4 veto A6, PROD-017): the exit lane is off for the creator-only beta; the byte stays in the layout (always 0)
  SolanaM.require (lane == 0) LErr.laneOff
  let slot ← getSlot
  let rt := AccountView.dataPtr root
  zeroWords rt 0 (RootOff.size >>> 3)
  storeU8 rt RootOff.version 3
  storeU8 rt RootOff.exitLane lane
  pubkeyCopy (rt + RootOff.oracleGuardian) (ix.ptr + 8)
  pubkeyCopy (rt + RootOff.dialAuth)       (ix.ptr + 40)
  pubkeyCopy (rt + RootOff.feedOwner0)     (ix.ptr + 72)
  pubkeyCopy (rt + RootOff.feedOwner1)     (ix.ptr + 104)
  pubkeyCopy (rt + RootOff.feedOwner2)     (ix.ptr + 136)
  pubkeyCopy (rt + RootOff.percProg)      (AccountView.keyPtr percProg)
  pubkeyCopy (rt + RootOff.rcProg)        (AccountView.keyPtr rcProg)
  pubkeyCopy (rt + RootOff.feedRelayProg) (AccountView.keyPtr relayProg)
  pubkeyCopy (rt + RootOff.authority)     (AccountView.keyPtr authority)
  storeU64 rt RootOff.createdSlot slot
  storeU32 rt RootOff.magic MAGIC_ROOT -- last
  log64 EVT_ROOT slot 0 0 0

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
  else if op == 7 then handleInitRoot input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.LongTailVault
