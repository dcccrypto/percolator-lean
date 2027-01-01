import Percolator.Vault.Audit.Queue
import Percolator.Matchers.Audit.OracleAmmMatcher
import Percolator.Vault.Impl.VaultPause
import LeanSVM.Verify.Transaction

/-!
# Percolator.Vault.Audit.Pause

What pausing a vault (Op 7) does. A vault is paused while the shares waiting to be withdrawn cannot all be paid. Anyone
can pause it then. The slot of the pause is stored in the vault, and the vault's AMM is told to stop taking new
positions. No money moves. An AMM without a cooldown takes none from that slot on, also later in the same transaction;
it goes on reducing the vault's positions.

Not stated here: that pausing works whenever the vault is short.
-/
namespace Percolator.Vault.Audit.Pause

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Vault.Audit.Queue (word keyAt byteAt positionAt Record IsVault IsVaultPortfolio)
open Percolator.PercolatorVault.Queue (pauseEntry)
open Percolator.Matchers.Impl (readAmmCtx readPflLeg findPflLegIdx readQuoteQty runOracleAmm oracleAmmOk Live)

/-- One successful pause: any chain, program id, accounts, signers and data. `after` is the chain it left and `calls`
    the calls it made. Accounts: vault, portfolio, authority, matcher program, matcher context, then the markets of the
    open positions. -/
structure Pause where
  (c : Chain) (pid : Pubkey) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (after : Chain)
  (calls : List CpiCall)
  bounds : AgaveTxBounds c metas sg ix
  ran : RanCalling pauseEntry c metas sg ix pid after calls

/-- The key of the account at position `i`. -/
def Pause.key (p : Pause) (i : Nat) : Pubkey := (p.metas.getD i ⟨default, false⟩).key

abbrev Pause.vault (p : Pause) : Pubkey := p.key 0
abbrev Pause.portfolio (p : Pause) : Pubkey := p.key 1
abbrev Pause.authority (p : Pause) : Pubkey := p.key 2
abbrev Pause.amm (p : Pause) : Pubkey := p.key 3
abbrev Pause.ammContext (p : Pause) : Pubkey := p.key 4
/-- The keys passed after the five. -/
def Pause.passed (p : Pause) : List Pubkey := (p.metas.drop 5).map (·.key)

/-- The shares waiting, at what they are worth now, are more than the portfolio's free cash, or paying them would
    leave the margin in use above a fifth of what remains. -/
def Short (c : Chain) (vault portfolio : Pubkey) : Prop :=
  let cash := (word c portfolio PflOff.capital).toNat
  let value := cash + (word c portfolio PflOff.totalLockedMm).toNat
  let waiting := (word c vault PvOff.totalPendingShares).toNat * value / (word c vault PvOff.totalShares).toNat
  cash < waiting ∨ (value - waiting) / 5 < (word c portfolio PflOff.totalIm).toNat

/-- For every open position of the portfolio: its market is passed and is Core's, and `ok` holds of the market's
    status, of the market's index for the position's side now, and of the index the position was last booked at.
    A market books gains and losses by moving its index; a refresh books them into the position's portfolio. For longs
    and shorts alike, each on the index of its own side, an index above the booked one is a gain. -/
def EveryPosition (c : Chain) (core portfolio : Pubkey) (passed : List Pubkey)
    (ok : UInt8 → UInt64 → UInt64 → Prop) : Prop := ∀ i < 8,
  byteAt c portfolio (positionAt i LegOff.active) ≠ 0 → byteAt c portfolio (positionAt i LegOff.side) ≠ SIDE_FLAT →
  let market := keyAt c portfolio (positionAt i LegOff.market)
  let long := byteAt c portfolio (positionAt i LegOff.side) = SIDE_LONG
  market ∈ passed ∧ Record c core market Market.size MktOff.magic MAGIC_MARKET ∧ (c.acctOrEmpty market).lamports ≠ 0 ∧
  ok (byteAt c market MktOff.status) (word c market (if long then MktOff.kLong else MktOff.kShort))
    (word c portfolio (positionAt i LegOff.entryK))

/-- No market that is not resolved has booked a gain the portfolio has not. -/
def NoUnbookedGain (c : Chain) (core portfolio : Pubkey) (passed : List Pubkey) : Prop :=
  EveryPosition c core portfolio passed fun status now booked => status = STATUS_RESOLVED ∨ now ≤ booked

/-- The AMM of a liquidation vault never quotes, so there is nothing to tell it. -/
def NeverQuotes (c : Chain) (context : Pubkey) : Prop :=
  byteArrayRead (c.acctOrEmpty context).data AmmOff.paused.toNat = 1

/-- A pause names the vault's own AMM: the matcher program the vault was created with, and the context its portfolio
    is bound to. -/
def OnlyYourOwnAmm : Prop := ∀ p : Pause,
  p.amm = keyAt p.c p.vault PvOff.allowedMatcherProg ∧
  p.ammContext = keyAt p.c p.portfolio PflOff.matcherCtx ∧ (p.c.acctOrEmpty p.ammContext).owner = p.amm ∧
  keyAt p.c p.portfolio PflOff.owner = p.authority

/-- A vault is paused only if it is not paused already, somebody is waiting, it cannot pay everybody who is, and no
    gain is left unbooked that would let it. A loss that is not booked yet does not count: refresh the portfolio (anyone
    can, in the same transaction) and then pause. After a market is resolved it can no longer be refreshed, and an
    unbooked gain there does not count. -/
def OnlyWhenShort : Prop := ∀ p : Pause,
  IsVault p.c p.pid p.vault ∧
  IsVaultPortfolio p.c p.vault (keyAt p.c p.vault PvOff.percProg) p.portfolio ∧
  word p.c p.vault PvOff.ammExitEpoch = 0 ∧ word p.c p.vault PvOff.totalPendingShares ≠ 0 ∧
  Short p.c p.vault p.portfolio ∧
  NoUnbookedGain p.c (keyAt p.c p.vault PvOff.percProg) p.portfolio p.passed

/-- The vault remembers the slot of the pause. 0 means "not paused", so there is no pause in slot 0. -/
def RecordsTheSlot : Prop := ∀ p : Pause,
  p.c.slot ≠ 0 ∧ word p.after p.vault PvOff.ammExitEpoch = p.c.slot

/-- The only call is the one that tells the AMM to stop (its operation 3), signed by the vault's authority. -/
def StopsTheAmm : Prop := ∀ p : Pause,
  (NeverQuotes p.c p.ammContext → p.calls = []) ∧
  (¬ NeverQuotes p.c p.ammContext → ∃ made, p.calls = [made] ∧
    made.Is p.amm [(p.ammContext, true, false), (p.portfolio, false, false), (p.authority, false, true)] [3])

/-! ### What the call does in the AMM -/

/-- An AMM context is shut at a slot: its exit has been asked and the cooldown is over. -/
def Shut (context : ByteArray) (slot : UInt64) : Prop :=
  (readAmmCtx context).exitRequestSlot ≠ 0 ∧ (readAmmCtx context).exitUnlockSlot ≤ slot

/-- The fill only reduces the position the vault's portfolio has in market `market`: the vault is on the other side of
    the taker's trade. -/
def Reduces (portfolio : ByteArray) (market : UInt64) (mode takerIsLong : UInt8) : Prop :=
  let i := findPflLegIdx portfolio market
  let side := if i < MAX_LEGS.toNat then (readPflLeg portfolio i).side else SIDE_FLAT
  let held := if i < MAX_LEGS.toNat then (readPflLeg portfolio i).rawBasis else 0
  let buys := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  (buys && side == SIDE_LONG && held > 0) || (!buys && side == SIDE_SHORT && held > 0)

/-- The pause's call, run by the AMM in the slot of the pause, shuts an AMM that has no cooldown, from that slot on. -/
def ShutsAtOnce : Prop := ∀ p : Pause, ¬ NeverQuotes p.c p.ammContext →
  (readAmmCtx (p.c.acctOrEmpty p.ammContext).data).cooldownSlots = 0 →
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
  AgaveTxBounds c ms sg ix → Live c ms → 0 < ix.size → byteArrayRead ix 0 = 3 →
  (ms.getD 0 ⟨default, false⟩).key = p.ammContext → c.slot = p.c.slot →
  c.acctOrEmpty p.ammContext = p.c.acctOrEmpty p.ammContext → oracleAmmOk c pid ms sg ix = true →
  ∃ context, (runOracleAmm c pid ms sg ix).accts p.ammContext = some context ∧
    ∀ later, p.c.slot ≤ later → Shut context.data later

/-- The units of the position the portfolio has in market `market`, 0 if it has none. They are the contracts held,
    unless a liquidation has cut the market: then the contracts held are fewer. -/
def Units (portfolio : ByteArray) (market : UInt64) : UInt64 :=
  let i := findPflLegIdx portfolio market
  if i < MAX_LEGS.toNat then (readPflLeg portfolio i).rawBasis else 0

/-- After a pause the AMM takes no new positions, whether it was told to stop or never quotes: every quote such an AMM
    accepts, on any chain, reduces the vault's position, by at most its units. On a cut market, and on one whose
    price is stale or that winds down (bits 2 and 1 of byte 34 of the request, which Core sets), it quotes only a plain
    close (mode 1). That Core closes no more than the contracts held is
    read in Core's code, not proved. The AMM never changes the byte of `NeverQuotes` after it created the context. -/
def ShutOnlyReduces : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
  AgaveTxBounds c ms sg ix → Live c ms → 0 < ix.size → byteArrayRead ix 0 = 2 → oracleAmmOk c pid ms sg ix = true →
  let context := (ms.getD 0 ⟨default, false⟩).key
  let portfolio := (c.acctOrEmpty (ms.getD 2 ⟨default, false⟩).key).data
  Shut (c.acctOrEmpty context).data c.slot ∨ NeverQuotes c context →
  Reduces portfolio (byteArrayReadU64 ix 40) (byteArrayRead ix 32) (byteArrayRead ix 33) ∧
  readQuoteQty ((runOracleAmm c pid ms sg ix).acctOrEmpty context).data 0 ≤ Units portfolio (byteArrayReadU64 ix 40) ∧
  (byteArrayRead ix 34 &&& 3 ≠ 0 → byteArrayRead ix 32 = 1)

/-- Nothing else changes: in the vault only the word of the pause, and no other account except the AMM's context,
    which the AMM is given to write. -/
def NothingElseChanges : Prop := ∀ p : Pause,
  (∀ k, k ≠ p.vault → k ≠ p.ammContext → p.after.acctOrEmpty k = p.c.acctOrEmpty k) ∧
  (NeverQuotes p.c p.ammContext → ∀ k, k ≠ p.vault → p.after.acctOrEmpty k = p.c.acctOrEmpty k) ∧
  (∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat → off.toNat + 8 ≤ PvOff.ammExitEpoch.toNat ∨
      PvOff.ammExitEpoch.toNat + 8 ≤ off.toNat →
    word p.after p.vault off = word p.c p.vault off) ∧
  (p.after.acctOrEmpty p.vault).lamports = (p.c.acctOrEmpty p.vault).lamports ∧
  (p.after.acctOrEmpty p.vault).owner = (p.c.acctOrEmpty p.vault).owner

end Percolator.Vault.Audit.Pause
