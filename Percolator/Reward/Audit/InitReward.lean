import Percolator.Records
import Percolator.Reward.Audit.Records
import Percolator.Reward.Impl.Module
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords

/-!
# Reward Op 0 `InitReward`

Set up one reward: whoever holds the key of an unused config account binds it to a market of a core program, a quote
vault, a target token and its escrow, once. The config account is the reward. Anybody can set up a reward, for any
market.

WHAT IS FIXED FOR EVER: the core program, dex, market, both mints, the quote vault, the target escrow, the token
program, the length of an epoch, the smallest batch and the lowest rate. Nobody can change them. The rate moves at each
settlement, never below the lowest rate.
That they stay so is `RewardFixed` in `History.lean`; the sentences below speak of the setup alone.

WHAT IS BOUGHT AND BURNT: bidders pay in the target token, and what is bid is burned at settlement. They get quote
tokens: the fees of the market.

WHOM THE MARKET MUST PAY: the market must name as its reward recipient the reward's claim address, this program's
address for `["rewc", config]`. `InitReward` DOES NOT CHECK IT. A reward whose market names another address never
receives anything from it. No bidder's money is at risk by that, but the fees may be lost: they stay in Core for the
address that the market names, for good if nobody can sign for it, and Core does not close the market before they are
taken. To this reward such a market counts as gone: money that
somebody else sends to the vault is still sold, and less than the smallest batch goes to the first bid without a reserve
price (`StartEpoch`).

THE LOWEST RATE, chosen by whoever sets the reward up: below it the reward never sells its fees, except
a last pot smaller than the smallest batch once the market is over (`StartEpoch`). Too high and nobody
buys; too low and a lone bidder after quiet epochs pays almost nothing.

WHERE THE MONEY IS: the quote in the quote vault and the bids in the target escrow. Only the reward authority, this
program's address for `["rewm", config]`, can move them. The claim address is another one: it only asks Core to pay,
and no call to the core program carries the reward authority's signature.

Accounts, exactly ten: config (writable, signs), core program, dex, market, reward authority, quote mint, quote vault,
target mint, target escrow, token program (SPL Token). Data: `[0]`, then the epoch length, the smallest batch, the
starting rate and the lowest rate (8 bytes each).

THE RISK OF A BIDDER: WHICH core program the reward trusts is the choice of whoever sets it up. It is recorded, not
checked. It decides what the market pays and when the market is over; a last pot smaller than the smallest batch then goes to
the first bid without a reserve price. What is sold and what is owed is in `History.lean`. Read the recorded core program and market before you bid. Whoever issues the target token can print
more of it. If the quote mint has a freeze authority (only where the dex allows one), its issuer can freeze the vault,
and then nobody can claim.

WARNING TO WHOEVER CREATES A MARKET: a reward belongs to one market number. A market that is closed and created again
at the same address has a new number, and the old reward never claims from it. If the new market names the old claim
address, what it accrues for the reward stays in Core for ever. Set up a new reward instead: take a new config key,
create the market with that config's claim address as reward recipient, then call `InitReward`.

NOT COVERED: a setup that another program makes for you, and what the rest of the transaction does.
-/
namespace Percolator.Reward.Audit.InitReward
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Records Percolator.Reward.Handlers

svm_call Call accounts Setup entry dispatch opcode 0 records dex : Percolator.Rec.Dex, market : Percolator.Rec.Market

namespace Call
variable (d : Call)
def epochSlots : UInt64 := byteArrayReadU64 d.ix 1
def minBatch : UInt64 := byteArrayReadU64 d.ix 9
def rate : UInt64 := byteArrayReadU64 d.ix 17
def minRate : UInt64 := byteArrayReadU64 d.ix 25
/-- The seeds of the reward authority: `"rewm"` and the config's address. -/
def seeds : List UInt8 := u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes d.config.key
end Call

/-- The limits of the four numbers.
    Epoch length: at least 32 slots, so that a bid can land at all (several leaders); at most 216000, about a day, so
    that bids are not locked for long.
    Smallest batch: at least one quote atom; at most 2^62 / 10^6, so that the reserve bid that the next instruction
    derives from it and the rate stays below 2^62.
    Rates (target atoms per quote atom, times 10^6): the lowest rate is at least 1, and the starting rate is from the
    lowest rate to 10^12, the range that settlement keeps it in. -/
def LimitsOk (epochSlots minBatch rate minRate : UInt64) : Prop :=
  32 ≤ epochSlots ∧ epochSlots ≤ 216000 ∧ 1 ≤ minBatch ∧ minBatch ≤ 4611686018427 ∧
  1 ≤ minRate ∧ minRate ≤ rate ∧ rate ≤ 1000000000000

def decimals (a : ChainAcct) : UInt8 := byteArrayRead a.data 44

/-- The one condition that refuses Token-2022: the program of both mints and of both token accounts is SPL Token. -/
abbrev TokenProgramAllowed (program : Pubkey) : Prop := program = splTokenProgId

/-- An SPL Token mint: initialized, 82 bytes. -/
def IsMint (a : ChainAcct) : Prop := TokenProgramAllowed a.owner ∧ a.data.size = 82 ∧ byteArrayRead a.data 45 = 1

/-- The mint of wrapped SOL. -/
def wrappedSol : Pubkey := ⟨SPL_NATIVE_MINT_W0, SPL_NATIVE_MINT_W1, SPL_NATIVE_MINT_W2, SPL_NATIVE_MINT_W3⟩

/-- The one condition that refuses wrapped SOL as the token to buy: it cannot be burned. -/
def TargetAllowed (mint : Pubkey) : Prop := mint ≠ wrappedSol

/-- The mint has no freeze authority. -/
def NoFreeze (a : ChainAcct) : Prop := byteArrayReadU32 a.data 46 = 0

/-- An empty SPL Token account of `mint` that `owner` alone controls: no delegate, no close authority, not frozen, and
    not of wrapped SOL (what such an account says it holds can change without a signature). -/
def EmptyVault (a : ChainAcct) (mint owner : Pubkey) : Prop :=
  a.lamports ≠ 0 ∧ TokenProgramAllowed a.owner ∧ a.data.size = 165 ∧ a.splMint = mint ∧
  a.splOwner = owner ∧ a.splAmount = 0 ∧
  a.splDelegateOpt = 0 ∧ a.splState = 1 ∧ byteArrayReadU32 a.data 129 = 0 ∧ a.splIsNative = 0

/-- 1. A reward is set up once, by the config's own key: the config signs, is this program's, has the size of a config
    and was never used. -/
def SetUpOnce : Prop := ∀ d : Call, d.ok →
  d.config.signed ∧ d.config.writable ∧ d.config.old.owner = d.pid ∧ d.config.before.size = RewOff.size.toNat ∧
  rewMagic d.config.before = 0

/-- 2. The market is real for the recorded core program: dex and market are its records, the market uses this dex,
    and the dex quotes in the quote mint. The reward authority is this program's address for `["rewm", config]`.
    The market's admin does not sign, and does not need to: which reward a market pays is the recipient that the market
    itself names (`Collect`), so a stranger's config never gets this reward. -/
def MarketIsReal : Prop := ∀ d : Call, d.ok →
  d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧
  d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧
  d.market.before.dex = d.dex.key ∧ d.dex.before.quoteMint = d.quoteMint.key ∧
  AtCanonical d.seeds d.pid d.authority.key

/-- 3. Nothing is in the reward's two token accounts, and only the reward can move what will be: the quote vault and the
    target escrow are two different, empty SPL Token accounts of their mints, owned by the reward authority. Neither is
    of wrapped SOL, so no reward pays in SOL. The token program is SPL Token. -/
def VaultsAreEmpty : Prop := ∀ d : Call, d.ok →
  TokenProgramAllowed d.token.key ∧ d.quoteVault.key ≠ d.targetEscrow.key ∧
  EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
  EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key

/-- 4. The mints are real. Nobody can freeze the target token, and it is one that can be bought (`TargetAllowed`). The
    quote mint has a freeze authority only if the dex allows that. -/
def MintsAreUsable : Prop := ∀ d : Call, d.ok →
  IsMint d.quoteMint.old ∧ IsMint d.targetMint.old ∧ NoFreeze d.targetMint.old ∧
  TargetAllowed d.targetMint.key ∧
  (NoFreeze d.quoteMint.old ∨ d.dex.before.allowFreeze = 1)

/-- 5. The four numbers are within their limits. -/
def NumbersInRange : Prop := ∀ d : Call, d.ok → LimitsOk d.epochSlots d.minBatch d.rate d.minRate

/-- The config record: 368 bytes, in order. Nothing else is in it. -/
def record (bump quoteDecimals targetDecimals : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow
    token : Pubkey) (epochSlots minBatch rate marketId minRate : UInt64) :
    List UInt8 :=
  u32ToLeBytes MAGIC_REWARD ++ [bump, 0 /- free -/, quoteDecimals, targetDecimals] ++
  pubkeyToBytes core ++ pubkeyToBytes dex ++ pubkeyToBytes market ++ pubkeyToBytes quoteMint ++
  pubkeyToBytes quoteVault ++ pubkeyToBytes targetMint ++ pubkeyToBytes targetEscrow ++ pubkeyToBytes token ++
  pubkeyToBytes Pubkey.zero /- epoch: none yet -/ ++
  u64ToLeBytes epochSlots ++ u64ToLeBytes minBatch ++ u64ToLeBytes rate ++
  u64ToLeBytes 0 /- epoch number -/ ++ u64ToLeBytes 0 /- quote of the open epoch -/ ++
  u64ToLeBytes 0 /- free, always 0 -/ ++ u64ToLeBytes 0 /- claims not yet paid -/ ++
  u64ToLeBytes marketId ++ u64ToLeBytes minRate

/-- 6. The config holds exactly this record: what was checked, the four numbers, the canonical bump of the reward
    authority, and zero everywhere else. -/
def ConfigRecords : Prop := ∀ d : Call, d.ok → ∃ bump, CanonicalBump d.seeds d.pid d.authority.key bump ∧
  d.config.after.data.toList = record bump (decimals d.quoteMint.old) (decimals d.targetMint.old)
    d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key
    d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate

/-- 7. Nothing else changes: of the config only the data, not its length, owner or lamports, and no other account. No
    other program is called, so no tokens and no lamports move. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok →
  d.config.committed = { d.config.old with data := d.config.committed.data } ∧
  d.OnlyChanges [d.config.key] ∧ d.calls = []

/-- 8. A setup that works has exactly ten accounts, not fewer or more, and at least 33 bytes of data. -/
def NothingLeftOut : Prop := (∀ d : Call, d.ok → d.metas.length = 10 ∧ 33 ≤ d.ix.size) ∧ Call.ExactlyThisManyAccounts

/-- What a setup needs. NARROWER than what is accepted only in `usual`. -/
structure Ready (d : Call) : Prop where
  usual : d.metas.length = 10 ∧ d.Distinct ∧ 33 ≤ d.ix.size
  /-- Every account that is read has lamports, as every account on the chain does. -/
  funded : ∀ a ∈ [d.dex.old, d.market.old, d.quoteMint.old, d.quoteVault.old, d.targetMint.old,
    d.targetEscrow.old], a.lamports ≠ 0
  config : d.config.signed ∧ d.config.writable ∧ d.config.old.owner = d.pid ∧ d.config.old.lamports ≠ 0 ∧
    d.config.before.size = RewOff.size.toNat ∧ rewMagic d.config.before = 0
  dex : d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = Percolator.Rec.Dex.size.toNat ∧
    byteArrayReadU32 d.dex.old.data 0 = Percolator.Rec.Dex.marker ∧
    d.dex.before.quoteMint = d.quoteMint.key
  market : d.market.old.owner = d.core.key ∧ d.market.old.data.size = Percolator.Rec.Market.size.toNat ∧
    byteArrayReadU32 d.market.old.data 0 = Percolator.Rec.Market.marker ∧ d.market.before.dex = d.dex.key
  authority : AtCanonical d.seeds d.pid d.authority.key
  vaults : TokenProgramAllowed d.token.key ∧ EmptyVault d.quoteVault.old d.quoteMint.key d.authority.key ∧
    EmptyVault d.targetEscrow.old d.targetMint.key d.authority.key
  mints : IsMint d.quoteMint.old ∧ IsMint d.targetMint.old ∧ NoFreeze d.targetMint.old ∧
    TargetAllowed d.targetMint.key ∧
    (NoFreeze d.quoteMint.old ∨ d.dex.before.allowFreeze = 1)
  numbers : LimitsOk d.epochSlots d.minBatch d.rate d.minRate

/-- 9. A setup that is ready is never refused. -/
def SetUpWorks : Prop := ∀ d : Call, Ready d → d.ok

/-- One setup that works, and the same without the config's signature, which is refused. -/
def Shown (signed unsigned : Call) : Prop :=
  Ready signed ∧ signed.ok ∧ unsigned.c = signed.c ∧ unsigned.pid = signed.pid ∧ unsigned.metas = signed.metas ∧
  unsigned.ix = signed.ix ∧ signed.config.key ∉ unsigned.sg ∧ ¬ unsigned.ok

def Promises : Prop :=
  SetUpOnce ∧ MarketIsReal ∧ VaultsAreEmpty ∧ MintsAreUsable ∧ NumbersInRange ∧ ConfigRecords ∧
  NothingElseChanges ∧ NothingLeftOut ∧ SetUpWorks

def PromisesNV : Prop := ∃ s u : Call, Shown s u

end Percolator.Reward.Audit.InitReward
