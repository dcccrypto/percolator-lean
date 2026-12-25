import LeanSVM.Verify.PromiseHistory
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Program
import Percolator.OnlyItSigns

/-! # Read this first: what Core promises

The sentences written out as a `def` are proved in `Proofs`. Where a point is proved only in part, it says so.

Every market is paid for by its own capital. Its INSURANCE pays winners before the losers have paid, its BUFFER pays
what a loser cannot. Anybody may open a market; it is as good as the capital behind it.

1. CAPITAL, cross margin. Paid money (free money and all locks) is shared by all my positions.
   a) Book every result at the current prices. If my paid money then covers all my maintenance margins, nobody takes
      over or closes a position of mine, whatever each single market did.
      EXCEPTIONS: anybody can close (`ClearPosition`) a settled position that is worth no contract, or that is in a
      market which winds down, whatever covers it. In an active market also a settled one that is alone under its
      floor (free money, its lock and its own unpaid gain are less than three fifths of its margin), at a young price,
      unless that cuts a side too far. A gain of mine in another market prevents this last closing only once it is
      PAID. A refresh of my portfolio books it, and pays it if that market can pay it now. Booked and unpaid, it does
      not protect the position.
   b) Unpaid gains count too: if my paid money and my unpaid gains in active markets with a young price cover all
      margins, a position in an active market that is worth a contract can be taken over, or closed without a
      counterparty, only while my free money, its lock and its own unpaid gain cover less than three fifths of its
      margin. (Proved in part, see **1b** below.)
   c) A new position asks for the initial margins, nothing more: my paid money must cover them (`credit` is 0).
   d) If every position is in an active market and every trader's paid money covers that trader's losses, anybody
      can turn every gain into cash, over all markets together (`EveryGainBecomesCash`).
   A gain is paid at once, and then counts like any money, if the market is active and (fields of the market):
       totalPosPnl <= realizedPool + min(insurance, (insurance + insFronted) * maxFrontBps / 10000 - insFronted)
   Otherwise NOTHING of my gain is paid now; it stays booked for me (`PortfolioText.GainsPaidOrKept`). Until it is
   paid it does not count for opening (`credit` is 0) and never for a withdrawal.
2. ISOLATION. A market pays only out of its own money. When a loser cannot pay, its buffer pays; when that is empty,
   it winds down. A portfolio with no position in it is not touched.
3. PERMISSIONLESS. Anybody can create a market, whatever markets exist already (`CreateMarket.Works`: the call succeeds
   exactly when allowed, and what is allowed asks nothing about any other market or any admin's key).
4. SAFE POOLS. Price risk costs a market's capital, and so do two tricks of traders that we know of, see below. The
   buffer pays only the part of a loss that is larger than the position's unpaid gain and locked money, and a lock
   shrinks only by its own loss or with its units. A position under its floor needs no taker: if it is settled and the
   price is young, anybody can close it (`ClearPosition`), and nobody pays for the closing.
   THE TRICKS: (i) the closing is refused where it would cut a side too far. Then the position runs on, and if nobody
   takes it over, the buffer pays what free money, lock and own gain do not cover. One person who holds both sides can
   arrange that and is paid the buffer's money: at once where all others hold less than about a thousandth of a side,
   and in several rounds where they hold more, because each closing cuts a side further. (ii) Who is broke in a second
   market with an old price cannot be refreshed. The position here runs on until somebody starts the wind-down of that
   market, which anybody may. Figures: `docs/closing-under-the-floor.md`.
   Lent insurance is back once every position is settled, while the market is active (with one exception, 4b). With a
   keeper that refreshes and takes over everything at least every 3 price updates, the buffer pays nothing. (5 updates, if nobody holds an unpaid gain. An update moves price and funding together at most
   `maxMoveBps`, half of it in the slot after the last one.) Insurance is lent against the limit above only, whoever
   owes the money. It is lost only if the market winds down with debts beyond its buffer.
   WARNING: a market's losers may not be able to pay its winners in full. What a loser cannot pay from their own
   money, the buffer pays first, as far as it reaches. While the market is active, insurance may also be lent, up to
   the market's limit, so that winners are paid early: a gain is paid in full or not yet at all. When a market is
   resolved, every unpaid gain gets the same share of what is in the pool. The pool holds what losers and the buffer
   paid in and no winner has got yet, less what repaid the loan. Insurance that was not lent is not shared out.

A PORTFOLIO WITH A MATCHER: only its own matcher can trade for it, without its owner's signature. So 1a and 2a speak
of portfolios without a matcher. 2b and 4 hold for every portfolio.
NOT OURS: whether settings, fees and capital are enough for a real asset, including a price that runs away faster than
`maxMoveBps` lets the market follow.
LEAVING: a market's settings never change. Its insurance and buffer keys may take out what is not lent, at any time.
A trader reduces at the mark at any time if somebody takes the other side, or claims after the wind-down.

WHAT IS LEFT, and is not a bug:
* Cross margin covers FREE money only. A loss larger than my free money, that position's own lock and its own unpaid
  gain closes that position, even if other locks hold more. Those locks stay with their markets. So I keep the money
  locked in A, while B's buffer, or its other traders if the buffer is empty, bear the rest of my loss in B. This
  happens only while my paid money does not cover my margins (1a).
* For when a position can be taken or closed, the one difference to one account for everything is the three fifths
  floor of 1b, and that an unpaid gain elsewhere
  pays no loss: it can hold off a takeover, not the closing of a broke position. Both matter only while a gain is
  unpaid.
* So who trades in A and B and goes broke through B has less free money for A. A scam market can take all free money of
  those who trade in it, and that position's lock. It gets nothing of another lock while that other position is open and
  needs it (a refresh frees what is above the margin). A stranger can close the other position if it is under its floor
  (1a). Then its lock is free money, and a loss in B can take it. Older markets are paid from free money first.
* An unpaid gain in any active market with a young price (my own market too) holds off a takeover of my other positions
  until that position has less than three fifths of its margin. Traders of that other market carry this.
* The first time somebody else's closed position cuts my side of a market, my maintenance margin there can rise, by at
  most a millionth of a dollar per started 2 coins (2,000,000 contracts). Covered to the last unit, I am short at the
  next call.
* If a position that was closed without a counterparty held every contract of its side, and the market stays active,
  the other side is out too: its units are worth nothing, and the market takes no new position until every one of them
  is cleared. Anybody may clear them, after a refresh. Each clearing takes its units off, and a side on which nobody
  holds a position has none left.
* A market whose oracle stops blocks my new positions until someone starts its wind-down (its `maxStaleness`).
* At most 8 positions. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify

/-- So many successful calls of the program in one slot, each the only instruction of its transaction, and NOBODY signs
    any of them. (A transaction has a fee payer who signs for the fee; the program does not look at that signature
    here.) -/
inductive Unsigned (pid : Pubkey) : Chain → Nat → Chain → Prop where
  | done (c : Chain) : Unsigned pid c 0 c
  | step {op : UInt8} {n : Nat} {c' : Chain} (d : Attempt Percolator.Core.program op 0) (mine : d.pid = pid)
      (nobody : d.sg = []) (ok : d.ok) (rest : Unsigned pid d.after n c') : Unsigned pid d.c (n + 1) c'

end Percolator.Core.Audit.Exit

namespace Percolator.Core.Audit.Headline

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-- One instruction of Core that succeeded, in a sane DEX. Any accounts, signers and data, matchers included. -/
def Call (dep : Deployment) (dex : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (c' : Chain) :
    Prop :=
  dep.entrypoint = Percolator.Core.program ∧ Sane c dep.progId dex ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c'

/-- The DEX's vault can be paid from and into, and nobody but the program can take out of it: a token account of the
    DEX's mint that owns itself, with no allowance and no close authority, and not a wrapped SOL account. -/
def VaultUsable (c : Chain) (dex : Pubkey) : Prop :=
  let d := dexAt c dex
  let v := c.acctOrEmpty d.vaultPda
  v.isInitSplTokenV1 ∧ v.splMint = d.quoteMint ∧ v.splOwner = d.vaultPda ∧ v.splDelegateOpt = 0 ∧ v.splCloseAuthOpt
    = 0 ∧
  v.splIsNative = 0

/-- 0. In every history, whatever anybody does, every DEX is sane. Where no outsider can sign for its vault, the vault
    also stays usable and holds what the DEX owes. -/
def StaysSane : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached Percolator.Core.program dep c →
  DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Sane c dep.progId dex ∧ (OnlyItSigns dep vault → VaultUsable c dex ∧ VaultCovers c dep.progId dex vault)

/-! ## 1. Capital -/

def money (c : Chain) (p : Pubkey) : Nat :=
  (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
def sided (c : Chain) (p : Pubkey) : List Rec.Leg := (positions c p).filter (·.side ≠ SIDE_FLAT)
/-- No position in market `k` has lost more, since it was last settled, than one booking can take. -/
def LossesFit (c : Chain) (pid dex k : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ sided c p, l.market = k →
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)

/-- `Reached`, on a way where before every step every loss in market `k` still fits (`LossesFit`). -/
def ReachedWithLossesInFull (dep : Deployment) (dex k : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ dep.progId ≠ systemProgId ∧
  ∃ c₀ history, (∀ a, (c₀.acctOrEmpty a).owner ≠ dep.progId) ∧
    HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) c₀ history c

/-- A position's result at the current price, not yet booked. -/
def result (c : Chain) (l : Rec.Leg) : Int :=
  resultOf (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l
/-- The gain of a position with its result booked, or what is left of a loss after it (negative). -/
def booked (c : Chain) (l : Rec.Leg) : Int := l.posPnl.toNat + result c l
def worthNow (c : Chain) (p : Pubkey) : Int := money c p + ((positions c p).map (booked c)).sum
def marginNow (c : Chain) (p : Pubkey) : Nat := ((sided c p).map fun l => mm l (marketAt c l.market)).sum
def NoGainWaits (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, 0 < booked c l →
  let m := marketAt c l.market
  let owed := m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat
  CanPay { m with totalPosPnl := UInt64.ofNat owed }

/-- This position is settled, and alone it is under its floor: my free money, its lock and its own unpaid gain are less
    than three fifths of its margin. -/
def AloneUnderFloor (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop :=
  let m := marketAt c l.market
  l.entryK = index m l.side ∧ (portfolioAt c p).capital.toNat + l.lockedMm.toNat + l.posPnl.toNat < mm l m * 3 / 5

/-- **1a.** I have no matcher, I am covered at the current prices and no gain waits: a call that I did not sign keeps
    every live position, except one that is alone under its floor. Right after a refresh I have no such position: no gain
    waits here, so every gain is paid then, and money that covers all margins fills every lock. -/
def NobodyTakesWhatIsCovered : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  (portfolioAt c p).owner ∉ sg → (portfolioAt c p).matcherCtx = Pubkey.zero →
  NoGainWaits c p → (marginNow c p : Int) ≤ worthNow c p →
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    ¬ AloneUnderFloor c p l → ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-! **1a** is proved (`nobodyTakesWhatIsCovered` in `Proofs/CoveredRows.lean`). **1b** is proved
so far about the accounts of an up to date portfolio and the takeover's rule (`covered_by_gains_up_to_date` in
`Proofs/CrossMargin.lean`).

**1c.** What a trade asks of a trader over all markets, unpaid gains count nothing, is the sentence
`MoreNeedsAll` of the trade page (`Audit/Trade.lean`). -/

/-! ## 2. Isolation -/

def marketKeys (c : Chain) (p : Pubkey) : List Pubkey := (positions c p).map (·.market)

/-- **2a.** I have no matcher. Without my signature, a call that names no market of mine leaves my positions and takes
    no money. -/
def Untouched : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  (portfolioAt c p).owner ∉ sg → (portfolioAt c p).matcherCtx = Pubkey.zero →
  (∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k) →
  positions c' p = positions c p ∧ money c p ≤ money c' p

/-- **2b.** A market's money (pool, insurance, fees, buffer) falls only to pay somebody with a position in it, or at
    the request of its insurance, buffer or reward key. -/
def PaysOnlyItsOwn : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k →
  owedBy c' dep.progId dex k < owedBy c dep.progId dex k →
  (∃ m ∈ metas, PortfolioOf c dep.progId dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketAt c k).insuranceAuth ∈ sg ∨ (marketAt c k).bufferAuth ∈ sg ∨ (marketAt c k).rewardRecipient ∈ sg

/-! ## 4. Safe pools -/

/-- What a position has lost beyond the money that only it can use: its unpaid gain and its lock. -/
def shortBy (c : Chain) (l : Rec.Leg) : Nat := (-(booked c l)).toNat - l.lockedMm.toNat
def shortIn (c : Chain) (k p : Pubkey) : Nat := (((positions c p).filter (·.market = k)).map (shortBy c)).sum

/-- **4a.** A buffer falls only by its key, or by no more than the positions in the call have lost beyond their own
    money, each portfolio counted once. Free money and other positions can only make that smaller. The same bound
    holds in the call that resolves a market, if the buffer has a key. Once a market is resolved, such a buffer falls
    only by its key. A buffer without a key goes to the insurance or the rewards when a resolved market owes no gain
    any more. -/
def BufferPaysOnlyPriceRisk : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → (marketAt c k).bufferAuth ∉ sg →
  (((marketAt c' k).status = STATUS_RESOLVED → (marketAt c k).bufferAuth ≠ Pubkey.zero) →
    (marketAt c k).buffer.toNat - (marketAt c' k).buffer.toNat ≤
      ((metas.map (·.key)).eraseDups.map fun p => if PortfolioOf c dep.progId dex p then shortIn c k p else 0).sum) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).bufferAuth ≠ Pubkey.zero →
    (marketAt c k).buffer ≤ (marketAt c' k).buffer)

/-- **4b.** Lent insurance is back once every position of an active market is settled. Except in a market where one
    position once lost more than 18 trillion dollars (2^64 - 1 units) between two settlings; what is above that is
    dropped, see `resultOf`. -/
def LentInsuranceComesBack : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE →
  (∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
    l.entryK = index (marketAt c k) l.side) →
  (marketAt c k).insFronted = 0

/-- **4c.** A lock shrinks only by its position's own loss, or together with its units (a takeover's fee comes out of
    the units taken). -/
def LockStaysWithUnits : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat

/-- What an update `gap` slots after the last one may move: half of `maxMoveBps` in the very next slot. -/
def limit (m : Rec.Market) (gap : Nat) : Nat :=
  if gap = 1 ∧ 1 < m.maxMoveBps.toNat then m.maxMoveBps.toNat / 2 else m.maxMoveBps.toNat
/-- What these updates may take from a position, from price `p` to price `q`. Update `i` moves the price by at most
    `limits[i]` parts in 10000, and the position loses at most as much, price move and funding together. `loss` is
    the sum, per unit. -/
def Takes : List Nat → Nat → Nat → Nat → Prop
  | [], p, q, loss => q = p ∧ loss = 0
  | e :: es, p, q, loss => ∃ p' now rest, (p' - p) + (p - p') ≤ p * e / 10000 ∧ now ≤ p * e / 10000 ∧
      loss = now + rest ∧ Takes es p' q rest
/-- A position outlasts these updates: whatever the price and the funding do within them, the margin that it needed at
    the start pays what they take and the liquidation fee at the end, rounding included. -/
def Outlasts (m : Rec.Market) (limits : List Nat) : Prop := ∀ p q loss units fee : Nat, Takes limits p q loss →
  fee ≤ units * q / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 →
  units * loss / POS_SCALE.toNat + fee ≤
    (units * p + POS_SCALE.toNat - 1) / POS_SCALE.toNat * m.mmBps.toNat / 10000
/-- A market's margin covers `slots` slots without anybody acting: the first update in them may move the price fully,
    and then any updates come, each `gap` slots after the one before. -/
def Covers (m : Rec.Market) (slots : Nat) : Prop := ∀ gaps : List Nat, (∀ g ∈ gaps, 0 < g) → gaps.sum < slots →
  Outlasts m (m.maxMoveBps.toNat :: gaps.map (limit m))

/-- A margin covers `slots` slots and not one more: with one slot more there is a price path on which loss and fee
    exceed the margin. -/
def CoversExactly (m : Rec.Market) (slots : Nat) : Prop := Covers m slots ∧ ¬ Covers m (slots + 1)

/-- **4d.** How long a margin lasts. (a) Every market that Op 2 creates outlasts five full price moves (updates with a
    pause between them), and three fifths of its margin covers three moves. (b) A margin covers `slots` slots, with an
    update in every one of them, whenever `slots + 1` half moves, enlarged by the room itself, fit into the room for the
    price that the margin leaves after the fee. (c) With 10% margin and 0.5% fee, a move limit of 0.25 / 0.20 / 0.12 /
    0.08% covers 71 / 89 / 149 / 224 slots. These windows cannot be longer: with one slot more there is a price path
    on which loss and fee exceed the margin. Funding is in all of this: `Takes` counts it within the limit. -/
def MarginCoversMoves : Prop := ∀ (m : Rec.Market),
  (MarginRule m → Outlasts m (List.replicate 5 m.maxMoveBps.toNat) ∧
    5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ (50000 + 3 * m.mmBps.toNat) * 10000 ^ 2) ∧
  (∀ slots room : Nat, m.maxMoveBps.toNat ≠ 1 →
    (10000 + room) * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 →
    (slots + 1) * m.maxMoveBps.toNat * (10000 + room) ≤ room * 20000 → Covers m slots) ∧
  (m.mmBps = 1000 → m.liqFeeBps = 50 →
    (m.maxMoveBps = 25 → CoversExactly m 71) ∧ (m.maxMoveBps = 20 → CoversExactly m 89) ∧
    (m.maxMoveBps = 12 → CoversExactly m 149) ∧ (m.maxMoveBps = 8 → CoversExactly m 224))

/-- What a market's insurance is worth to those who put it in: what lies there, and what it has lent. LENT money has
    already gone to winners. It comes back when their losers pay. -/
def insurers (m : Rec.Market) : Nat := m.insurance.toNat + m.insFronted.toNat
/-- Without the insurance key, or in a market that has none: until a market is resolved, its insurance with what it has
    lent does not fall. Resolving writes off what is still lent, because the losers never paid it back. That is the risk
    an insurance LP is paid for. The insurance that lies there does not fall then either, nor later, if it has a key.
    Without a key it is nobody's, and goes to the rewards when the last gain of the resolved market is claimed. -/
def InsuranceStays (sg : List Pubkey) (m m' : Rec.Market) : Prop :=
  (m.insuranceAuth ≠ Pubkey.zero → m.insuranceAuth ∉ sg) →
  (m'.status ≠ STATUS_RESOLVED → insurers m ≤ insurers m') ∧
  (m'.status = STATUS_RESOLVED → m.insuranceAuth ≠ Pubkey.zero → m.insurance.toNat ≤ m'.insurance.toNat)

/-- **4e.** That holds in every call. So over every history without the key's signature, as long as the market is not
    resolved, lying and lent insurance together do not fall (`Proofs.Insurers.insuranceStays_ever`). A history with a
    resolving in it compares nothing: what was still lent is written off there. A market can only be closed with nothing
    in it. -/
def InsuranceFallsOnlyByItsKey : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → InsuranceStays sg (marketAt c k) (marketAt c' k)

/-- An update of the price of the market at `k`. -/
def UpdatesPrice (k : Pubkey) : TxEntry → Bool
  | .ours metas _ data _ => byteArrayRead data 0 = IxOp.updateOracle ∧ ∃ m ∈ metas, m.key = k
  | _ => false
/-- Between two settlings: the portfolio `p` of the DEX has a position with the market, side, units and settled index
    of `l`. -/
def Unsettled (c : Chain) (pid dex p : Pubkey) (l : Rec.Leg) : Prop := PortfolioOf c pid dex p ∧ ∃ l' ∈ sided c p,
  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis ∧ l'.entryK = l.entryK

/-- **4f.** A position that is settled at least once within 1229 price updates never loses more than 2^64 - 1 units
    between two settlings. So the exception in 4b needs a market where nobody refreshed a position for that long. The
    number is for the largest market: 100 billion dollars, moved by 15% in every update, always against the position.
    A price that makes the open contracts worth more is refused, so a rising price does not raise the loss per update.
    With a smaller `maxMoveBps` the number is larger in proportion. -/
def SettledInTimeLosesInFull : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (es : List TxEntry),
  dep.entrypoint = Percolator.Core.program → Reached Percolator.Core.program dep c → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side →
  HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) c es c' →
  (es.filter (UpdatesPrice l.market)).length ≤ 1229 →
  -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
    ((index (marketAt c' l.market) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)

/-- The paid money of `p` alone pays all losses of `p` at the current prices: no gain elsewhere is needed. -/
def PaysOwnLosses (c : Chain) (p : Pubkey) : Prop :=
  ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat

/-- **1d. Every gain becomes cash.** All positions are in active markets, and every trader's own paid money covers
    that trader's losses. Then at most two refreshes per trader, in one slot, which nobody has to sign, pay every gain
    in full. After them each trader's cash is all that the trader is worth, over all markets together: gains in one
    market have paid losses and margins in the others. The positions stay.
    Asked of every market where one of them has a position: what it owes its winners and all tokens in the vault
    together are at most 2^64 - 1. Close to 2^64-1 a market caps the gains it books; below that no gain is cut. -/
def EveryGainBecomesCash : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  (∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Exit.Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

end Percolator.Core.Audit.Headline
