/-
  Percolator.Verify.PromiseCoreWorld
  High-level, human-auditable model of the Core program: one ledger state (`CoreWorld`), one broad
  action per opcode family (`CoreAction`), and the step relation `CoreStep`. What the model keeps:
  * Amounts are `Nat` quote units. `vaultBalance` is the vault token balance. The five liability buckets
    mirror `Dex.totalCapital / totalInsurance / totalBuffer / totalResidual / totalRewards`.
  * A portfolio is keyed by its owner and its legs are a finite list, so "flat" is literally `legs = []`.
  * Prices, funding indices and PnL formulas are NOT modelled. Every leg re-mark is the nondeterministic
    `SettleOk`: value moves only between that portfolio's cash and the pools, never directly between
    two users. One compiled transaction may correspond to several steps (multi-market trades, takeovers).
  * Promises proved on top of this file are about THIS model (see the bridge in `PromiseCoreFlatExit`).
-/
import Percolator.Verify.AbstractWorld

namespace Percolator.Verify.PromiseCoreWorld

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractWorld

/-! ## 1. State -/
/-- Immutable per-market risk rules (set once by `initMarket`). -/
structure Rules where
  (tradeFeeBps imBps mmBps maxMoveBps fundingCapBps maxStaleness : Nat)
/-- Immutable per-market authorities (set once by `initMarket`). -/
structure Auth where
  (oracleAuth insuranceAuth bufferAuth rewardRecipient : Pubkey)

/-- Market lifecycle only moves forward: active (rank 0), wind-down (1), resolved (2). -/
inductive Status where
  | active | windDown | resolved
def Status.rank : Status → Nat
  | .active => 0
  | .windDown => 1
  | .resolved => 2

structure CoreMarket where
  rules : Rules
  auth : Auth
  status : Status
  (price lastOracleSlot : Nat)
  funding : Int

/-- One open position slot of a portfolio on one market. -/
structure CoreLeg where
  market : Pubkey
  (size equity : Int)
  (lockedMm imReq mmReq : Nat)

structure Portfolio where
  cash : Nat
  legs : List CoreLeg
  delegatedMatcher : Option Pubkey

def Portfolio.openPositions (p : Portfolio) : Nat := p.legs.length
def Portfolio.lockedMm (p : Portfolio) : Nat := (p.legs.map CoreLeg.lockedMm).sum
def Portfolio.imReq (p : Portfolio) : Nat := (p.legs.map CoreLeg.imReq).sum
/-- Maintenance margin locked in this portfolio's leg(s) on market `m`. -/
def Portfolio.lockedMmOn (p : Portfolio) (m : Pubkey) : Nat :=
  ((p.legs.filter fun l => l.market = m).map CoreLeg.lockedMm).sum
def Portfolio.HasLeg (p : Portfolio) (m : Pubkey) : Prop := ∃ l, l ∈ p.legs ∧ l.market = m
def Portfolio.MarginOk (p : Portfolio) : Prop := p.imReq ≤ p.cash + p.lockedMm
/-- A flat portfolio: no open positions, no locked margin, no delegated matcher. -/
def Portfolio.Flat (p : Portfolio) : Prop :=
  p.openPositions = 0 ∧ p.lockedMm = 0 ∧ p.delegatedMatcher = none

structure CoreWorld where
  slot : Nat
  dexInit : Bool
  markets : Pubkey → Option CoreMarket
  users : List Pubkey
  pfl : Pubkey → Portfolio
  (vaultBalance insurancePool bankruptcyBuffer payoutPot feePool : Nat)
  paidOut : Pubkey → Nat

def put {α : Type} (f : Pubkey → α) (k : Pubkey) (v : α) : Pubkey → α := fun x => if x = k then v else f x

def CoreWorld.totalUserCash (w : CoreWorld) : Nat := (w.users.map fun u => (w.pfl u).cash).sum
def CoreWorld.pooled (w : CoreWorld) : Nat := w.insurancePool + w.bankruptcyBuffer + w.payoutPot + w.feePool
/-- The market oracle was updated within its staleness window. -/
def CoreWorld.Fresh (w : CoreWorld) (mk : CoreMarket) : Prop := w.slot ≤ mk.lastOracleSlot + mk.rules.maxStaleness
/-- Tokens leave the vault to `to` (the cumulative `paidOut` ledger records the recipient). -/
def CoreWorld.pay (w : CoreWorld) (to : Pubkey) (amt : Nat) : CoreWorld :=
  { w with vaultBalance := w.vaultBalance - amt, paidOut := put w.paidOut to (w.paidOut to + amt) }

/-! ## 2. Invariants -/
/-- Five-bucket conservation: the vault backs user cash plus the four protocol pools. -/
def FiveBucketConserved (w : CoreWorld) : Prop :=
  w.vaultBalance ≥ w.totalUserCash + w.insurancePool + w.bankruptcyBuffer + w.payoutPot + w.feePool

structure CoreInv (w : CoreWorld) : Prop where
  usersNodup : w.users.Nodup
  conserved : FiveBucketConserved w

/-- Every market present in `w` keeps its fee, margin, oracle speed-limit and funding-cap rules in `w'`. -/
def RulesFrozen (w w' : CoreWorld) : Prop :=
  ∀ m mk, w.markets m = some mk → ∃ mk', w'.markets m = some mk' ∧ mk'.rules = mk.rules

/-- The DEX stays initialized and every market keeps its four authority keys. -/
def AuthoritiesFrozen (w w' : CoreWorld) : Prop :=
  (w.dexInit = true → w'.dexInit = true) ∧
  ∀ m mk, w.markets m = some mk → ∃ mk', w'.markets m = some mk' ∧ mk'.auth = mk.auth

/-! ## 3. Leg settlement (shared by trade, refresh, liquidation, dead-leg and resolved claims) -/
/-- Result of re-marking one portfolio on one market: its new portfolio, the market status,
    and the new split of the four pools. -/
structure Outcome where
  pfl : Portfolio
  status : Status
  (insurancePool bankruptcyBuffer payoutPot feePool : Nat)

/-- Legality of an outcome for portfolio `u` on market `m` with `out` tokens leaving the vault. -/
structure SettleOk (w : CoreWorld) (u m : Pubkey) (mk : CoreMarket) (o : Outcome) (out : Nat) : Prop where
  registered : u ∈ w.users
  market : w.markets m = some mk
  statusForward : mk.status.rank ≤ o.status.rank
  matcherKept : o.pfl.delegatedMatcher = (w.pfl u).delegatedMatcher
  otherLegsKept : ∀ m', m' ≠ m →
    (o.pfl.legs.filter fun l => l.market = m') = ((w.pfl u).legs.filter fun l => l.market = m')
  valueConserved : o.pfl.cash + o.insurancePool + o.bankruptcyBuffer + o.payoutPot + o.feePool + out =
    (w.pfl u).cash + w.pooled
  funded : out ≤ w.vaultBalance

/-- Apply an outcome: only `u`'s portfolio, market `m`'s status and the pools change. -/
def CoreWorld.settle (w : CoreWorld) (u m : Pubkey) (mk : CoreMarket) (o : Outcome) (out : Nat) (to : Pubkey) :=
  { w.pay to out with
    pfl := put w.pfl u o.pfl, markets := put w.markets m (some { mk with status := o.status }),
    insurancePool := o.insurancePool, bankruptcyBuffer := o.bankruptcyBuffer,
    payoutPot := o.payoutPot, feePool := o.feePool }

/-! ## 4. Broad actions and the step relation -/
/-- One broad action per Core opcode family. The first `Pubkey` of each action is its signer,
    except `trade` (taker signs, maker signs iff `makerSigned`) and `externalNoise` (no Core signer). -/
inductive CoreAction where
  | initDex (s : Pubkey) | initPortfolio (u : Pubkey)
  | initMarket (s m : Pubkey) (rules : Rules) (auth : Auth) (price : Nat)
  | deposit (s u : Pubkey) (amt : Nat) | withdraw (s u : Pubkey) (amt : Nat)
  | trade (taker maker m : Pubkey) (makerSigned : Bool)
  | updateOracle (s m : Pubkey) (price : Nat) (funding : Int)
  | liquidate (keeper target m : Pubkey) (payout : Nat)
  | startWindDown (s m : Pubkey) | resolveMarket (s m : Pubkey)
  | refreshLeg (s u m : Pubkey) | clearDeadLeg (s u m : Pubkey) | claimResolved (s u m : Pubkey)
  | insuranceDeposit (s : Pubkey) (amt : Nat) | bufferDeposit (s : Pubkey) (amt : Nat)
  | insuranceWithdraw (s m : Pubkey) (amt : Nat) | bufferWithdraw (s m : Pubkey) (amt : Nat)
  | rewardClaim (s m : Pubkey) (amt : Nat)
  | closePortfolio (s u : Pubkey) | setDelegate (s u : Pubkey) (matcher : Option Pubkey)
  | externalNoise (slots donation : Nat)

def CoreAction.signers : CoreAction → List Pubkey
  | .initDex s | .initMarket s _ _ _ _ | .initPortfolio s | .deposit s _ _ | .withdraw s _ _ => [s]
  | .trade taker maker _ makerSigned => if makerSigned then [taker, maker] else [taker]
  | .updateOracle s _ _ _ | .liquidate s _ _ _ | .startWindDown s _ | .refreshLeg s _ _ => [s]
  | .clearDeadLeg s _ _ | .resolveMarket s _ | .claimResolved s _ _ | .insuranceDeposit s _ => [s]
  | .insuranceWithdraw s _ _ | .bufferDeposit s _ | .bufferWithdraw s _ _ | .rewardClaim s _ _ => [s]
  | .closePortfolio s _ | .setDelegate s _ _ => [s]
  | .externalNoise _ _ => []
/-- The five actions allowed to move tokens out of the vault. -/
def CoreAction.isOutflow : CoreAction → Bool
  | .withdraw .. | .insuranceWithdraw .. | .liquidate .. | .rewardClaim .. | .bufferWithdraw .. => true
  | _ => false

inductive CoreStep : CoreAction → CoreWorld → CoreWorld → Prop where
  | initDex {w} (s) (hNew : w.dexInit = false) : CoreStep (.initDex s) w { w with dexInit := true }
  | initMarket {w} (s m rules auth price) (hDex : w.dexInit = true) (hNew : w.markets m = none) :
      CoreStep (.initMarket s m rules auth price) w
        { w with markets := put w.markets m (some ⟨rules, auth, .active, price, w.slot, 0⟩) }
  | initPortfolio {w} (u) (hDex : w.dexInit = true) (hNew : u ∉ w.users) :
      CoreStep (.initPortfolio u) w { w with users := u :: w.users, pfl := put w.pfl u ⟨0, [], none⟩ }
  | deposit {w} (s u amt) (hReg : u ∈ w.users) (hPos : 0 < amt) :
      CoreStep (.deposit s u amt) w { w with
        vaultBalance := w.vaultBalance + amt, pfl := put w.pfl u { w.pfl u with cash := (w.pfl u).cash + amt } }
  /-- Owner-signed exit. Oracle freshness is demanded only for the markets of OPEN legs. -/
  | withdraw {w} (s u amt) (hOwner : s = u) (hReg : u ∈ w.users) (hPos : 0 < amt)
      (hCash : amt ≤ (w.pfl u).cash) (hVault : amt ≤ w.vaultBalance)
      (hMargin : (w.pfl u).imReq ≤ (w.pfl u).cash - amt + (w.pfl u).lockedMm)
      (hFresh : ∀ l, l ∈ (w.pfl u).legs → ∃ mk, w.markets l.market = some mk ∧ w.Fresh mk) :
      CoreStep (.withdraw s u amt) w
        { w.pay u amt with pfl := put w.pfl u { w.pfl u with cash := (w.pfl u).cash - amt } }
  /-- Open, increase, reduce or close. Fees and PnL flow through the pools. The maker must sign
      or have opted in by delegating a matcher. Both sides end margin-safe. -/
  | trade {w} (taker maker m makerSigned) (mk : CoreMarket) (o₁ o₂ : Outcome)
      (hAuth : makerSigned = true ∨ (w.pfl maker).delegatedMatcher ≠ none) (hNe : taker ≠ maker)
      (hActive : mk.status.rank = 0) (hFresh : w.Fresh mk)
      (hTaker : SettleOk w taker m mk o₁ 0)
      (hMaker : SettleOk (w.settle taker m mk o₁ 0 taker) maker m { mk with status := o₁.status } o₂ 0)
      (hMargin : o₁.pfl.MarginOk ∧ o₂.pfl.MarginOk) :
      CoreStep (.trade taker maker m makerSigned) w
        ((w.settle taker m mk o₁ 0 taker).settle maker m { mk with status := o₁.status } o₂ 0 maker)
  /-- Oracle-authority price update, clamped to the per-update speed limit and funding cap. -/
  | updateOracle {w} (s m price funding) (mk : CoreMarket) (hMkt : w.markets m = some mk)
      (hAuth : s = mk.auth.oracleAuth)
      (hUp : price * 10000 ≤ mk.price * (10000 + mk.rules.maxMoveBps))
      (hDown : mk.price * 10000 ≤ price * 10000 + mk.price * mk.rules.maxMoveBps)
      (hFunding : funding.natAbs ≤ mk.rules.fundingCapBps) :
      CoreStep (.updateOracle s m price funding) w { w with
        markets := put w.markets m (some { mk with price := price, funding := funding, lastOracleSlot := w.slot }) }
  /-- Permissionless, but only against an unhealthy leg on a live, fresh market. The keeper fee
      `payout` leaves the vault. Bad debt is absorbed by re-splitting the pools (waterfall / ADL). -/
  | liquidate {w} (keeper target m payout) (mk : CoreMarket) (o : Outcome)
      (hActive : mk.status.rank = 0) (hFresh : w.Fresh mk)
      (hUnhealthy : ∃ l, l ∈ (w.pfl target).legs ∧ l.market = m ∧ l.equity < l.mmReq)
      (hSettle : SettleOk w target m mk o payout) :
      CoreStep (.liquidate keeper target m payout) w (w.settle target m mk o payout keeper)
  | startWindDown {w} (s m) (mk : CoreMarket) (hMkt : w.markets m = some mk) (hActive : mk.status.rank = 0)
      (hStale : ¬ w.Fresh mk) :
      CoreStep (.startWindDown s m) w { w with markets := put w.markets m (some { mk with status := .windDown }) }
  /-- Permissionless on an existing leg. Owner-signed, it also covers a liquidator's takeover leg. -/
  | refreshLeg {w} (s u m) (mk : CoreMarket) (o : Outcome) (hLeg : (w.pfl u).HasLeg m ∨ s = u)
      (hSettle : SettleOk w u m mk o 0) : CoreStep (.refreshLeg s u m) w (w.settle u m mk o 0 u)
  | clearDeadLeg {w} (s u m) (mk : CoreMarket) (o : Outcome) (hLeg : (w.pfl u).HasLeg m)
      (hSettle : SettleOk w u m mk o 0) : CoreStep (.clearDeadLeg s u m) w (w.settle u m mk o 0 u)
  | resolveMarket {w} (s m) (mk : CoreMarket) (hMkt : w.markets m = some mk) (hWind : mk.status.rank = 1) :
      CoreStep (.resolveMarket s m) w { w with markets := put w.markets m (some { mk with status := .resolved }) }
  | claimResolved {w} (s u m) (mk : CoreMarket) (o : Outcome) (hResolved : mk.status.rank = 2)
      (hLeg : (w.pfl u).HasLeg m) (hSettle : SettleOk w u m mk o 0) :
      CoreStep (.claimResolved s u m) w (w.settle u m mk o 0 u)
  | insuranceDeposit {w} (s amt) (hPos : 0 < amt) : CoreStep (.insuranceDeposit s amt) w
      { w with vaultBalance := w.vaultBalance + amt, insurancePool := w.insurancePool + amt }
  | insuranceWithdraw {w} (s m amt) (mk : CoreMarket) (hMkt : w.markets m = some mk)
      (hAuth : s = mk.auth.insuranceAuth) (hPool : amt ≤ w.insurancePool) (hVault : amt ≤ w.vaultBalance) :
      CoreStep (.insuranceWithdraw s m amt) w { w.pay s amt with insurancePool := w.insurancePool - amt }
  | bufferDeposit {w} (s amt) (hPos : 0 < amt) : CoreStep (.bufferDeposit s amt) w
      { w with vaultBalance := w.vaultBalance + amt, bankruptcyBuffer := w.bankruptcyBuffer + amt }
  | bufferWithdraw {w} (s m amt) (mk : CoreMarket) (hMkt : w.markets m = some mk)
      (hAuth : s = mk.auth.bufferAuth) (hPool : amt ≤ w.bankruptcyBuffer) (hVault : amt ≤ w.vaultBalance) :
      CoreStep (.bufferWithdraw s m amt) w { w.pay s amt with bankruptcyBuffer := w.bankruptcyBuffer - amt }
  | rewardClaim {w} (s m amt) (mk : CoreMarket) (hMkt : w.markets m = some mk)
      (hAuth : s = mk.auth.rewardRecipient) (hPool : amt ≤ w.feePool) (hVault : amt ≤ w.vaultBalance) :
      CoreStep (.rewardClaim s m amt) w { w.pay s amt with feePool := w.feePool - amt }
  | closePortfolio {w} (s u) (hOwner : s = u) (hReg : u ∈ w.users) (hEmpty : (w.pfl u).cash = 0)
      (hNoLegs : (w.pfl u).openPositions = 0) : CoreStep (.closePortfolio s u) w { w with users := w.users.erase u }
  | setDelegate {w} (s u matcher) (hOwner : s = u) (hReg : u ∈ w.users) :
      CoreStep (.setDelegate s u matcher) w
        { w with pfl := put w.pfl u { w.pfl u with delegatedMatcher := matcher } }
  /-- Any non-Core transaction: time passes (oracles may go stale) and anyone may donate to the vault. -/
  | externalNoise {w} (slots donation) : CoreStep (.externalNoise slots donation) w
      { w with slot := w.slot + slots, vaultBalance := w.vaultBalance + donation }

/-- Arbitrary multi-transaction history of broad actions. -/
abbrev CoreTrace : CoreWorld → CoreWorld → Prop := AbstractTrace fun w w' => ∃ a, CoreStep a w w'

/-- Explicit initial state: nothing initialized, every balance zero. -/
def GenesisCoreWorld : CoreWorld :=
  { slot := 0, dexInit := false, markets := fun _ => none, users := [], pfl := fun _ => ⟨0, [], none⟩,
    vaultBalance := 0, insurancePool := 0, bankruptcyBuffer := 0, payoutPot := 0, feePool := 0,
    paidOut := fun _ => 0 }

/-! ## 5. Non-vacuity: genesis satisfies the invariant and runs a real deposit, trade, withdraw history -/
theorem genesis_inv : CoreInv GenesisCoreWorld := ⟨List.nodup_nil, Nat.le_refl 0⟩
private def alice : Pubkey := ⟨1, 0, 0, 0⟩
private def bob : Pubkey := ⟨2, 0, 0, 0⟩
private def mkt : Pubkey := ⟨3, 0, 0, 0⟩
private def longLeg : CoreLeg := ⟨mkt, 5, 10, 10, 20, 10⟩
private def shortLeg : CoreLeg := ⟨mkt, -5, 10, 10, 20, 10⟩
private theorem legs_off_market (l : CoreLeg) {m' : Pubkey} (h : m' ≠ l.market) :
    ([l].filter fun x => x.market = m') = ([] : List CoreLeg).filter fun x => x.market = m' := by
  simp [List.filter, Ne.symm h]

/-- Init, two deposits of 100, a co-signed trade paying a 1-unit fee, then Alice withdraws 60
    while her leg stays open and margin-safe. -/
theorem genesis_deposit_trade_withdraw : ∃ w, CoreTrace GenesisCoreWorld w ∧
    (w.pfl alice).cash = 39 ∧ (w.pfl alice).openPositions = 1 ∧ w.paidOut alice = 60 ∧
    w.feePool = 1 ∧ w.vaultBalance = 140 ∧ FiveBucketConserved w := by
  refine ⟨_, .step (.step (.step (.step (.step (.step (.step (.step (.refl _)
    ⟨_, .initDex alice rfl⟩)
    ⟨_, .initMarket alice mkt ⟨10, 500, 250, 100, 50, 150⟩ ⟨alice, alice, alice, alice⟩ 100 rfl rfl⟩)
    ⟨_, .initPortfolio alice rfl (by decide)⟩) ⟨_, .initPortfolio bob rfl (by decide)⟩)
    ⟨_, .deposit alice alice 100 (by decide) (by decide)⟩) ⟨_, .deposit bob bob 100 (by decide) (by decide)⟩)
    ⟨_, .trade alice bob mkt true _ ⟨⟨99, [longLeg], none⟩, .active, 0, 0, 0, 1⟩
      ⟨⟨100, [shortLeg], none⟩, .active, 0, 0, 0, 1⟩ (.inl rfl) (by decide) rfl (Nat.le_of_ble_eq_true rfl)
      ⟨by decide, rfl, by decide, rfl, fun _ h => legs_off_market longLeg h, by decide, by decide⟩
      ⟨by decide, rfl, by decide, rfl, fun _ h => legs_off_market shortLeg h, by decide, by decide⟩
      ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩⟩)
    ⟨_, .withdraw alice alice 60 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      fun l hl => ?_⟩, by decide, by decide, by decide, by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  cases List.mem_singleton.mp hl
  exact ⟨_, rfl, Nat.le_of_ble_eq_true rfl⟩

end Percolator.Verify.PromiseCoreWorld

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWorld."
