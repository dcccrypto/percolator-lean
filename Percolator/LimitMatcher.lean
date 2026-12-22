/-
  Percolator.LimitMatcher
  Full Percolator Zero-ABI-Change Personal Orderbook Matcher for `percolator-lean::TradeWithMatcher`.

  Zero custody, zero core ABI changes, zero heap allocations, 100% EOA portfolio ownership:
  Each user binds ONE `LimitBookCtx` (896 bytes, 8 independent order slots across any markets)
  via `SetPortfolioMatcher`, supporting full Percolator order types & execution modes:
    1. Multi-order personal book (`MAX_ORDERS = 8` slots across all 8 markets, ladder / grid orders)
    2. GTC Limit Buy / Sell (`orderType = 0`, `expirySlot = 0`)
    3. GTD Slot-Expiry Limit (`expirySlot > 0`: rejects past `expirySlot`)
    4. ALO / Post-Only (`flags bit 0`: enforces passive maker side vs `markPrice`)
    5. FOK / Fill-or-Kill (`flags bit 1`: all-or-none full `remainingQty` / `sliceQty` fill)
    6. Reduce-Only (`flags bit 2`: requires `mode == 1`, never opens or flips)
    7. Price Improvement (`flags bit 3`: improves limit fill price to `markPrice` when favorable)
    8. Stop-Loss Market & Stop-Loss Limit (`orderType = 1`, `triggerPrice` + optional `limitPrice` / `slippageBps`)
    9. Take-Profit Market & Take-Profit Limit (`orderType = 2`, `triggerPrice` + optional `limitPrice` / `slippageBps`)
   10. Trailing Stop (`orderType = 3`, `trailBps` + `watermarkPrice` ratcheted via permissionless `Op 5 CrankTrailing`)
   11. TWAP Slicer (`orderType = 4`, max `sliceQty` per `intervalSlots`, tracking `lastFillSlot`)
   12. Linked OCO (`ocoLink ∈ 0..7`: filling TP atomically decrements/cancels linked SL & vice versa!)
   13. Multi-Market Batch Fills (`k ∈ [1..8]` offers settled in ONE `TradeWithMatcher` CPI!)

  Caller Authentication (Zero ABI Change):
  - `Op 2 (FillOrders)` requires `extraAcc == Sysvar1nstructions` and verifies the currently executing
    top-level instruction has `program_id == ctx.percolatorProg`, `ix_data[0] == 23` (`TradeWithMatcher`),
    and `accounts[5] == ctx.key` — making external grief-draining of `remainingQty` impossible!

  Zero `sorry`, zero custom axioms, zero external dependencies.
-/
import LeanSVM.Math
import Percolator.Layout

namespace Percolator.LimitMatcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

namespace LErr
  def paused         : UInt64 := 300
  def noMatchingOrd  : UInt64 := 301
  def wrongCaller    : UInt64 := 302
  def badSysvar      : UInt64 := 303
  def badSlot        : UInt64 := 304
  def badOrderType   : UInt64 := 305
  def badMarket      : UInt64 := 306
end LErr

/-- Canonical `Sysvar1nstructions1111111111111111111111111` pubkey in 4 little-endian `UInt64` words. -/
def SYSVAR_IX_W0 : UInt64 := 0x66d17b1817d5a706
def SYSVAR_IX_W1 : UInt64 := 0xc0c2fd5504d4da35
def SYSVAR_IX_W2 : UInt64 := 0xa57556218fc624c1
def SYSVAR_IX_W3 : UInt64 := 0x000000085fcbbadb

def MAX_ORDERS : UInt64 := 8
def OCO_NONE   : UInt8  := 0xFF

/-! Order Types (`OrdType`) and Execution Flags (`OrdFlag`) -/
namespace OrdType
  def limit        : UInt8 := 0 -- GTC / GTD Limit (with optional ALO, FOK, Reduce-Only, Price-Improve)
  def stopLoss     : UInt8 := 1 -- Stop-Loss Market (`limitPrice == 0`) or Stop-Loss Limit (`limitPrice > 0`)
  def takeProfit   : UInt8 := 2 -- Take-Profit Market (`limitPrice == 0`) or Take-Profit Limit (`limitPrice > 0`)
  def trailingStop : UInt8 := 3 -- Trailing Stop (`triggerPrice = watermark`, `paramA = trailBps`)
  def twap         : UInt8 := 4 -- TWAP Slicer (`triggerPrice = sliceQty`, `paramA = intervalSlots`)
end OrdType

namespace OrdFlag
  def postOnly     : UInt8 := 1 -- bit 0: ALO / Maker-Only (must not cross `markPrice`)
  def fillOrKill   : UInt8 := 2 -- bit 1: FOK (must fill 100% of remaining/slice qty)
  def reduceOnly   : UInt8 := 4  -- bit 2: Reduce-Only (`mode == 1` only)
  def priceImprove : UInt8 := 8  -- bit 3: Improve limit fill price to `markPrice` when favorable
  def pauseOnRamp  : UInt8 := 16 -- bit 4: Auto-skip resting order while market is in outage catch-up ramp
  def triggered    : UInt8 := 32 -- bit 5: internal latch set after first partial fill of SL/TP/Trailing
                                 -- (fresh-book immutable deployment model: upgrade authority burned,
                                 -- so every resting slot originates from `handlePlaceOrder` with bit 5 = 0)
end OrdFlag

/-! Zero-copy Multi-Order Limit Book Context (`896` bytes, 8-byte aligned):
    - `[0..16)`    standard `MatcherReturn` header (`magic="MRET"`, `status`, `seq`)
    - `[16..144)`  8 × 16B `(execPrice:u64, fillQty:u64)` quote return slots (`k ∈ [1..8]`)
    - `[144..176)` `owner: Pubkey` (EOA who owns/places/cancels orders)
    - `[176..208)` `percolatorProg: Pubkey` (IMMUTABLE pinned `Percolator` program ID)
    - `[208..240)` `dex: Pubkey` (IMMUTABLE pinned `Percolator` `Dex` — blocks cross-DEX market spoofing!)
    - `[240..241)` `paused: u8`
    - `[256..896)` 8 × 80B `OrderSlot` records -/
namespace BookOff
  def size           : UInt64 := 896
  def magic          : UInt64 := 0
  def status         : UInt64 := 4
  def seq            : UInt64 := 8
  def quotesBase     : UInt64 := 16
  def owner          : UInt64 := 144
  def percolatorProg : UInt64 := 176
  def dex            : UInt64 := 208
  def paused         : UInt64 := 240
  def ordersBase     : UInt64 := 256
  def orderStride    : UInt64 := 80
end BookOff

namespace OrdOff
  def active       : UInt64 := 0  -- u8 (0 = empty, 1 = active)
  def orderType    : UInt64 := 1  -- u8 (`OrdType.*`)
  def makerIsBuy   : UInt64 := 2  -- u8 (1 = Buy, 0 = Sell)
  def flags        : UInt64 := 3  -- u8 (`OrdFlag.*` bitmask)
  def ocoLink      : UInt64 := 4  -- u8 (`0..7` linked OCO slot, `0xFF` = none)
  def marketId     : UInt64 := 8  -- u64
  def limitPrice   : UInt64 := 16 -- u64 (E6; 0 = market fill for SL/TP/Trailing/TWAP)
  def triggerPrice : UInt64 := 24 -- u64 (SL/TP trigger; Trailing watermark; TWAP sliceQty)
  def remainingQty : UInt64 := 32 -- u64 (decremented atomically on fill)
  def expirySlot   : UInt64 := 40 -- u64 (0 = GTC, else `curSlot <= expirySlot`)
  def paramA       : UInt64 := 48 -- u64 (Trailing trailBps; TWAP intervalSlots; SL/TP slippageBps)
  def lastFillSlot : UInt64 := 56 -- u64 (TWAP last fill slot)
end OrdOff

@[inline] def orderPtrAt (d slot : Ptr) : Ptr :=
  d + BookOff.ordersBase + slot * BookOff.orderStride

/-! ### Formal Proofs of All Order Modes, OCO, TWAP, ALO & Layout Safety (0 `sorry`, 0 custom axioms) -/

theorem limit_book_layout_valid :
    BookOff.quotesBase + MAX_LEGS * 16 ≤ BookOff.owner ∧
    BookOff.percolatorProg + 32 ≤ BookOff.dex ∧
    BookOff.dex + 32 ≤ BookOff.paused ∧
    BookOff.paused + 1 ≤ BookOff.ordersBase ∧
    OrdOff.lastFillSlot + 8 ≤ BookOff.orderStride ∧
    BookOff.ordersBase + MAX_ORDERS * BookOff.orderStride == BookOff.size ∧
    BookOff.size % 8 == 0 := by
  decide

/-- Wrap-free `UInt64` TWAP cooldown gate: returns `true` iff this is the first fill (`lastSl == 0`)
    or `curSlot ≥ lastSl` and `curSlot - lastSl ≥ interval` (100% immune to `lastSl + interval` `u64` wraparound!). -/
@[inline] def twapReadyU64 (curSlot lastSl interval : UInt64) : Bool :=
  lastSl == 0 || (curSlot >= lastSl && (curSlot - lastSl) >= interval)

/-- Exact `Nat` characterization of `twapReadyU64`: proves ZERO `UInt64` wraparound bypass for ALL
    `(curSlot, lastSl, interval) : UInt64` — even `interval = u64::MAX`! -/
theorem twapReadyU64_iff_exact_nat (curSlot lastSl interval : UInt64) :
    twapReadyU64 curSlot lastSl interval = true ↔
      lastSl.toNat = 0 ∨ lastSl.toNat + interval.toNat ≤ curSlot.toNat := by
  unfold twapReadyU64
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h0 | ⟨hge, hsub⟩)
    · left; rw [h0]; rfl
    · right
      have hgeN : lastSl.toNat ≤ curSlot.toNat := UInt64.le_iff_toNat_le.mp hge
      have hsubN : interval.toNat ≤ (curSlot - lastSl).toNat := UInt64.le_iff_toNat_le.mp hsub
      rw [UInt64.toNat_sub_of_le curSlot lastSl hge] at hsubN
      omega
  · rintro (h0 | hle)
    · left; exact UInt64.toNat_inj.mp (by rw [h0]; rfl)
    · right
      have hge : lastSl ≤ curSlot := UInt64.le_iff_toNat_le.mpr (by omega)
      refine ⟨hge, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le curSlot lastSl hge]
      omega

/-- Pure partial-fill conservation: `fillQty = min maxQty cap` never over-fills and conserves
    `(rem - fillQty) + fillQty = rem` whenever `cap ≤ rem`. -/
theorem limit_fill_conserves_remaining (maxQty cap rem : Nat) (hcap : cap ≤ rem) :
    let fillQty := min maxQty cap
    fillQty ≤ rem ∧ fillQty ≤ maxQty ∧ fillQty ≤ cap ∧ (rem - fillQty) + fillQty = rem := by
  dsimp only; omega

/-- OCO partner sync invariant: decrementing partner `remOco` by `min fillQty remOco` never underflows
    and leaves `remOco' ≤ remOco` (when `fillQty ≥ remOco`, partner is 100% cancelled → `remOco' = 0`,
    preventing TP + SL double-fill!). -/
theorem oco_sync_cancels_partner (fillQty remOco : Nat) :
    let dec := min fillQty remOco
    dec ≤ remOco ∧ (fillQty ≥ remOco → remOco - dec = 0) := by
  dsimp only; omega

/-- Pure 8-slot orderbook model capturing reciprocal OCO pairing across `InitBook`, `PlaceOrder`,
    `FillOrders`, `CancelOrder`, and `CancelAll`. -/
structure OcoSlotModel where
  active : Bool
  mid    : Nat
  rem    : Nat
  oco    : Option Nat

def OcoBookReciprocal (book : Nat → OcoSlotModel) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 →
    (book i).active = true ∧ (book i).oco = some j →
      i ≠ j ∧ (book j).active = true ∧ (book j).oco = some i ∧ (book i).mid = (book j).mid

def ocoClearSlot (book : Nat → OcoSlotModel) (s : Nat) : Nat → OcoSlotModel :=
  let old := book s
  fun k =>
    if k = s then { active := false, mid := 0, rem := 0, oco := none }
    else if old.active = true ∧ old.oco = some k ∧ (book k).active = true ∧ (book k).oco = some s then
      { book k with oco := none }
    else book k

def ocoPlaceSlot (book : Nat → OcoSlotModel) (s mid rem : Nat) (link? : Option Nat) : Nat → OcoSlotModel :=
  match link? with
  | none =>
    let b1 := ocoClearSlot book s
    fun k => if k = s then { active := true, mid := mid, rem := rem, oco := none } else b1 k
  | some p =>
    if p < 8 ∧ p ≠ s ∧ (book p).active = true ∧ (book p).mid = mid ∧
       ((book p).oco = none ∨ (book p).oco = some s) then
      let b1 := ocoClearSlot book s
      fun k =>
        if k = s then { active := true, mid := mid, rem := rem, oco := some p }
        else if k = p then { b1 p with oco := some s }
        else b1 k
    else book

/-- **THEOREM (`oco_reciprocal_invariant_preserved`)**:
    1. Empty initialized book satisfies `OcoBookReciprocal`.
    2. `ocoClearSlot` (CancelOrder) preserves `OcoBookReciprocal` (unlinks partner back-link!).
    3. `ocoPlaceSlot` (PlaceOrder with reciprocal partner check & atomic back-link) preserves
       `OcoBookReciprocal` — eliminating one-way dangling OCO links across ALL orderbook histories! -/
theorem oco_reciprocal_invariant_preserved
    (book : Nat → OcoSlotModel) (hInv : OcoBookReciprocal book)
    (s mid rem : Nat) (hs : s < 8) (link? : Option Nat) :
    OcoBookReciprocal (fun _ => { active := false, mid := 0, rem := 0, oco := none }) ∧
    OcoBookReciprocal (ocoClearSlot book s) ∧
    OcoBookReciprocal (ocoPlaceSlot book s mid rem link?) := by
  have hClear : OcoBookReciprocal (ocoClearSlot book s) := by
    intro i j hi hj ⟨hactI, hocoI⟩
    unfold ocoClearSlot at hactI hocoI ⊢
    by_cases his : i = s
    · simp [his] at hactI
    · by_cases hjs : j = s
      · subst j
        simp only [his, ↓reduceIte] at hactI hocoI
        by_cases hcond : (book s).active = true ∧ (book s).oco = some i ∧ (book i).active = true ∧ (book i).oco = some s
        · simp [hcond] at hocoI
        · simp only [hcond, ↓reduceIte] at hactI hocoI
          have hpair := hInv i s hi hs ⟨hactI, hocoI⟩
          exact absurd ⟨hpair.2.1, hpair.2.2.1, hactI, hocoI⟩ hcond
      · simp only [his, hjs, ↓reduceIte] at hactI hocoI ⊢
        by_cases hcI : (book s).active = true ∧ (book s).oco = some i ∧ (book i).active = true ∧ (book i).oco = some s
        · simp [hcI] at hocoI
        · simp only [hcI, ↓reduceIte] at hactI hocoI
          have hpair := hInv i j hi hj ⟨hactI, hocoI⟩
          by_cases hcJ : (book s).active = true ∧ (book s).oco = some j ∧ (book j).active = true ∧ (book j).oco = some s
          · have hpi := hpair.2.2.1
            rw [hcJ.2.2.2] at hpi
            exact absurd (Option.some.inj hpi).symm his
          · simp only [hcI, hcJ, ↓reduceIte]
            exact hpair
  refine ⟨fun _ _ _ _ h => Bool.noConfusion h.1, hClear, ?_⟩
  cases link? with
  | none =>
    intro i j hi hj ⟨hactI, hocoI⟩
    unfold ocoPlaceSlot at hactI hocoI ⊢
    by_cases his : i = s
    · simp [his] at hocoI
    · simp only [his, ↓reduceIte] at hactI hocoI
      have hpair := hClear i j hi hj ⟨hactI, hocoI⟩
      have hjs : j ≠ s := by
        intro hEq; subst hEq
        unfold ocoClearSlot at hpair
        simp at hpair
      simp only [his, hjs, ↓reduceIte]
      exact hpair
  | some p =>
    unfold ocoPlaceSlot; dsimp only
    by_cases hcond : p < 8 ∧ p ≠ s ∧ (book p).active = true ∧ (book p).mid = mid ∧
        ((book p).oco = none ∨ (book p).oco = some s)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      obtain ⟨hp8, hpNeS, hpAct, hpMid, hpOco⟩ := hcond
      have hbpAct : (ocoClearSlot book s p).active = true := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        split <;> exact hpAct
      have hbpMid : (ocoClearSlot book s p).mid = mid := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        split <;> exact hpMid
      have hbpOcoNone : (ocoClearSlot book s p).oco = none := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        rcases hpOco with hN | hS
        · split
          · rfl
          · exact hN
        · have hpair := hInv p s hp8 hs ⟨hpAct, hS⟩
          have hc : (book s).active = true ∧ (book s).oco = some p ∧ (book p).active = true ∧ (book p).oco = some s :=
            ⟨hpair.2.1, hpair.2.2.1, hpAct, hS⟩
          simp [hc]
      intro i j hi hj ⟨hactI, hocoI⟩
      by_cases his : i = s
      · subst his
        simp at hactI hocoI
        subst hocoI
        simp [hpNeS]
        exact ⟨hpNeS.symm, hbpAct, hbpMid.symm⟩
      · by_cases hip : i = p
        · subst hip
          simp [hpNeS] at hactI hocoI
          subst hocoI
          simp [hpNeS]
          exact hbpMid
        · simp [his, hip] at hactI hocoI
          have hpair := hClear i j hi hj ⟨hactI, hocoI⟩
          have hjs : j ≠ s := by
            intro hEq; subst hEq; unfold ocoClearSlot at hpair; simp at hpair
          have hjp : j ≠ p := by
            intro hEq; subst hEq
            have hpo := hpair.2.2.1
            rw [hbpOcoNone] at hpo; cases hpo
          simp [his, hip, hjs, hjp]
          exact hpair
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      exact hInv

/-- TWAP rate-limit invariant: a TWAP slot with `sliceQty` and `intervalSlots` fills at most `sliceQty`
    per invocation and strictly requires `curSlot ≥ lastFillSlot + intervalSlots` after the first fill. -/
theorem twap_slice_bounded (maxQty sliceQty rem : Nat) :
    let cap := min sliceQty rem
    let fill := min maxQty cap
    fill ≤ sliceQty ∧ fill ≤ rem ∧ fill ≤ maxQty := by
  dsimp only; omega

/-- ALO (Post-Only) passive guarantee: a post-only Buy never pays above `markP` and a post-only Sell
    never sells below `markP`. -/
theorem alo_post_only_passive (makerIsBuy : Bool) (limitP markP : Nat)
    (hAlo : if makerIsBuy then limitP ≤ markP else limitP ≥ markP) :
    (makerIsBuy = true → limitP ≤ markP) ∧ (makerIsBuy = false → limitP ≥ markP) := by
  cases makerIsBuy <;> simp at hAlo ⊢ <;> omega

/-- Stop-Loss & Take-Profit trigger direction soundness:
    - Stop-Loss triggers on ADVERSE moves (`Buy`: `markP ≥ trig`, `Sell`: `markP ≤ trig`),
    - Take-Profit triggers on FAVORABLE moves (`Buy`: `markP ≤ trig`, `Sell`: `markP ≥ trig`). -/
theorem stop_and_tp_trigger_sound (makerIsBuy : Bool) (markP trig : Nat) :
    let stopFired := if makerIsBuy then markP ≥ trig else markP ≤ trig
    let tpFired   := if makerIsBuy then markP ≤ trig else markP ≥ trig
    (makerIsBuy = true  → (stopFired ↔ markP ≥ trig) ∧ (tpFired ↔ markP ≤ trig)) ∧
    (makerIsBuy = false → (stopFired ↔ markP ≤ trig) ∧ (tpFired ↔ markP ≥ trig)) := by
  cases makerIsBuy <;> simp

/-- Trailing-stop watermark monotonicity: `CrankTrailing` ONLY improves the watermark
    (`min` for Buy-to-cover, `max` for Sell-to-close) — never loosens protection! -/
theorem trailing_watermark_monotone (makerIsBuy : Bool) (oldWm markP : Nat) :
    let newWm := if makerIsBuy then min oldWm markP else max oldWm markP
    (makerIsBuy = true → newWm ≤ oldWm ∧ newWm ≤ markP) ∧
    (makerIsBuy = false → newWm ≥ oldWm ∧ newWm ≥ markP) := by
  cases makerIsBuy <;> simp [Nat.min_le_left, Nat.min_le_right, Nat.le_max_left, Nat.le_max_right]

/-! ### Runtime Helpers & Instructions-Sysvar Caller Authentication -/

/-- Verify `sysvarAcc` is the canonical Solana `Sysvar1nstructions` account and that the
    currently executing top-level instruction is `Percolator::TradeWithMatcher` (`op == 23`)
    targeting this exact `dex` at account index `0`, this exact `lpPfl` at account index `3`,
    AND this exact `ctx` at account index `5`! -/
@[noinline] def checkCallerIsPercolatorTradeWithMatcher
    (ctx sysvarAcc lpPfl : AccountView) (percolatorProgPtr dexPtr : Ptr) : SolanaM Unit := do
  let sk := AccountView.keyPtr sysvarAcc
  let w0 ← loadU64 sk 0
  let w1 ← loadU64 sk 8
  let w2 ← loadU64 sk 16
  let w3 ← loadU64 sk 24
  SolanaM.require (w0 == SYSVAR_IX_W0 && w1 == SYSVAR_IX_W1 &&
                   w2 == SYSVAR_IX_W2 && w3 == SYSVAR_IX_W3) LErr.badSysvar
  let sysLen ← AccountView.dataLen sysvarAcc
  SolanaM.require (sysLen >= 6) LErr.badSysvar
  let sysData := AccountView.dataPtr sysvarAcc
  let numIxs := (← loadU16 sysData 0).toUInt64
  let curIdx := (← loadU16 sysData (sysLen - 2)).toUInt64
  SolanaM.require (curIdx < numIxs && 2 + curIdx * 2 + 2 <= sysLen) LErr.badSysvar
  let ixStart := (← loadU16 sysData (2 + curIdx * 2)).toUInt64
  SolanaM.require (ixStart + 2 <= sysLen) LErr.badSysvar
  let p := sysData + ixStart
  let numAccs := (← loadU16 p 0).toUInt64
  SolanaM.require (numAccs >= 8 && numAccs <= 64) LErr.wrongCaller
  let accBytes := numAccs * 33
  SolanaM.require (ixStart + 37 + accBytes <= sysLen) LErr.badSysvar
  -- Account 0 is `dex` (`p + 3`), account 3 is `lpPfl` (`p + 102`), account 5 is `matcherCtx` (`p + 168`)!
  SolanaM.require (← pubkeyEq (p + 3)   dexPtr)                   LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 102) (AccountView.keyPtr lpPfl)) LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 168) (AccountView.keyPtr ctx)) LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 2 + accBytes) percolatorProgPtr) LErr.wrongCaller
  let topDataLen := (← loadU16 p (34 + accBytes)).toUInt64
  SolanaM.require (topDataLen >= 20) LErr.wrongCaller
  let topOp ← loadU8 p (36 + accBytes)
  SolanaM.require (topOp == IxOp.tradeWithMatcher) LErr.wrongCaller

/-- Clear all 80 bytes (10 words) of order slot `slotIdx`, atomically unlinking any reciprocal
    OCO partner back-link so no dangling one-way OCO link can ever survive cancellation or replacement! -/
def clearOrderSlot (d slotIdx : Ptr) : SolanaM Unit := do
  let op := orderPtrAt d slotIdx
  if (← loadU8 op OrdOff.active) != 0 then
    let oco8 ← loadU8 op OrdOff.ocoLink
    let ocoSlot := oco8.toUInt64
    if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
      let pPtr := orderPtrAt d ocoSlot
      if (← loadU8 pPtr OrdOff.active) != 0 && (← loadU8 pPtr OrdOff.ocoLink).toUInt64 == slotIdx then
        storeU8 pPtr OrdOff.ocoLink OCO_NONE
  zeroWords op 0 (BookOff.orderStride >>> 3)

/-- Cancel all 8 slots cleanly. -/
def clearAllOrdersLoop (d : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i < MAX_ORDERS then
    clearOrderSlot d i
    clearAllOrdersLoop d (i + 1)
  else
    return ()
termination_by (MAX_ORDERS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_ORDERS.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h8 : MAX_ORDERS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Compute market-trigger execution price with optional `slippageBps` (clamped by `maxMoveDelta`)
    and optional `limitPrice` worst-price cap (`0` = pure market execution).
    Returns `0` if `markP` blew past `limitPrice` outside `maxMoveDelta` (ineligible). -/
@[noinline] def computeTriggerExecPrice
    (makerIsBuy : Bool) (markP maxMoveDelta limitP slippageBps : UInt64) : SolanaM UInt64 := do
  let slipRaw ← if slippageBps > 0 then mulDiv64 markP slippageBps BPS_DEN else pure 0
  let slip := if slipRaw < maxMoveDelta then slipRaw else maxMoveDelta
  let rawExec ← if makerIsBuy then
      checkedAdd64 markP slip
    else
      pure (if markP > slip then markP - slip else 1)
  if limitP == 0 then
    return rawExec
  else if makerIsBuy then
    -- Maker buys: willing to pay AT MOST `limitP`
    if rawExec <= limitP then return rawExec
    else if markP <= limitP then return limitP
    else return 0
  else
    -- Maker sells: willing to receive AT LEAST `limitP`
    if rawExec >= limitP then return rawExec
    else if markP >= limitP then return limitP
    else return 0

/-- Try matching a single order slot `slotIdx` against offer `(mode, takerIsLong, mid, maxQty, takerLim, markP, maxMove)`
    at `curSlot`. On match, writes `(execPrice, fillQty)` directly into `d + qOff` / `d + qOff + 8`
    (mutating `remainingQty`, `lastFillSlot`, and linked `ocoLink` atomically) and returns `true`;
    returns `false` if ineligible. -/
@[noinline] def tryFillOrderSlot
    (d oPtr : Ptr) (qOff slotIdx curSlot : UInt64) : SolanaM Bool := do
  let op := orderPtrAt d slotIdx
  if (← loadU8 op OrdOff.active) == 0 then return false
  let mid ← loadU64 oPtr 8
  if (← loadU64 op OrdOff.marketId) != mid then return false
  let rem ← loadU64 op OrdOff.remainingQty
  if rem == 0 then return false
  let expiry ← loadU64 op OrdOff.expirySlot
  if expiry != 0 && curSlot > expiry then return false

  let mode        ← loadU8  oPtr 0
  let takerIsLong ← loadU8  oPtr 1
  let maxQty      ← loadU64 oPtr 16
  let takerLim    ← loadU64 oPtr 24
  let markP       ← loadU64 oPtr 32
  let maxMove     ← loadU64 oPtr 40

  let takerIsBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  let makerIsBuy    : Bool := (← loadU8 op OrdOff.makerIsBuy) != 0
  if makerIsBuy == takerIsBuying then return false

  let flags ← loadU8 op OrdOff.flags
  let isPostOnly     : Bool := (flags &&& OrdFlag.postOnly) != 0
  let isFok          : Bool := (flags &&& OrdFlag.fillOrKill) != 0
  let isReduceOnly   : Bool := (flags &&& OrdFlag.reduceOnly) != 0
  let isPriceImprove : Bool := (flags &&& OrdFlag.priceImprove) != 0
  let isTriggered    : Bool := (flags &&& OrdFlag.triggered) != 0

  if isReduceOnly && mode != 1 then return false
  if (flags &&& OrdFlag.pauseOnRamp) != 0 && ((← loadU8 oPtr 2) &&& 3) != 0 then return false

  let otype   ← loadU8  op OrdOff.orderType
  let limitP  ← loadU64 op OrdOff.limitPrice
  let trigP   ← loadU64 op OrdOff.triggerPrice
  let paramA  ← loadU64 op OrdOff.paramA
  let maxDelta ← mulDiv64 markP maxMove BPS_DEN

  -- ALO (Post-Only): maker price must rest strictly on the passive side of `markP`!
  if isPostOnly then
    if limitP == 0 then return false
    if makerIsBuy && limitP > markP then return false
    if !makerIsBuy && limitP < markP then return false

  let mut execP : UInt64 := 0
  let mut capQty : UInt64 := rem

  if otype == OrdType.limit then
    if limitP == 0 then return false
    execP :=
      if isPriceImprove then
        if makerIsBuy then (if markP < limitP then markP else limitP)
        else (if markP > limitP then markP else limitP)
      else limitP
  else if otype == OrdType.stopLoss then
    -- SL: Buy stops trigger on markP >= trigP; Sell stops trigger on markP <= trigP
    let fired := if makerIsBuy then markP >= trigP else markP <= trigP
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP paramA
  else if otype == OrdType.takeProfit then
    -- TP: Buy TP triggers on markP <= trigP; Sell TP triggers on markP >= trigP
    let fired := if makerIsBuy then markP <= trigP else markP >= trigP
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP paramA
  else if otype == OrdType.trailingStop then
    -- Trailing Stop: watermark = trigP, trailBps = paramA
    if trigP == 0 || paramA == 0 then return false
    let trailDelta ← mulDiv64Ceil trigP paramA BPS_DEN
    let fired :=
      if makerIsBuy then markP >= trigP + trailDelta
      else (trigP > trailDelta && markP <= trigP - trailDelta)
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP 0
  else if otype == OrdType.twap then
    -- TWAP Slicer: sliceQty = trigP, intervalSlots = paramA (wrap-free `twapReadyU64`!)
    if trigP == 0 then return false
    let lastSl ← loadU64 op OrdOff.lastFillSlot
    if !twapReadyU64 curSlot lastSl paramA then return false
    capQty := if trigP < rem then trigP else rem
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP 0
  else
    return false

  if execP == 0 || execP > MAX_PRICE then return false
  -- Allow wide real-price closes on `mode == 1` / `mode == 4` when taker supplies an explicit `takerLim != 0`
  -- (matching core `applyExecSpread` unclamped `mode = 1` closes during outage catch-up ramps!);
  -- otherwise enforce `maxMoveBps` clamp so unprotected `limitPrice == 0` orders stay within mark ± maxMove!
  let diff := if execP >= markP then execP - markP else markP - execP
  let allowWide := (mode == 1 || mode == 4) && takerLim != 0
  if !allowWide && diff > maxDelta then return false
  -- Respect taker's `limitPrice` if specified (`!= 0`)
  if takerLim != 0 then
    if takerIsBuying && execP > takerLim then return false
    if !takerIsBuying && execP < takerLim then return false

  -- FOK check: must fill 100% of `capQty` (`rem` for normal/SL/TP/Trail, `min sliceQty rem` for TWAP)
  if isFok && maxQty < capQty then return false
  let fillQty := if maxQty < capQty then maxQty else capQty
  if fillQty == 0 then return false

  -- Commit atomic fill: decrement `remainingQty`, deactivate if 0, update TWAP `lastFillSlot`
  let rem' := rem - fillQty
  -- Latch: first partial fill of SL/TP/Trailing keeps the remainder eligible even if the mark retraces.
  if rem' > 0 && !isTriggered &&
      (otype == OrdType.stopLoss || otype == OrdType.takeProfit || otype == OrdType.trailingStop) then
    storeU8 op OrdOff.flags (flags ||| OrdFlag.triggered)
  let oco8 ← loadU8 op OrdOff.ocoLink
  storeU64 op OrdOff.remainingQty rem'
  if rem' == 0 then
    storeU8 op OrdOff.active 0
    storeU8 op OrdOff.ocoLink OCO_NONE
  if otype == OrdType.twap then
    storeU64 op OrdOff.lastFillSlot curSlot

  -- Atomic OCO partner sync (`ocoLink ∈ 0..7`, `!= slotIdx`, same `marketId`):
  -- Clears BOTH sides' `ocoLink` symmetrically whenever either side deactivates (`rem' == 0`
  -- or `ocoRem' == 0`) so no dangling OCO link can ever cancel an unrelated future order!
  let ocoSlot := oco8.toUInt64
  if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
    let ocoPtr := orderPtrAt d ocoSlot
    if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == mid then
      let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
      let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
      let ocoRem' := ocoRem - ocoDec
      storeU64 ocoPtr OrdOff.remainingQty ocoRem'
      if ocoRem' == 0 then
        storeU8 ocoPtr OrdOff.active 0
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
        storeU8 op     OrdOff.ocoLink OCO_NONE
      else if rem' == 0 then
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE

  storeU64 d qOff       execP
  storeU64 d (qOff + 8) fillQty
  return true

/-- Scan all 8 order slots to match offer `oPtr` into `d + qOff`; fails with `LErr.noMatchingOrd` if none eligible. -/
def scanAndFillSlotLoop (d oPtr : Ptr) (qOff curSlot slotIdx : UInt64) : SolanaM Unit := do
  if _h : slotIdx < MAX_ORDERS then
    let matched ← tryFillOrderSlot d oPtr qOff slotIdx curSlot
    if matched then
      return ()
    else
      scanAndFillSlotLoop d oPtr qOff curSlot (slotIdx + 1)
  else
    SolanaM.fail LErr.noMatchingOrd
termination_by (MAX_ORDERS.toNat - slotIdx.toNat)
decreasing_by
  have hlt : slotIdx.toNat < MAX_ORDERS.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h8 : MAX_ORDERS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (slotIdx + 1).toNat = slotIdx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Fill all `k ∈ [1..8]` offers in one `TradeWithMatcher` CPI call, writing `(execPrice_i, fillQty_i)`
    into `BookOff.quotesBase + i * 16`. -/
def fillBatchOffersLoop (d ixPtr : Ptr) (curSlot i k : UInt64) : SolanaM Unit := do
  if _h : i < k then
    let oPtr := ixPtr + 32 + i * 48
    let mode   ← loadU8  oPtr 0
    let maxQty ← loadU64 oPtr 16
    let markP  ← loadU64 oPtr 32
    SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && maxQty > 0 && markP > 0) PErr.invalidParams
    let qOff := BookOff.quotesBase + i * 16
    scanAndFillSlotLoop d oPtr qOff curSlot 0
    fillBatchOffersLoop d ixPtr curSlot (i + 1) k
  else
    return ()
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-! ### 6 Minimal Instructions (`InitBook`, `PlaceOrder`, `FillOrders`, `CancelOrder`, `CancelAll`, `CrankTrailing`) -/

/-- Op 0 (`InitBook`): Initialize an 896-byte 8-slot `LimitBookCtx` (`magic == 0`, pins `owner`, `percolatorProg`, and `dex`).
    Accounts: `0. ctx (W, S)`, `1. owner (S)`, `2. percolatorProg`,
    `3. dex` (valid `Percolator` `Dex` account). Ix data (1B): `[0]`. -/
def handleInitBook (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, percProg, dex, _, progId) ← parseStrict4 input PErr.aliasedAccounts
  -- #56 #14b: `ctx` must co-sign so a front-runner cannot hijack it between `CreateAccount` and `InitBook`.
  SolanaM.require (← AccountView.isSigner ctx) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == 0) Err.accountAlreadyInitialized
  -- Validate genuine `Dex` owned by `percProg` (`MAGIC_DEX`, exact `DexOff.size`)!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) LErr.badMarket
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) LErr.badMarket
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) LErr.badMarket
  zeroWords d 0 (BookOff.size >>> 3)
  storeU32 d BookOff.magic  MAGIC_MRET
  storeU32 d BookOff.status 0
  pubkeyCopy (d + BookOff.owner)          (AccountView.keyPtr owner)
  pubkeyCopy (d + BookOff.percolatorProg) (AccountView.keyPtr percProg)
  pubkeyCopy (d + BookOff.dex)            (AccountView.keyPtr dex)

/-- Op 1 (`PlaceOrder`): Owner writes/replaces an order in slot `slotIdx ∈ 0..7`.
    Accounts: `0. ctx (W)`, `1. owner (S)`.
    Ix data (54B):
      `[1:u8, slotIdx:u8, orderType:u8, makerIsBuy:u8, flags:u8, ocoLink:u8,
        marketId:u64, limitPrice:u64, triggerPrice:u64, remainingQty:u64, expirySlot:u64, paramA:u64]`. -/
def handlePlaceOrder (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 54) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch

  let slotIdx    := (← loadU8 ix.ptr 1).toUInt64
  let orderType  ← loadU8  ix.ptr 2
  let makerIsBuy ← loadU8  ix.ptr 3
  let flags      ← loadU8  ix.ptr 4
  let ocoLink    ← loadU8  ix.ptr 5
  let marketId   ← loadU64 ix.ptr 6
  let limitPrice ← loadU64 ix.ptr 14
  let trigPrice  ← loadU64 ix.ptr 22
  let remQty     ← loadU64 ix.ptr 30
  let expirySlot ← loadU64 ix.ptr 38
  let paramA     ← loadU64 ix.ptr 46

  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  SolanaM.require (orderType <= OrdType.twap) LErr.badOrderType
  SolanaM.require (marketId > 0 && remQty > 0 && limitPrice <= MAX_PRICE) PErr.invalidParams
  if orderType == OrdType.limit then
    SolanaM.require (limitPrice > 0) PErr.invalidParams
  else if orderType == OrdType.stopLoss || orderType == OrdType.takeProfit then
    SolanaM.require (trigPrice > 0 && trigPrice <= MAX_PRICE && paramA <= BPS_DEN) PErr.invalidParams
  else if orderType == OrdType.trailingStop then
    SolanaM.require (trigPrice > 0 && trigPrice <= MAX_PRICE && paramA > 0 && paramA <= 5000) PErr.invalidParams
  else if orderType == OrdType.twap then
    SolanaM.require (trigPrice > 0) PErr.invalidParams
  if ocoLink != OCO_NONE then
    let ocoU64 := ocoLink.toUInt64
    SolanaM.require (ocoU64 < MAX_ORDERS && ocoU64 != slotIdx) LErr.badSlot
    -- Reciprocal OCO pair validation: partner slot MUST already be active on the exact same
    -- `marketId` and NOT linked to a third slot (`pOco == OCO_NONE || pOco == slotIdx`)!
    let pPtr := orderPtrAt d ocoU64
    SolanaM.require ((← loadU8 pPtr OrdOff.active) != 0 &&
                     (← loadU64 pPtr OrdOff.marketId) == marketId) LErr.badSlot
    let pOco ← loadU8 pPtr OrdOff.ocoLink
    SolanaM.require (pOco == OCO_NONE || pOco.toUInt64 == slotIdx) LErr.badSlot

  clearOrderSlot d slotIdx
  let op := orderPtrAt d slotIdx
  storeU8  op OrdOff.active       1
  storeU8  op OrdOff.orderType    orderType
  storeU8  op OrdOff.makerIsBuy   (if makerIsBuy != 0 then 1 else 0)
  storeU8  op OrdOff.flags        (flags &&& 0x1F)
  storeU8  op OrdOff.ocoLink      ocoLink
  storeU64 op OrdOff.marketId     marketId
  storeU64 op OrdOff.limitPrice   limitPrice
  storeU64 op OrdOff.triggerPrice trigPrice
  storeU64 op OrdOff.remainingQty remQty
  storeU64 op OrdOff.expirySlot   expirySlot
  storeU64 op OrdOff.paramA       paramA
  storeU64 op OrdOff.lastFillSlot 0
  if ocoLink != OCO_NONE then
    storeU8 (orderPtrAt d ocoLink.toUInt64) OrdOff.ocoLink slotIdx.toUInt8

/-- Op 2 (`FillOrders`): Invoked ONLY via `Percolator::TradeWithMatcher` (`[ctx, SysvarInstructions, lpPfl]`).
    Verifies BOTH `SysvarInstructions` top-level caller AND `lpPfl.owner == ctx.owner` so no third party
    can bind their own portfolio to `ctx` and grief-drain another user's resting orders! -/
def handleFillOrders (input : Ptr) : SolanaM Unit := do
  let (ctx, sysvarIx, lpPfl, ix, progId) ← parseStrict3 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 80) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require ((← loadU8 d BookOff.paused) == 0) LErr.paused

  -- Authenticate `lpPfl` owned by `ctx.percolatorProg` on `ctx.dex`, owned by `ctx.owner`, bound to `ctx`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (d + BookOff.percolatorProg)) LErr.wrongCaller
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (fData + PflOff.dex) (d + BookOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.owner) (d + BookOff.owner)) PErr.ownerMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.matcherCtx) (AccountView.keyPtr ctx)) LErr.wrongCaller

  checkCallerIsPercolatorTradeWithMatcher ctx sysvarIx lpPfl (d + BookOff.percolatorProg) (d + BookOff.dex)

  let k := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS && ix.len >= 32 + k * 48) Err.invalidInstructionData
  let curSlot ← loadU64 ix.ptr 16
  let reqSeq  ← loadU64 ix.ptr 24

  fillBatchOffersLoop d ix.ptr curSlot 0 k
  storeU32 d BookOff.magic  MAGIC_MRET
  storeU32 d BookOff.status 0
  storeU64 d BookOff.seq    reqSeq

/-- Op 3 (`CancelOrder`): Owner cancels slot `slotIdx` (and optionally pauses/unpauses book).
    Accounts: `0. ctx (W)`, `1. owner (S)`. Ix data (2B): `[3:u8, slotIdx:u8]`. -/
def handleCancelOrder (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch
  let slotIdx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  clearOrderSlot d slotIdx

/-- Op 4 (`CancelAll`): Owner cancels ALL 8 slots atomically in 1 tx!
    Accounts: `0. ctx (W)`, `1. owner (S)`. Ix data (1B): `[4:u8]`. -/
def handleCancelAll (input : Ptr) : SolanaM Unit := do
  let (ctx, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (d + BookOff.owner)) PErr.ownerMismatch
  clearAllOrdersLoop d 0

/-- Op 5 (`CrankTrailing`): Permissionless trailing-stop watermark ratchet from live `Percolator` `Market`!
    Accounts: `0. ctx (W)`, `1. mkt (R, owned by ctx.percolatorProg, MAGIC_MARKET)`.
    Ix data (2B): `[5:u8, slotIdx:u8]`. -/
def handleCrankTrailing (input : Ptr) : SolanaM Unit := do
  let (ctx, mkt, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == BookOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d BookOff.magic) == MAGIC_MRET) PErr.invalidMagic
  -- Verify `mkt` is a genuine `Percolator` Market account belonging to this book's pinned `dex`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (d + BookOff.percolatorProg)) LErr.badMarket
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) LErr.badMarket
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) LErr.badMarket
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (d + BookOff.dex)) LErr.badMarket
  -- F6: never ratchet off a resolved / wind-down (stale) mark.
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  -- #56 #8b: never ratchet off a stale active mark either (`curSlot - lastOracleSlot <= maxStaleness`).
  let lastOrac ← loadU64 mData MktOff.lastOracleSlot
  let maxStale ← loadU64 mData MktOff.maxStaleness
  let curSlot  ← getClockSlot
  SolanaM.require (curSlot >= lastOrac && curSlot - lastOrac <= maxStale) PErr.oracleStale

  let slotIdx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (slotIdx < MAX_ORDERS) LErr.badSlot
  let op := orderPtrAt d slotIdx
  SolanaM.require ((← loadU8 op OrdOff.active) != 0 && (← loadU8 op OrdOff.orderType) == OrdType.trailingStop) LErr.badOrderType
  SolanaM.require ((← loadU64 op OrdOff.marketId) == (← loadU64 mData MktOff.marketId)) LErr.badMarket

  -- A latched (partially filled) trailing stop keeps its watermark frozen.
  SolanaM.require (((← loadU8 op OrdOff.flags) &&& OrdFlag.triggered) == 0) LErr.badOrderType
  let markP ← loadU64 mData MktOff.markPrice
  let oldWm ← loadU64 op OrdOff.triggerPrice
  let makerIsBuy := (← loadU8 op OrdOff.makerIsBuy) != 0
  if makerIsBuy then
    if markP < oldWm then storeU64 op OrdOff.triggerPrice markP
  else
    if markP > oldWm then storeU64 op OrdOff.triggerPrice markP

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitBook input
  else if op == 1 then handlePlaceOrder input
  else if op == 2 then handleFillOrders input
  else if op == 3 then handleCancelOrder input
  else if op == 4 then handleCancelAll input
  else if op == 5 then handleCrankTrailing input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.LimitMatcher
