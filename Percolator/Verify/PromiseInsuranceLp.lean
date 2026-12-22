import Percolator.Verify.AbstractInsuranceSpecsTrace
import Percolator.Verify.PromiseLpExitGame

/-!
# InsuranceModule LP user promises

What an insurance LP can rely on, stated over the pool `Ledger` `(I, F, S, resolved)`:
cash `I`, fronted receivable `F`, total shares `S`. Every promise is either pure integer arithmetic over
`AbstractInsuranceSpecs.InsPoolStep` (the ledger steps the compiled handlers are proven to refine:
deposit, donate, withdraw, fronting, repay, resolve-sweep), or a fact about the compiled handler itself.

1. `ins_lp_share_conservation`: across any live trace the per-share value `(I + F) / S` never falls,
   and pro-rata claims of all holders together never exceed `I + F`.
2. `ins_blocks_overfronted_or_winddown_deposit`: the compiled `Deposit` rejects a market that is not
   `STATUS_ACTIVE` (wind-down, resolved, tombstoned) or whose `F` is above the `maxFrontBps` cap.
3. `ins_delayed_exit_request_cap_fair`: a queued exit locks `floor(req * (I + F) / S)` at request time,
   the delayed withdrawal never pays more than that cap, and the exit finishes in `delay + 3` attempts.
4. `ins_fronting_and_buffer_conserved`: fronting and recovery only move value between `I` and `F`.

Request and cancel of a queued exit do not touch `(I, F, S)`, so on the ledger they are stutter steps.
A resolve-sweep writes the receivable `F` off, which is why promise 1 is stated for live traces.
-/

namespace Percolator.Verify.PromiseInsuranceLp

open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.AbstractExitGame Percolator.Verify.PromiseLpExitGame Percolator.Verify.PromiseInsuranceTxSpecs

abbrev Ledger := Nat × Nat × Nat × Bool

/-! ## 1. Share conservation and no dilution -/

/-- One live ledger step never lowers `(I + F) / S`, keeps `S > 0`, and started from a live market. -/
theorem ins_step_no_dilution {bps : Nat} {a b : Ledger} (h : InsPoolStep bps a b) (hLive : b.2.2.2 = false)
    (hS : 0 < a.2.2.1) :
    a.2.2.2 = false ∧ 0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 := by
  cases h
  all_goals dsimp only at hLive hS ⊢
  case deposit I F S amt m res hNav hM =>
    have h := (deposit_at_combined_nav_preserves_both I F S amt).1
    rw [Nat.add_right_comm I F amt] at h
    exact ⟨hLive, Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
      Nat.le_trans (Nat.mul_le_mul_left (I + F) (Nat.add_le_add_left hM S)) h⟩
  case donate I F S amt res => exact ⟨hLive, hS, Nat.mul_le_mul_right S (by omega)⟩
  case withdraw I F S b p res hLt hP =>
    exact ⟨hLive, by omega, (withdraw_capped_preserves_both I F S b p hS (Nat.le_of_lt hLt) hP).2.2⟩
  case fronting I F S x hLe hCap => exact ⟨rfl, hS, Nat.mul_le_mul_right S (by omega)⟩
  case repay I F S rep res hLe => exact ⟨hLive, hS, Nat.mul_le_mul_right S (by omega)⟩
  case resolveSweep => exact absurd hLive (by decide)

theorem div_add_div_le (x y s : Nat) : x / s + y / s ≤ (x + y) / s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · refine (Nat.le_div_iff_mul_le hs).mpr ?_
    have hx := Nat.div_mul_le_self x s
    have hy := Nat.div_mul_le_self y s
    rw [Nat.add_mul]
    omega

/-- All holders' pro-rata claims on `nav = I + F` together never exceed it. -/
theorem ins_lp_claims_le_nav (nav S : Nat) (holders : List Nat) (hSum : holders.sum ≤ S) :
    (holders.map (fun b => b * nav / S)).sum ≤ nav := by
  suffices h : (holders.map (fun b => b * nav / S)).sum ≤ holders.sum * nav / S from
    Nat.le_trans h (Nat.div_le_of_le_mul (Nat.mul_le_mul_right nav hSum))
  induction holders with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    have hTl : tl.sum ≤ S := by
      simp only [List.sum_cons] at hSum
      omega
    exact Nat.le_trans (Nat.add_le_add_left (ih hTl) _) (div_add_div_le _ _ _)

/-- **Share conservation and no dilution.** Along ANY live ledger trace (deposits, donations, delayed
    or immediate withdrawals, fronting, fronted-debt recovery, in any order and number) the pool keeps
    `S > 0`, per-share value never falls (`(I₀ + F₀) * S ≤ (I + F) * S₀`), and the pro-rata claims of
    any set of holders at the end sum to at most `I + F`. -/
theorem ins_lp_share_conservation {bps : Nat} {a b : Ledger} (hTr : InsPoolTrace bps a b)
    (hS : 0 < a.2.2.1) (hLive : b.2.2.2 = false) :
    0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 ∧
    ∀ holders : List Nat, holders.sum ≤ b.2.2.1 →
      (holders.map (fun m => m * (b.1 + b.2.1) / b.2.2.1)).sum ≤ b.1 + b.2.1 := by
  suffices h : b.2.2.2 = false → a.2.2.2 = false ∧ 0 < b.2.2.1 ∧
      (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 from
    ⟨(h hLive).2.1, (h hLive).2.2, fun holders hH => ins_lp_claims_le_nav _ _ holders hH⟩
  clear hLive
  induction hTr with
  | refl => exact fun h => ⟨h, hS, Nat.le_refl _⟩
  | snoc _ hStep ih =>
    intro hEnd
    obtain ⟨hA, hPos, hLe⟩ := ih (by
      cases hStep
      all_goals first | exact hEnd | rfl | cases hEnd)
    obtain ⟨_, hPos', hLe'⟩ := ins_step_no_dilution hStep hEnd hPos
    exact ⟨hA, hPos', ratio_trans hPos hLe hLe'⟩

/-- The same promise on COMPILED traces: any interleaving of the module's `Deposit` / `Withdraw` handlers, each
    run on a serialized transaction, with Core market steps obeying `MktInsStepLaw` refines the ledger, so it
    inherits conservation. -/
theorem ins_lp_share_conservation_compiled {percProgId poolKey : Pubkey} {bps : Nat} {a b : Ledger}
    (hTr : CombinedInsTrace percProgId poolKey bps a b) (hRes : a.2.2.2 = true → a.2.1 = 0)
    (hS : 0 < a.2.2.1) (hLive : b.2.2.2 = false) :
    0 < b.2.2.1 ∧ (a.1 + a.2.1) * b.2.2.1 ≤ (b.1 + b.2.1) * a.2.2.1 :=
  let h := ins_lp_share_conservation (combinedInsTrace_refines_insPoolTrace hTr hRes) hS hLive
  ⟨h.1, h.2.1⟩

/-! ## 2. Deposit guard: no buying into an over-fronted or winding-down pool -/

/-- Cash `I`, fronted receivable `F` and front cap of the market named by the parsed accounts `a`. -/
def cashOf (s : SvmState) (a : InsLiquidityAccounts) : Nat := (s.readU64 (a.market.dataPtr + MktOff.insurance)).toNat
def frontedOf (s : SvmState) (a : InsLiquidityAccounts) : Nat :=
  (s.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat
def frontCapBps (s : SvmState) (a : InsLiquidityAccounts) : Nat :=
  (s.readU16 (a.market.dataPtr + MktOff.maxFrontBps)).toNat

/-- A successful compiled insurance `Deposit` saw an ACTIVE market whose `F` is within the front cap. -/
theorem ins_deposit_requires_active_and_front_cap {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
    (hSp : MathSpecs.StackRoom s 16) (hK : peekPoolKind input s = .ok 0 s) (parse : a.Parsed input s)
    (h : handleDeposit input s = .ok () s') :
    s.readU8 (a.market.dataPtr + MktOff.status) = STATUS_ACTIVE ∧
    frontedOf s a * 10_000 ≤ (cashOf s a + frontedOf s a) * frontCapBps s a := by
  obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    _, _, _, _, _, _, _, hStatus, _, _, hCap, _⟩ := compiled_deposit_pricing_and_cpi hSp hK h
  cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
    ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨hStatus, hCap⟩

/-- **Over-fronted / wind-down deposit guard.** If the market is not `STATUS_ACTIVE` (wind-down `1`,
    resolved `2`, tombstoned `3`) or its fronted receivable exceeds the `maxFrontBps` share of `I + F`,
    the compiled insurance `Deposit` cannot succeed, so nobody can mint shares to dilute incumbents or
    to capture a pending recovery of `F`. (Deposits while `0 < F` within the cap stay open by design.) -/
theorem ins_blocks_overfronted_or_winddown_deposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
    (hSp : MathSpecs.StackRoom s 16) (hK : peekPoolKind input s = .ok 0 s) (parse : a.Parsed input s)
    (hBad : s.readU8 (a.market.dataPtr + MktOff.status) ≠ STATUS_ACTIVE ∨
      (cashOf s a + frontedOf s a) * frontCapBps s a < frontedOf s a * 10_000) :
    handleDeposit input s ≠ .ok () s' := fun h =>
  let ⟨hActive, hCap⟩ := ins_deposit_requires_active_and_front_cap hSp hK parse h
  hBad.elim (fun hSt => hSt hActive) (fun hOver => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hOver hCap))

/-! ## 3. Delayed exit: request-time cap, bounded exit -/

/-- Compiled `RequestWithdraw`: only on a delayed pool, shares are NOT burned, the timer is set to
    `slot + delay`, and the locked cap is at most the request-time pro-rata `floor(req * (I + F) / S)`. -/
theorem ins_request_locks_cap_compiled {input : Ptr} {s s' : SvmState} (hSpLo : 48 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s)
    (h : handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem receipt.dataPtr InsRecOff.size.toNat → inAccMem (pool.dataPtr + InsPoolOff.totalShares) 8 →
       inAccMem (pool.dataPtr + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint receipt.dataPtr InsRecOff.size (pool.dataPtr + InsPoolOff.totalShares) 8 →
       (s'.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
       s'.readU64 (receipt.dataPtr + InsRecOff.shares) = s.readU64 (receipt.dataPtr + InsRecOff.shares) ∧
       (s'.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout)).toNat ≤
         (s.readU64 (ix.ptr + 1)).toNat * ((s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
           (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat) /
           (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP, _, _, _, _, _, _, _, _, hDelay, hPost⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  refine ⟨pool, receipt, owner, mkt, ix, progId, hP, hDelay, fun m₁ m₂ m₃ dj => ?_⟩
  obtain ⟨_, _, hUnlock, ⟨nav, hNav, hCap⟩, _, hShares⟩ := hPost m₁ m₂ m₃ dj
  exact ⟨hUnlock, hShares, hCap ▸ Nat.div_le_div_right (Nat.mul_le_mul_left _ hNav)⟩

/-- The delayed-withdraw payout formula of `compiled_withdraw_exact_payout` never beats the locked cap. -/
theorem ins_capped_payout_le_cap {burn pend xCap I S payout : Nat} (hB : burn ≤ pend)
    (hEq : payout = min (mulDivNat burn I S) (mulDivNat burn xCap pend)) :
    payout ≤ xCap ∧ payout ≤ burn * I / S :=
  ⟨hEq ▸ Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_of_le_mul (Nat.mul_le_mul_right xCap hB)),
    hEq ▸ Nat.min_le_left _ _⟩

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
  {cpi : VerifyCpiHandler}
local notation "txS" => serializeTxWithCpi c metas signers txIx txPid cpi
/-- Compiled delayed `Withdraw` on an insurance pool, run on a serialized transaction: the cash leaving the
    market is at most the locked `exitCapPayout`. (`burn ≤ pending` is itself enforced by the handler:
    `tx_withdraw_timer_gate`.) -/
theorem ins_delayed_withdraw_pays_at_most_cap_compiled {s' : SvmState} {a : InsLiquidityAccounts}
    (hB : AgaveTxBounds c metas signers txIx) (hK : peekPoolKind ACC_MEM_LO txS = .ok 0 txS)
    (h : handleWithdraw ACC_MEM_LO txS = .ok () s') (parse : a.Parsed ACC_MEM_LO txS)
    (own : accOwner txS a.market = accKey txS a.core)
    (len : MktOff.size.toNat ≤ ((txS).readU64 (a.market + ABI.accDataLenOffset)).toNat)
    (magic : (txS).readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (mktId : (txS).readU64 (a.market.dataPtr + MktOff.marketId) =
      (txS).readU64 (a.pool.dataPtr + InsPoolOff.marketId))
    (layout : InsWithdrawLayoutOk txS a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
      a.tokenProgram a.core) (contract : CoreInsWithdrawCpiContract (accKey txS a.core) cpi)
    (hDelay : 0 < ((txS).readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat)
    (hBurn : ((txS).readU64 (a.ix.ptr + 1)).toNat ≤
      ((txS).readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares)).toNat) :
    cashOf s' a ≤ cashOf txS a ∧
    cashOf txS a - cashOf s' a ≤ ((txS).readU64 (a.receipt.dataPtr + InsRecOff.exitCapPayout)).toNat := by
  obtain ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    _, _, _, _, _, _, _, _, _, ref⟩ := tx_withdraw_exact_payout hB hK h
  cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, pc, ix, pid⟩)
    ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨payout, hEq, _, hCash, _⟩ := ref own len magic mktId layout contract
  simp only [Kit.withdrawPayoutNat, Nat.ne_of_gt hDelay, ↓reduceIte] at hEq
  have hCap := (ins_capped_payout_le_cap hBurn hEq).1
  simp only [cashOf]
  simp only [poolCashOff_zero] at hCash
  omega

/-- An insurance LP holding `mine` of `S` shares, before requesting. -/
def insLp (I F S mine : Nat) : Lp := ⟨.idle, 0, I, F, S, mine, 0, 0, 0⟩

/-- Ledger steps by others that add no fronted debt are admissible `Env` moves of the exit game: they
    never lower cash per share. (A fronting draw is NOT admissible: it is the loss case of the rely.) -/
theorem ins_step_admissible {bps : Nat} {s : Lp} {r : Bool} {b : Ledger}
    (h : InsPoolStep bps (s.cash, s.front, s.shares, r) b) (hS : 0 < s.shares) (hF : b.2.1 ≤ s.front)
    (hLock : s.mine < b.2.2.1) : Env s { s with cash := b.1, front := b.2.1, shares := b.2.2.1 } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ => hLock⟩, fun _ => ?_⟩
  cases h
  all_goals dsimp only at hF ⊢
  case deposit =>
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ‹_› _))
      (deposit_at_combined_nav_preserves_both _ _ _ _).2
  case withdraw => exact (withdraw_capped_preserves_both _ s.front _ _ _ hS (Nat.le_of_lt ‹_›) ‹_›).2.1
  all_goals exact Nat.mul_le_mul_right _ (by omega)

/-- **Delayed exit, request-time cap fairness.** For an LP with `mine < S` shares (dead shares stay
    locked) on a pool with exit delay `delay`:
    * the request locks exactly `floor(mine * (I + F) / S)` and burns nothing,
    * an exit play exists, and EVERY play of `delay + 3` or more turns (any interference allowed by the
      `PromiseLpExitGame.Env` rely) ends withdrawn after at most that many charged attempts,
    * the cash paid is at most the locked cap (no post-request upside for the leaver), and at least the
      LP's starting cash claim `floor(mine * I / S)` while others keep cash per share from falling. -/
theorem ins_delayed_exit_request_cap_fair (delay I F S mine : Nat) (hMine : mine < S) :
    (attempt delay (insLp I F S mine)).cap = mine * (I + F) / S ∧
    (attempt delay (insLp I F S mine)).shares = S ∧
    (∃ z cost, Play (game delay) (insLp I F S mine) (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (game delay) (insLp I F S mine) n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ mine * I / S ≤ z.paid ∧ z.paid ≤ z.cap :=
  ⟨rfl, rfl, queued_exit_bounded_and_fair delay (s := insLp I F S mine) ⟨fun _ => hMine, nofun⟩ rfl⟩

/-! ## 4. Fronting and recovery only move value between `I` and `F` -/

/-- **Fronted debt and buffer recovery conservation.** On a live step that mints or burns no shares:
    `I + F` never falls. Cash leaves only by fronting, which conserves `I + F` exactly and stays inside
    the `maxFrontBps` cap. `F` falls only by recovery into `I` (never more than `F`, exactly conserved). -/
theorem ins_fronting_and_buffer_conserved {bps : Nat} {a b : Ledger} (h : InsPoolStep bps a b)
    (hLive : b.2.2.2 = false) (hS : b.2.2.1 = a.2.2.1) :
    a.1 + a.2.1 ≤ b.1 + b.2.1 ∧
    (b.1 < a.1 → b.1 + b.2.1 = a.1 + a.2.1 ∧ b.2.1 * 10_000 ≤ (b.1 + b.2.1) * bps) ∧
    (b.2.1 < a.2.1 → b.1 + b.2.1 = a.1 + a.2.1) := by
  cases h
  all_goals dsimp only at hLive hS ⊢
  case fronting I F S x hLe hCap =>
    have e : I - x + (F + x) = I + F := by omega
    exact ⟨by omega, fun _ => ⟨e, e ▸ hCap⟩, fun _ => e⟩
  case withdraw I F S b p res hLt hP =>
    have hb : b = 0 := by omega
    have hp : p = 0 := by simpa [hb] using hP
    omega
  case resolveSweep => exact absurd hLive (by decide)
  all_goals omega

/-! ## 5. Non-vacuous witnesses -/

/-- A concrete live ledger trace: deposit, fronting inside the cap, partial recovery, withdrawal. -/
theorem ins_ledger_witness : InsPoolTrace 5_000 (1_000, 0, 2_000, false) (1_040, 200, 2_400, false) :=
  Star.snoc (Star.snoc (Star.snoc (InsPoolTrace.single (.deposit 1_000 0 2_000 500 1_000 false (by decide) (by decide)))
    (.fronting 1_500 0 3_000 300 (by decide) (by decide))) (.repay 1_200 300 3_000 100 false (by decide)))
    (.withdraw 1_300 200 3_000 600 260 false (by decide) (by decide))

/-- A concrete delayed exit (`delay = 1`). A donation lands after the request and lifts the live claim
    to `350`, but the leaver is paid the request-time cap `250 = floor(500 * (600 + 400) / 2000)`. -/
theorem ins_exit_witness :
    Play (game 1) (insLp 600 400 2_000 500) 3 ⟨.done, 0, 1_150, 400, 1_500, 0, 250, 0, 250⟩ 3 :=
  play_quiet (by decide) ⟨by decide, by decide⟩ <| play_turn (t := ⟨.queued, 1, 1_400, 400, 2_000, 500, 250, 0, 0⟩)
    (by decide) ⟨⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩, by decide⟩ <|
    play_quiet (by decide) ⟨by decide, by decide⟩ (.stop _ 0 rfl)

end Percolator.Verify.PromiseInsuranceLp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsuranceLp."
