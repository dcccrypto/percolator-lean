import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.IncentivesModule
import Percolator.PercolatorVault
import Percolator.InsuranceModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
theorem Kit.mul_bps_div_le {a b : Nat} (hb : b ≤ 10_000) : a * b / 10_000 ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm 10_000 a ▸ Nat.mul_le_mul_left a hb)
open Kit
scoped macro "split_or_imp" : tactic => `(tactic| repeat' refine or_imp.mpr ⟨?_, ?_⟩)
/-- Unfold the listed definitions in `h`, flatten its binds and symbolically execute it. -/
scoped macro "run_unfolded" c:optConfig h:ident "[" ds:ident,* "]" : tactic => `(tactic| (
  unfold $ds.getElems* at $h:ident
  simp only [bind_assoc, pure_bind] at $h:ident
  svm_symexec $c $h:ident))
/-! ## 1. Pure schedule -/
/-- Natural-number schedule `min(terminal, init + e * ramp)`. -/
def baseEpochMintNat (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)
/-- Emission of epoch `e` at a rate of `bps` basis points. -/
def effectiveEpochMintNat (init ramp terminal bps e : Nat) : Nat := baseEpochMintNat init ramp terminal e * bps / 10_000
/-- The compiled schedule equals the natural-number schedule whenever `init ≤ terminal`. -/
theorem baseEpochMint_toNat (i r t e : UInt64) (le : i.toNat ≤ t.toNat) :
    (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  have bound := t.toNat_lt
  have quot : ((t - i) / r).toNat = (t.toNat - i.toNat) / r.toNat := by rw [UInt64.toNat_div, MathAuto.toNat_sub_eq le]
  have under := Nat.div_mul_le_self (t.toNat - i.toNat) r.toNat
  unfold baseEpochMint baseEpochMintNat
  by_cases zero : r = 0
  · grind
  have over := Nat.lt_mul_div_succ (t.toNat - i.toNat) (Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp z))
  by_cases late : e > (t - i) / r
  · have step := Nat.mul_le_mul_left r.toNat
      (show (t.toNat - i.toNat) / r.toNat + 1 ≤ e.toNat from quot ▸ UInt64.lt_iff_toNat_lt.mp late)
    grind
  · have step := Nat.mul_le_mul_right r.toNat (quot ▸ UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp late))
    grind [UInt64.toNat_add, UInt64.toNat_mul]
theorem incentives_baseEpochMint_monotone_and_capped (init ramp terminal : Nat) :
    (∀ e, baseEpochMintNat init ramp terminal e ≤ terminal) ∧
    (∀ e later, e ≤ later → baseEpochMintNat init ramp terminal e ≤ baseEpochMintNat init ramp terminal later) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat →
      (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  exact ⟨fun e => Nat.min_le_left .., fun e later le => Nat.le_min.mpr ⟨Nat.min_le_left ..,
    Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add_left (Nat.mul_le_mul_right ramp le) init)⟩, baseEpochMint_toNat⟩
/-- The compiled rate selector never exceeds the larger of its two inputs. -/
theorem effValue_le {active pending activate e bound : UInt64} (ha : active.toNat ≤ bound.toNat)
    (hp : pending.toNat ≤ bound.toNat) : (effValue active pending activate e).toNat ≤ bound.toNat := by
  grind [effValue]
theorem incentives_effectiveEpochMint_bounded_and_zero_capable (init ramp terminal bps e : Nat) :
    (bps ≤ 10_000 → effectiveEpochMintNat init ramp terminal bps e ≤ baseEpochMintNat init ramp terminal e ∧
      baseEpochMintNat init ramp terminal e ≤ terminal) ∧ effectiveEpochMintNat init ramp terminal 0 e = 0 ∧
    ∀ active pending activate epoch : UInt64, active.toNat ≤ 10_000 → pending.toNat ≤ 10_000 →
      (effValue active pending activate epoch).toNat ≤ 10_000 := by
  refine ⟨fun le => ⟨mul_bps_div_le le, Nat.min_le_left ..⟩,
    Nat.zero_div _, fun _ _ _ _ ha hp => effValue_le (bound := 10_000) ha hp⟩
/-- A governance write at `cur` promotes the value in force and schedules `next` at `cur + delay`. Until then,
    every epoch (past, current, or inside the delay) reads the value that was in force at `cur`. -/
theorem effValue_window {active pending activate cur delay next e : UInt64}
    (fits : cur.toNat + delay.toNat < 2 ^ 64) (early : e.toNat < cur.toNat + delay.toNat) :
    effValue (effValue active pending activate cur) next (cur + delay) e = effValue active pending activate cur := by
  grind [effValue, UInt64.le_iff_toNat_le, MathAuto.toNat_add_eq]
/-- An epoch `e ≤ cur` reads the same value as `cur` when the pending value is settled for it: nothing is
    pending, or it activated at or before `e`, or it has not activated by `cur`. -/
theorem effValue_settled {active pending activate e cur : UInt64} (past : e.toNat ≤ cur.toNat)
    (settled : activate = 0 ∨ activate.toNat ≤ e.toNat ∨ cur.toNat < activate.toNat) :
    effValue active pending activate e = effValue active pending activate cur := by
  grind [effValue, UInt64.le_iff_toNat_le]
/-- Limit of the two-slot design: an epoch strictly before an activation that has already happened is not
    settled, and a later governance write changes what `effValue` reads for it. Here the rate was `10_000`
    until epoch `5` and `5_000` from then on. A write at epoch `7` promotes `5_000`, and epoch `3` then reads
    `5_000` instead of `10_000`. The handlers never read such an epoch: a pool opens only during its own epoch
    and `incentives_no_open_epoch_rewrite` covers every epoch that still accepts receipts. -/
theorem effValue_unsettled_past_epoch_can_change :
    effValue (effValue 10_000 5_000 5 7) 0 (7 + 1) 3 ≠ effValue 10_000 5_000 5 3 := by decide
/-- A timelocked slot pair: `active` now and `pending` from epoch `activate` on (`0`: nothing pending). The mint
    rate of a config and the weight of a target are both stored this way. -/
structure Sched where
  active : UInt64
  pending : UInt64
  activate : UInt64
/-- The value in force at epoch `e`. -/
def Sched.inForce (x : Sched) (e : UInt64) : UInt64 := effValue x.active x.pending x.activate e
/-- The governance write at epoch `cur`: promote the value in force, schedule `next` at `cur + delay`. -/
def Sched.apply (x : Sched) (cur delay next : UInt64) : Sched := ⟨x.inForce cur, next, cur + delay⟩
/-- Any sequence of governance writes to one slot pair, each at a current epoch in `[lo, hi)` with a rate or
    weight of at most `10_000`: exactly the guards `ApplyGovProposal` enforces. -/
inductive SchedTrace (delay : UInt64) (lo hi : Nat) : Sched → Sched → Prop
  | start (x : Sched) : SchedTrace delay lo hi x x
  | apply {x y : Sched} (cur next : UInt64) : SchedTrace delay lo hi x y → lo ≤ cur.toNat → cur.toNat < hi →
      cur.toNat + delay.toNat < 2 ^ 64 → next.toNat ≤ 10_000 → SchedTrace delay lo hi x (y.apply cur delay next)
/-- No sequence of governance writes lifts a rate or weight above `10_000`, at any epoch. -/
theorem schedTrace_bounded {delay : UInt64} {lo hi : Nat} {x y : Sched} (trace : SchedTrace delay lo hi x y)
    (ha : x.active.toNat ≤ 10_000) (hp : x.pending.toNat ≤ 10_000) (e : UInt64) : (y.inForce e).toNat ≤ 10_000 := by
  suffices both : y.active.toNat ≤ 10_000 ∧ y.pending.toNat ≤ 10_000 from effValue_le (bound := 10_000) both.1 both.2
  induction trace with
  | start => exact ⟨ha, hp⟩
  | apply cur next _ _ _ _ rate ih => exact ⟨effValue_le (bound := 10_000) ih.1 ih.2, rate⟩
/-- Timelock over a whole trace: if every write lands in `[lo, lo + delay)`, every epoch before `lo + delay`
    still reads the value `v` it read before the trace. -/
theorem schedTrace_timelocked {delay : UInt64} {lo hi : Nat} {x y : Sched} {v : UInt64}
    (trace : SchedTrace delay lo hi x y) (short : hi ≤ lo + delay.toNat)
    (held : ∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) :
    ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v := by
  induction trace with
  | start => exact held
  | apply cur next _ low high fits _ ih => exact fun e early =>
      (effValue_window fits (by omega)).trans (ih cur (Nat.lt_of_lt_of_le high short))
/-! ## 2. Cumulative issuance -/
/-- Per-epoch minted totals and the cumulative supply after any sequence of claims in epochs `< E`. Each step
    carries exactly the guard proven for `ClaimEpoch`: `totalMinted + payout ≤ epochMintCap`. -/
inductive ClaimTrace (cap : Nat → Nat) (E : Nat) : (Nat → Nat) → Nat → Prop
  | genesis : ClaimTrace cap E (fun _ => 0) 0
  | claim {minted : Nat → Nat} {total : Nat} (e payout : Nat) : ClaimTrace cap E minted total → e < E →
      minted e + payout ≤ cap e →
      ClaimTrace cap E (fun x => if x = e then minted e + payout else minted x) (total + payout)
theorem incentives_cumulative_issuance_bounded {init ramp terminal E total : Nat} {cap minted : Nat → Nat}
    (capped : ∀ e, cap e ≤ baseEpochMintNat init ramp terminal e) (trace : ClaimTrace cap E minted total) :
    total ≤ sumTo (baseEpochMintNat init ramp terminal) E ∧
    sumTo (baseEpochMintNat init ramp terminal) E ≤ E * terminal := by
  obtain ⟨rfl, le⟩ : total = sumTo minted E ∧ ∀ e, minted e ≤ cap e := by
    induction trace with
    | genesis => exact ⟨by induction E with grind [sumTo], fun _ => Nat.zero_le _⟩
    | @claim m _ e payout _ early guard ih => grind [sumTo_update m e (m e + payout) E]
  clear trace
  induction E with grind [sumTo, baseEpochMintNat]
/-! ## 3. Handler theorems -/
/-- First slot at which epoch `e` can be claimed and from which it accepts no receipt:
    `epochEnd(e) + epochLen / 2`. -/
def claimOpenSlotNat (genesis epochLen epoch : Nat) : Nat := genesis + epoch * epochLen + epochLen + epochLen / 2
theorem submitGraceSlots_toNat (epochLen : UInt64) : (submitGraceSlots epochLen).toNat = epochLen.toNat / 2 := by
  simp [submitGraceSlots, Nat.shiftRight_eq_div_pow]
theorem Kit.claimOpenSlot_toNat {g e L : UInt64}
    (hmul : e.toNat * L.toNat < 2 ^ 64) (ha1 : g.toNat + (e * L).toNat < 2 ^ 64)
    (ha2 : (g + e * L).toNat + L.toNat < 2 ^ 64) (ha3 : (g + e * L + L).toNat + (submitGraceSlots L).toNat < 2 ^ 64) :
    (g + e * L + L + submitGraceSlots L).toNat = claimOpenSlotNat g.toNat L.toNat e.toNat := by
  grind [MathAuto.toNat_add_eq, MathAuto.toNat_mul_eq, submitGraceSlots_toNat, claimOpenSlotNat]
/-- What a successful `ClaimEpoch` checked in `s` and wrote before its only CPI. `mid` is the state handed
    to SPL `MintTo`, and `payout` the minted amount. The claim ran at or after `claimOpenSlot` of the pool's epoch,
    when `totalScore` no longer changes. -/
abbrev Claimed (s mid : SvmState) (cfg pool chk owner : AccountView) (payout : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ k.owner = readPubkey s (keyPtr owner) ∧
  k.cfg = readPubkey s (keyPtr cfg) ∧ p.cfg = readPubkey s (keyPtr cfg) ∧ k.lastEpoch = p.epoch ∧
  p.target = k.target ∧ k.hasClaimed = 0 ∧
  claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ≤ s.slot.toNat ∧
  payout.toNat = k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat ∧
  p.totalMinted.toNat + payout.toNat ≤ p.epochMintCap.toNat ∧ payout.toNat ≤ p.epochMintCap.toNat ∧
  p.epochMintCap.toNat ≤ c.terminalEpochMint.toNat ∧
  (SpanValid (dataPtr pool) EpochPool.size → SpanValid (dataPtr chk) ReceiptCheckpoint.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    (ReceiptCheckpoint.read mid (dataPtr chk)).hasClaimed = 1 ∧
    (EpochPool.read mid (dataPtr pool)).totalMinted.toNat = p.totalMinted.toNat + payout.toNat)
theorem incentives_claimEpoch_strictly_bounded (input : Ptr) (s s' : SvmState) (hLo : 49 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleClaimEpoch input s = .ok () s') :
    ∃ n cfg ix progId pool chk owner args mid, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧
      claimPrefix input s = .ok args mid ∧ Claimed s mid cfg pool chk owner args.2.2.2.2.1 := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  run_unfolded pre [claimPrefix, claimOpenSlot, checkRec]
  subst hret
  have minted := MathAuto.toNat_add_eq hadd_3
  have guard := minted ▸ UInt64.le_iff_toNat_le.mp hreq_17
  have ended := claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.le_iff_toNat_le.mp hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner, _, mid, hparse, hcursor, hcursor_1, hcursor_2, run,
    hreq_10, hkey_3, hkey_2, hkey, hreq_14.1, hkey_1, hreq_14.2, ended, hmulDiv_2, guard,
    Nat.le_trans (Nat.le_add_left ..) guard, UInt64.le_iff_toNat_le.mp hreq_16, fun _ _ _ => ?_⟩
  have total : (EpochPool.read mid (dataPtr pool)).totalMinted =
      (EpochPool.read s (dataPtr pool)).totalMinted + payout := by svm_struct_update
  exact ⟨by svm_struct_update, total ▸ minted⟩
/-- Promoting at `cur` and scheduling a new value at `cur + delay` (`delay ≥ 1`) leaves the value in force at
    `cur` unchanged. -/
theorem effValue_timelocked {active pending activate cur delay next : UInt64} (one : 1 ≤ delay.toNat)
    (fits : cur.toNat + delay.toNat < 2 ^ 64) :
    effValue (effValue active pending activate cur) next (cur + delay) cur = effValue active pending activate cur :=
  effValue_window fits (by omega)
/-- Which epochs are still open for `SubmitReceipt` at slot `now`: none before `currentEpoch - 1`, and
    `currentEpoch - 1` only during the first `epochLen / 2` slots of the current epoch. -/
theorem open_submission_epochs {now g L e : Nat} (pos : 0 < L) (started : g ≤ now)
    (open_ : now < claimOpenSlotNat g L e) :
    (now - g) / L ≤ e + 1 ∧ ((now - g) / L = e + 1 → (now - g) % L < L / 2) := by
  unfold claimOpenSlotNat at open_
  have near := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.add_mul e 2 L ▸ (by omega : now - g < e * L + 2 * L))
  refine ⟨Nat.le_of_lt_succ near, fun last => ?_⟩
  have split := Nat.div_add_mod (now - g) L
  rw [last, Nat.mul_add, Nat.mul_comm] at split
  omega
/-- The grace-window rule of `ApplyGovProposal`, on a slot pair: nothing is pending, or the pending value did not
    activate exactly at the current epoch, or the previous epoch is closed for submissions. -/
abbrev GraceRule (x : Sched) (cur : UInt64) (now g L : Nat) : Prop :=
  x.activate = 0 ∨ x.activate ≠ cur ∨ L / 2 ≤ (now - g) % L
/-- No open epoch is rewritten. Under the grace-window rule, a governance write at the current epoch leaves the
    value read by every started epoch that still accepts receipts (the current one, and the previous one inside
    its grace window) exactly as it was. -/
theorem Sched.apply_keeps_open_epoch {x : Sched} {cur delay next e : UInt64} {now g L : Nat}
    (one : 1 ≤ delay.toNat) (fits : cur.toNat + delay.toNat < 2 ^ 64) (pos : 0 < L) (started : g ≤ now)
    (current : cur.toNat = (now - g) / L) (past : e.toNat ≤ cur.toNat)
    (open_ : now < claimOpenSlotNat g L e.toNat) (rule : GraceRule x cur now g L) :
    (x.apply cur delay next).inForce e = x.inForce e := by
  obtain ⟨near, grace⟩ := open_submission_epochs pos started open_
  refine Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past ?_).symm
  grind [UInt64.toNat_inj]
/-- The mint-rate slot pair of a config. -/
abbrev rateOf (c : IncentiveConfig) : Sched := ⟨c.activeMintBps, c.pendingMintBps, c.pendingMintActivateEpoch⟩
/-- The weight slot pair of a target. -/
abbrev weightOf (t : IncentiveTarget) : Sched := ⟨t.activeWeight, t.pendingWeight, t.pendingActivateEpoch⟩
/-- The birth-frozen fields of a config are the same in `c` and `c'`. -/
abbrev Frozen (c c' : IncentiveConfig) : Prop :=
  c'.pdaBump = c.pdaBump ∧ c'.mint = c.mint ∧ c'.govProgram = c.govProgram ∧ c'.govRealm = c.govRealm ∧
  c'.initEpochMint = c.initEpochMint ∧ c'.rampStep = c.rampStep ∧
  c'.terminalEpochMint = c.terminalEpochMint ∧ c'.epochLenSlots = c.epochLenSlots ∧
  c'.genesisSlot = c.genesisSlot ∧ c'.activationDelayEpochs = c.activationDelayEpochs ∧ c'.maxTargets = c.maxTargets
/-- Config-level effect of an applied proposal: exactly one of the three governance actions. -/
abbrev GovStep (c c' : IncentiveConfig) (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) : Prop :=
  (p.actionKind = 1 ∧ c' = { c with weightReserve := c'.weightReserve } ∧ c'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
    ∃ oldB newB : Nat, oldB = (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat ∧
      newB = (if p.newValue > effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
        then p.newValue else effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur).toNat ∧
      oldB ≤ c.weightReserve.toNat ∧ c'.weightReserve.toNat = c.weightReserve.toNat - oldB + newB) ∨
  (p.actionKind = 0 ∧ c.targetCount.toNat < c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ c' = { c with
      targetCount := c.targetCount + 1
      weightReserve := c.weightReserve + p.newValue }) ∨
  (p.actionKind = 2 ∧ c' = { c with
    activeMintBps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
    pendingMintBps := p.newValue
    pendingMintActivateEpoch := cur + c.activationDelayEpochs
    pendingMintPropId := p.proposalId })
/-- Safety of a governance step: the birth-frozen fields are preserved, the target count stays within
    `maxTargets ≤ 1024`, the pending rate stays `≤ 10_000`, and the rate in force at the current epoch is
    unchanged because any new rate activates at `cur + activationDelayEpochs`. -/
abbrev GovSafe (c c' : IncentiveConfig) (cur : UInt64) : Prop :=
  Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
  (c'.targetCount ≠ c.targetCount → c'.maxTargets.toNat ≤ 1024) ∧
  (c.pendingMintBps.toNat ≤ 10_000 → c'.pendingMintBps.toNat ≤ 10_000) ∧
  (c'.pendingMintActivateEpoch = c.pendingMintActivateEpoch ∨
    c'.pendingMintActivateEpoch.toNat = cur.toNat + c.activationDelayEpochs.toNat) ∧
  effValue c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch cur =
    effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
theorem Kit.frozen_refl (c : IncentiveConfig) : Frozen c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem govStep_safe {c c' : IncentiveConfig} {t : IncentiveTarget} {p : GovProposal} {cur : UInt64}
    (step : GovStep c c' t p cur)
    (one : 1 ≤ c.activationDelayEpochs.toNat) (fits : cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64)
    (rate : p.newValue.toNat ≤ 10_000) : GovSafe c c' cur := by
  rcases step with ⟨-, same, -⟩ | ⟨-, room, top, rfl⟩ | ⟨-, rfl⟩
  · exact same ▸ ⟨frozen_refl _, id, fun ne => (ne rfl).elim, id, .inl rfl, rfl⟩
  · exact ⟨frozen_refl _, fun _ => by grind, fun _ => top, id, .inl rfl, rfl⟩
  · exact ⟨frozen_refl _, id, fun ne => (ne rfl).elim, fun _ => rate,
      .inr (MathAuto.toNat_add_eq fits), effValue_timelocked one fits⟩
/-- Any sequence of applied proposals on one config, each at a current epoch in `[lo, hi)`. Every step carries
    exactly the facts `ApplyGovProposal` is proven to check: its `GovStep`, a delay of at least one epoch, no
    epoch overflow, and a new value of at most `10_000`. -/
inductive GovTrace (lo hi : Nat) : IncentiveConfig → IncentiveConfig → Prop
  | start (c : IncentiveConfig) : GovTrace lo hi c c
  | step {c c' c'' : IncentiveConfig} (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) :
      GovTrace lo hi c c' → GovStep c' c'' t p cur → lo ≤ cur.toNat → cur.toNat < hi →
      1 ≤ c'.activationDelayEpochs.toNat →
      cur.toNat + c'.activationDelayEpochs.toNat < 2 ^ 64 → p.newValue.toNat ≤ 10_000 → GovTrace lo hi c c''
/-- Over any sequence of applied proposals the birth-frozen fields never change, the target count stays within
    `maxTargets`, and the mint rate evolves only by timelocked writes of at most `10_000`. -/
theorem govTrace_safe {lo hi : Nat} {c c' : IncentiveConfig} (trace : GovTrace lo hi c c') :
    Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs lo hi (rateOf c) (rateOf c') := by
  induction trace with
  | start => exact ⟨frozen_refl _, id, .start _⟩
  | step t p cur _ move low high one fits rate ih =>
    obtain ⟨f, count, sched⟩ := ih
    obtain ⟨g, room, -⟩ := govStep_safe move one fits rate
    refine ⟨by grind, fun le => room (count le), ?_⟩
    rcases move with ⟨-, same, -⟩ | ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact same ▸ sched
    · exact sched
    · exact f.2.2.2.2.2.2.2.2.2.1 ▸ sched.apply cur p.newValue low high (f.2.2.2.2.2.2.2.2.2.1 ▸ fits) rate
/-- The three records written by `ApplyGovProposal` are valid, pairwise disjoint account data spans. -/
abbrev ApplyGeometry (cfg applied target : AccountView) : Prop :=
  SpanValid (dataPtr cfg) IncentiveConfig.size ∧ SpanValid (dataPtr applied) AppliedProposal.size ∧
  SpanValid (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr cfg) IncentiveConfig.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size
/-- The current epoch read by `ApplyGovProposal`. -/
abbrev currentEpoch (s : SvmState) (cfg : AccountView) : UInt64 :=
  (s.slot - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot) / (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots
theorem Kit.applyDeadline_toNat {endSlot delay epochLen : UInt64} (hadd : delay.toNat + 2 < 2 ^ 64)
    (hmul : (delay + 2).toNat * epochLen.toNat < 2 ^ 64)
    (hadd_1 : endSlot.toNat + ((delay + 2) * epochLen).toNat < 2 ^ 64) :
    endSlot.toNat + (delay.toNat + 2) * epochLen.toNat < 2 ^ 64 ∧
    (endSlot + (delay + 2) * epochLen).toNat = endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
  grind [MathAuto.toNat_add_eq, MathAuto.toNat_mul_eq]
/-- The grace-window rule in machine words, as `ApplyGovProposal` evaluates it. -/
abbrev GraceWord (s : SvmState) (cfg : AccountView) (activate : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  (activate = 0 ∨ activate ≠ currentEpoch s cfg) ∨
    (s.slot - c.genesisSlot) % c.epochLenSlots ≥ submitGraceSlots c.epochLenSlots
/-- What a successful `ApplyGovProposal` checked in `s` and wrote in `s'`. The replay marker sits at the canonical
    address of `["inca", cfg.key, prop.key]`, so a proposal has exactly one marker per distributor, and an added
    target sits at the canonical address of `["inct", cfg.key, prop.targetKey]`. The handler writes only the
    config, the marker and the target record, so by `WritesOnly.kept` every `EpochPool` and `ReceiptCheckpoint`
    is untouched. A weight change is the timelocked write `Sched.apply` on the target, a new target starts at
    weight zero, and a rate change is the same write on the config (`GovStep`). -/
abbrev Applied (s s' : SvmState) (cfg prop applied target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr prop)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr prop) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧ p.realm = c.govRealm ∧ p.passed = 1 ∧
  (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  p.newValue.toNat ≤ 10_000 ∧ cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat ∧
  AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr prop + GovProposal.targetKeyOff) 32) ∧
  (ApplyGeometry cfg applied target → (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    GovSafe c (IncentiveConfig.read s' (dataPtr cfg)) cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)] ∧
    0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ s.slot.toNat ∧
    (p.actionKind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0 ∧
      (SpanValid (dataPtr prop) GovProposal.size →
        spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size →
        spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size →
        spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size →
        (IncentiveTarget.read s' (dataPtr target)).receiptProgram = p.receiptProgram)) ∧
    (p.actionKind = 1 → GraceWord s cfg (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch) ∧
    (p.actionKind = 2 → GraceWord s cfg c.pendingMintActivateEpoch ∧
      IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target)))
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      Applied s s' cfg prop applied target progId := by
  refine ⟨by cpi_free, ?_⟩
  run_unfolded +split h [handleApplyGovProposal, applyAddTarget, applySetWeight, applyDeadlineSlot,
    promotable, checkRec, checkSized, checkPdaKey]
  rotate_left 3
  cases h
  all_goals
    try simp only [hF₂.slotEq] at *
    simp only [hF₁.slotEq] at *
    obtain ⟨hfit, heq⟩ := applyDeadline_toNat hadd hmul hadd_1
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq_8, hreq_10, hreq_11, hreq_12, hreq_15, UInt64.le_iff_toNat_le.mp hreq_17.1,
      UInt64.le_iff_toNat_le.mp hreq_17.2, hadd_2, hfit, heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_18,
      atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13,
      fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_14,
      fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ => ?_⟩
    have kept : IncentiveConfig.read s₁₈ (dataPtr v.2.1) = IncentiveConfig.read s (dataPtr v.2.1) := by
      svm_struct_update
    have keptR : s₈.readU64 (v.2.1.dataPtr + IncentiveConfig.weightReserveOff) =
        (IncentiveConfig.read s (dataPtr v.2.1)).weightReserve := by svm_struct_update
    have keptT : IncentiveTarget.read s₈ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    have step : GovStep (IncentiveConfig.read s (dataPtr v.2.1)) (IncentiveConfig.read s' (dataPtr v.2.1))
        (IncentiveTarget.read s (dataPtr target)) (GovProposal.read s (dataPtr prop)) (currentEpoch s v.2.1) := by
      refine .inr (.inl ⟨hc, UInt64.lt_iff_toNat_lt.mp hreq_24.1, UInt64.le_iff_toNat_le.mp hreq_24.2, ?_⟩)
      rw [hs₂₀, (IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1, hs₁₉,
        (IncentiveConfig.read_after_set_targetCount _ _ _ _ validCfg rfl).1, kept, keptR]
      rfl
    refine ⟨by svm_struct_update, step,
      govStep_safe step (UInt64.le_iff_toNat_le.mp hreq_17.1) hadd_2 (UInt64.le_iff_toNat_le.mp hreq_17.2),
      fun _ => Sched.mk.injEq _ _ _ _ _ _ ▸ ⟨by svm_struct_update, by svm_struct_update, by svm_struct_update⟩,
      fun k => absurd (hc.symm.trans k) (by decide), by close_writes_only hframe,
      UInt64.lt_iff_toNat_lt.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2,
      fun _ => ⟨(congrArg IncentiveTarget.magic keptT).symm.trans hreq_22, fun validProp _ _ djTarget => ?_⟩,
      fun k => absurd (hc.symm.trans k) (by decide), fun k => absurd (hc.symm.trans k) (by decide)⟩
    have copy := (copyPubkeyAt_spec validTarget (by decide) (spansDisjoint_sub_left validProp (by decide)
      (spansDisjoint_sub_left validTarget (by decide) djTarget).symm).symm
      (validProp.field_noWrap (off := GovProposal.receiptProgramOff) (w := 32) (by decide)).2.1 hcopy_4).1
    exact (by svm_struct_update : (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
      (IncentiveTarget.read s₁₃ (dataPtr target)).receiptProgram).trans (copy.trans (by svm_struct_update))
  all_goals refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
    hreq_8, hreq_10, hreq_11, hreq_12, hreq_14, UInt64.le_iff_toNat_le.mp hreq_16.1,
    UInt64.le_iff_toNat_le.mp hreq_16.2, hadd_2, hfit, heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, fun kind => absurd kind hc,
    fun ⟨validCfg, validApplied, validTarget, _, _, _⟩ => ?_⟩
  · have keptC7 : (IncentiveConfig.read s₇ (dataPtr v.2.1)).weightReserve =
        (IncentiveConfig.read s (dataPtr v.2.1)).weightReserve := by svm_struct_update
    have keptT : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    have hFin : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s₁₁ (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (v.2.1.dataPtr + IncentiveConfig.weightReserveOff) = _ from keptC7] at hs₁₂ hreq_24 hadd_3 hsub
    have hSum := MathAuto.toNat_sub_eq hsub ▸ MathAuto.toNat_add_eq hadd_3
    have keptC : IncentiveConfig.read s₁₁ (dataPtr v.2.1) = IncentiveConfig.read s (dataPtr v.2.1) := by
      svm_struct_update
    have hR : IncentiveConfig.read s' (dataPtr v.2.1) = _ :=
      hs₁₂ ▸ (IncentiveConfig.read_after_set_weightReserve _ _ s₁₁ _ validCfg rfl).1
    rw [keptC] at hR
    refine keptT ▸ ?_
    have step : GovStep (IncentiveConfig.read s (dataPtr v.2.1)) (IncentiveConfig.read s' (dataPtr v.2.1))
        (IncentiveTarget.read s₇ (dataPtr target)) (GovProposal.read s (dataPtr prop)) (currentEpoch s v.2.1) :=
      .inl ⟨hc_1, hR ▸ rfl, hR ▸ UInt64.le_iff_toNat_le.mp hreq_24, _, _, rfl, rfl, hsub, hR ▸ hSum⟩
    refine ⟨by svm_struct_update, step,
      govStep_safe step (UInt64.le_iff_toNat_le.mp hreq_16.1) hadd_2 (UInt64.le_iff_toNat_le.mp hreq_16.2),
      fun k => absurd k hc, fun _ => ?_,
      by close_writes_only hframe, UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2,
      fun k => absurd k hc, fun _ => hreq_23, fun k => absurd (hc_1.symm.trans k) (by decide)⟩
    rw [hFin, hs₁₁, (IncentiveTarget.read_after_set_pendingPropId _ _ _ _ validTarget rfl).1,
      hs₁₀, (IncentiveTarget.read_after_set_pendingActivateEpoch _ _ _ _ validTarget rfl).1,
      hs₉, (IncentiveTarget.read_after_set_pendingWeight _ _ _ _ validTarget rfl).1,
      hs₈, (IncentiveTarget.read_after_set_activeWeight _ _ s₇ _ validTarget rfl).1]
    rfl
  · have kept : IncentiveConfig.read s₇ (dataPtr v.2.1) = IncentiveConfig.read s (dataPtr v.2.1) := by svm_struct_update
    have step : GovStep (IncentiveConfig.read s (dataPtr v.2.1)) (IncentiveConfig.read s' (dataPtr v.2.1))
        (IncentiveTarget.read s (dataPtr target)) (GovProposal.read s (dataPtr prop)) (currentEpoch s v.2.1) := by
      refine .inr (.inr ⟨hc_2, ?_⟩)
      rw [hs₁₁, (IncentiveConfig.read_after_set_pendingMintPropId _ _ _ _ validCfg rfl).1,
        hs₁₀, (IncentiveConfig.read_after_set_pendingMintActivateEpoch _ _ _ _ validCfg rfl).1,
        hs₉, (IncentiveConfig.read_after_set_pendingMintBps _ _ _ _ validCfg rfl).1,
        hs₈, (IncentiveConfig.read_after_set_activeMintBps _ _ s₇ _ validCfg rfl).1, kept]
      rfl
    exact ⟨by svm_struct_update, step,
      govStep_safe step (UInt64.le_iff_toNat_le.mp hreq_16.1) hadd_2 (UInt64.le_iff_toNat_le.mp hreq_16.2),
      fun k => absurd k hc, fun k => absurd k hc_1, by close_writes_only hframe,
      UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2,
      fun k => absurd k hc, fun k => absurd k hc_1, fun _ => ⟨hreq_18, by svm_struct_update⟩⟩
theorem incentives_applyGov_before_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') : ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
        ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
          (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, -, -, -, -, deadlineLt, -⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  exact ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, deadlineLt⟩
/-- The machine-word grace rule is the natural-number `GraceRule` at the handler's current epoch. -/
theorem graceWord_rule {s : SvmState} {cfg : AccountView} {x : Sched}
    (started : (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat)
    (word : GraceWord s cfg x.activate) :
    (currentEpoch s cfg).toNat = (s.slot.toNat - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat) /
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    GraceRule x (currentEpoch s cfg) s.slot.toNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  refine ⟨by rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started],
    or_assoc.mp (word.imp_right fun closed => ?_)⟩
  rwa [ge_iff_le, UInt64.le_iff_toNat_le, submitGraceSlots_toNat, UInt64.toNat_mod,
    MathAuto.toNat_sub_eq started] at closed
/-- No open submission epoch is rewritten by governance, directly over the compiled `ApplyGovProposal`.
    Take any started epoch `e ≤ currentEpoch` that still accepts `SubmitReceipt` at the slot of the call
    (`nowSlot < claimOpenSlot(e)`). By `open_submission_epochs` that is the current epoch, or the previous one
    during its grace window. After the call, the mint rate in force at `e` and the weight in force at `e` of the
    target record are exactly what they were before the call, for every action kind. An `AddTarget` writes a
    record that was not a target before (`magic = 0`), so no receipt could be scored against it.
    Epochs after the current one have no pool yet (`InitEpochPool` needs `epoch = currentEpoch`), so no epoch
    that can take a submission ever has its `effValue` weight or rate changed by this instruction. -/
theorem incentives_no_open_epoch_rewrite (input : Ptr) (s s' : SvmState) (hLo : 249 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        let c := IncentiveConfig.read s (dataPtr cfg)
        let kind := (GovProposal.read s (dataPtr prop)).actionKind
        (kind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
        ∀ e : UInt64, e.toNat ≤ (currentEpoch s cfg).toNat →
          s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat →
          (currentEpoch s cfg).toNat ≤ e.toNat + 1 ∧ effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
            effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch e ∧
          (kind ≠ 0 → effValue (IncentiveTarget.read s' (dataPtr target)).activeWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch e =
            effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
              (IncentiveTarget.read s (dataPtr target)).pendingWeight
              (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch e)) := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, one, -, fits,
    -, -, -, -, post⟩ := incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun geo => ?_⟩
  obtain ⟨-, step, -, -, reweigh, -, pos, started, fresh, weightRule, rateRule⟩ := post geo
  refine ⟨fun k => (fresh k).1, fun e past open_ => ⟨?_, ?_⟩⟩
  · rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started]
    exact (open_submission_epochs pos started open_).1
  · rcases step with ⟨kind, same, -⟩ | ⟨kind, -, -, same⟩ | ⟨kind, same⟩
    · refine ⟨by rw [same], fun _ => ?_⟩
      obtain ⟨current, rule⟩ := graceWord_rule (x := weightOf (IncentiveTarget.read s (dataPtr target))) started
        (weightRule kind)
      exact (congrArg (Sched.inForce · e) (reweigh kind)).trans
        (Sched.apply_keeps_open_epoch one fits pos started current past open_ rule)
    · exact ⟨by rw [same], fun targeted => absurd kind targeted⟩
    · obtain ⟨rule2, keptT⟩ := rateRule kind
      obtain ⟨current, rule⟩ := graceWord_rule (x := rateOf (IncentiveConfig.read s (dataPtr cfg))) started rule2
      exact ⟨same ▸ Sched.apply_keeps_open_epoch one fits pos started current past open_ rule, fun _ => by rw [keptT]⟩
/-- A nonzero `forfeitPrev` needs a sixth account that signed and whose key is the receipt owner at `ownerKey`. -/
abbrev ForfeitSigned (s : SvmState) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : Prop :=
  forfeitPrev ≠ 0 → ∃ owner, nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr owner) = readPubkey s ownerKey
@[svm_symexec_rule]
theorem step_checkForfeit {β : Type} {n : UInt64} {receipt : AccountView} {ownerKey : Ptr} {forfeitPrev : UInt8}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (h : (checkForfeit n receipt ownerKey forfeitPrev >>= f) s = .ok r t) :
    ForfeitSigned s receipt ownerKey forfeitPrev ∧ f () s = .ok r t := by
  obtain ⟨u, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  unfold checkForfeit at run
  svm_symexec +split run
  all_goals cases hpost
  · exact ⟨fun _ => ⟨owner, hcursor, hreq_1, hreq_2⟩, rest⟩
  · exact ⟨fun live => (hc live).elim, rest⟩
/-- Score credited for `dt` uncounted slots: `floor(shares * dt / epochLen)`. -/
def receiptScoreNat (shares dt epochLen : Nat) : Nat := shares * dt / epochLen
/-- Once the watermark has advanced to `max(min(now, epochEnd), counted)`, a resubmission at the same slot
    finds zero uncounted slots, whatever the receipt start and epoch start. -/
theorem uncountedSlots_resubmit (start epochStart counted now epochEnd req : UInt64) :
    uncountedSlots start epochStart (maxU64 (minU64 now epochEnd) counted) now epochEnd req = 0 := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- Queued shares are excluded: the scored share count is `shares - pendingWithdrawShares`, floored at zero. -/
theorem activeShares_toNat (shares pending : UInt64) :
    (activeShares shares pending).toNat = shares.toNat - pending.toNat := by
  grind [activeShares, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le, UInt64.le_iff_toNat_le]
/-- Counted slots never reach past `min(now, epochEnd)`, and once a withdrawal was requested before the epoch
    ended (`req ≠ 0`, `req < epochEnd`) they never reach past the request slot. -/
theorem uncountedSlots_clipped (start epochStart counted now epochEnd req : UInt64) :
    (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
    (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      req.toNat - max (max start.toNat epochStart.toNat) counted.toNat) := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- No pool or checkpoint is touched by frame: an `EpochPool` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.pool_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e EpochPool.size) (apart : ∀ w ∈ written, spansDisjoint e EpochPool.size w.1 w.2) :
    EpochPool.read s' e = EpochPool.read s e := EpochPool.read_congr valid (only.kept valid apart)
/-- No fake receipt: what `SubmitReceipt` checked of the target and of the external receipt. The target is a
    program-owned record at the canonical address of `["inct", cfg.key, targetKey]`. The receipt is owned by the
    target's receipt program, has the exact size and live magic of its layout (so an uninitialized or closed
    receipt is rejected), and names the target's vault or pool key. -/
abbrev ReceiptGenuine (s : SvmState) (cfg target receipt : AccountView) (progId : Ptr) : Prop :=
  let t := IncentiveTarget.read s (dataPtr target)
  readPubkey s (ownerPtr target) = readPubkey s progId ∧ t.magic = INC_TARGET_MAGIC ∧
  t.cfg = readPubkey s (keyPtr cfg) ∧
  AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg) (dataPtr target + IncentiveTarget.targetKeyOff) 32 ∧
  readPubkey s (ownerPtr receipt) = t.receiptProgram ∧
  s.readU64 (receipt + ABI.accDataLenOffset) = (if t.targetKind = 0 then 152 else 136) ∧
  s.readU32 (dataPtr receipt + 0) = (if t.targetKind = 0 then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC) ∧
  readPubkey s (dataPtr receipt + if t.targetKind = 0 then 8 else 16) = t.targetKey
/-- What `SubmitReceipt` checked of an already initialized checkpoint: it belongs to this config, receipt and
    target, its epoch never moves backwards, it is unclaimed when it stays in its epoch, and moving it to a newer
    epoch with an unclaimed nonzero score needs `forfeitPrev = 1`. -/
abbrev CheckpointBound (s : SvmState) (cfg target pool chk receipt : AccountView) (forfeitPrev : UInt8) : Prop :=
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  k.magic ≠ 0 → k.magic = INC_CHK_MAGIC ∧ k.cfg = readPubkey s (keyPtr cfg) ∧
    k.receiptKey = readPubkey s (keyPtr receipt) ∧ k.target = readPubkey s (keyPtr target) ∧
    k.lastEpoch.toNat ≤ p.epoch.toNat ∧ (k.lastEpoch = p.epoch → k.hasClaimed = 0) ∧
    (k.lastEpoch ≠ p.epoch → k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ forfeitPrev = 1)
/-- What a successful `SubmitReceipt` read in `s` and wrote in `s'`. `prevCounted` is the watermark in force
    (zero for a fresh checkpoint) and `epochEnd` the first slot after the pool's epoch. The checkpoint sits at the
    canonical address of `["incc", cfg.key, receipt.key]`, so a receipt has exactly one checkpoint per
    distributor, and the submission ran strictly before `claimOpenSlot` of the pool's epoch. The credited score
    uses only the shares not queued for withdrawal and the slots clipped by `uncountedSlots`. A positive score
    advances the watermark past every credited slot. Zero score preserves the watermark and both score ledgers
    relative to the checkpoint's epoch-adjusted previous score. -/
abbrev Submitted (s s' : SvmState) (cfg target pool chk receipt : AccountView) (progId : Ptr) (forfeitPrev : UInt8) :
    Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let t := IncentiveTarget.read s (dataPtr target)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
  let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
  let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
    (s.readU64 (dataPtr receipt + 88))
  let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
    (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
  let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
  let prevScore := if k.magic = 0 ∨ k.lastEpoch < p.epoch then 0 else k.epochScore
  ReceiptGenuine s cfg target receipt progId ∧ p.cfg = readPubkey s (keyPtr cfg) ∧
  p.target = readPubkey s (keyPtr target) ∧ p.epochMintCap.toNat > 0 ∧
  s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ∧
  AtCanonicalPda s chk progId TAG_INC_CHK (keyPtr cfg) (keyPtr receipt) 32 ∧
  CheckpointBound s cfg target pool chk receipt forfeitPrev ∧
  ForfeitSigned s receipt (dataPtr receipt + if t.targetKind = 0 then 40 else 48) forfeitPrev ∧
  (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch = p.epoch ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot =
      (if delta > 0 then maxU64 (minU64 s.slot (epochStart + c.epochLenSlots)) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot.toNat ∧
    (EpochPool.read s' (dataPtr pool)).totalScore.toNat = p.totalScore.toNat +
      receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat ∧
    ((delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = prevScore ∧
      (EpochPool.read s' (dataPtr pool)).totalScore = p.totalScore) ∧
    (delta > 0 → ∀ start later req : UInt64,
      uncountedSlots start later (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot
        s.slot (epochStart + c.epochLenSlots) req = 0)) ∧
    (AboveStack (keyPtr target) 32 → spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target)))
/-- Every successful submission authenticates account five against the live receipt's stored owner. -/
theorem submitReceipt_requires_owner_signer (input : Ptr) (s s' : SvmState)
    (h : handleSubmitReceipt input s = .ok () s') : ∃ n cfg ix progId target pool chk receipt owner,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ n ≥ 6 ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
      s.readU8 owner = 255 ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr owner) = readPubkey s
        (dataPtr receipt + if (IncentiveTarget.read s (dataPtr target)).targetKind = 0 then 40 else 48) := by
  run_unfolded h [handleSubmitReceipt, claimOpenSlot, checkRec, checkSized]
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hreq_20, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, ?_, hreq_21, hreq_22⟩
  unfold AccountView.requireNonDup at hrequireNonDup_5
  svm_symexec hrequireNonDup_5
  assumption
theorem incentives_submitReceipt_readonly_and_anti_double_count (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧
      nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) := by
  run_unfolded h [handleSubmitReceipt, claimOpenSlot, checkRec, checkSized, checkPdaKey]
  simp only [hF₂.slotEq, hF₁.slotEq] at *
  have early := claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.lt_iff_toNat_lt.mp hreq_26
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    ⟨hreq_4, hreq_6, hkey, atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_23, hreq_14, hreq_16, hreq_17, hreq_18⟩,
    hkey_1, hkey_2, UInt64.lt_iff_toNat_lt.mp hreq_30,
    early, atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_24,
    fun live => by grind [ReceiptCheckpoint.read, EpochPool.read, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt],
    (fun _ => ⟨owner, hcursor_4, hreq_21, hreq_22⟩), fun validChk validPool disjoint => ?_⟩
  simp only [beq_iff_eq] at hs₁₂
  generalize mark : (if delta > 0 then maxU64 _ _ else _) = watermark at hs₁₂
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs₁₃
  generalize scoreMark : (if s.readU32 _ = 0 ∨ s.readU64 _ < s.readU64 _ then (0 : UInt64) else s.readU64 _) =
    previousScore at hs₁₃
  revert hmulDiv_2 hadd_4
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13 hreq_14
  have counted : (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = watermark := by svm_struct_update
  have total : (EpochPool.read s' (dataPtr pool)).totalScore =
      (EpochPool.read s (dataPtr pool)).totalScore + delta := by svm_struct_update
  have checkpointScore : (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = previousScore + delta := by
    svm_struct_update
  intro fits score
  rw [counted, total, ← mark]
  dsimp +instances only [IncentiveConfig.read, IncentiveTarget.read, EpochPool.read, ReceiptCheckpoint.read,
    receiptScoreNat] at checkpointScore ⊢
  simp only [MathAuto.toNat_add_eq fits, show delta > 0 ↔ delta.toNat > 0 from UInt64.lt_iff_toNat_lt, score]
  refine ⟨by close_writes_only hframe, by svm_struct_update, True.intro, by grind [maxU64_toNat], True.intro,
    ⟨fun zero => by grind [UInt64.toNat_inj, UInt64.add_zero],
      fun pos _ _ _ => by simp only [ite_eq_left pos, uncountedSlots_resubmit]⟩, fun above fromChk _ => ?_⟩
  have : SpanValid (keyPtr target) 32 := above
  exact (by svm_struct_update : (ReceiptCheckpoint.read s' (dataPtr chk)).target =
    (ReceiptCheckpoint.read s₈ (dataPtr chk)).target).trans ((copyPubkeyAt_spec validChk (by decide)
    (spansDisjoint_sub_left validChk (by decide) fromChk) (Nat.le_of_lt above.2) hcopy_1).1.trans
    (by svm_struct_update))
/-- What a successful `InitEpochPool` wrote: the pool cap is this target's share
    `targetCap = floor(epochBudget * targetWeight / 10_000)` of the effective emission of the pool's epoch (not the
    whole epoch budget), within the birth-frozen schedule, and nothing is minted yet. The pool's epoch is the
    current epoch, so the cap uses the rate in force while that epoch runs, which no governance write changes
    (`effValue_timelocked`), and a past epoch can never be opened later at a different rate. The pool sits at the
    canonical address of
    `["incp", target.key, epoch]`, so each target has exactly one pool per epoch. -/
abbrev PoolOpened (s s' : SvmState) (cfg target pool : AccountView) (ix progId : Ptr) : Prop :=
  let epoch := s.readU64 (ix + 1)
  let c := IncentiveConfig.read s (dataPtr cfg)
  let bps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch epoch
  let t := IncentiveTarget.read s (dataPtr target)
  let weight := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch
  let base := baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat epoch.toNat
  bps.toNat ≤ 10_000 ∧ base ≤ c.terminalEpochMint.toNat ∧ epoch = currentEpoch s cfg ∧
  AtCanonicalPda s pool progId TAG_INC_POOL (keyPtr target) (ix + 1) 8 ∧ (SpanValid (dataPtr pool) EpochPool.size →
    (EpochPool.read s' (dataPtr pool)).totalMinted = 0 ∧ (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat =
      base * bps.toNat / 10_000 * weight.toNat / 10_000 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat ≤ base ∧ (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (EpochPool.read s' (dataPtr pool)).target = readPubkey s (keyPtr target)))
theorem incentives_initEpochPool_cap_within_schedule (input : Ptr) (s s' : SvmState)
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      PoolOpened s s' cfg target pool ix.ptr progId := by
  run_unfolded h [handleInitEpochPool, checkRec, checkSized, checkPdaKey]
  have rate : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_14.2
  rw [baseEpochMint_toNat _ _ _ _ (UInt64.le_iff_toNat_le.mp hreq_14.1),
    show IncentivesModule.BPS_DEN.toNat = 10_000 from rfl] at hmulDiv_2
  rw [hF₁.slotEq] at hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    rate, Nat.min_le_left .., hreq_13, atCanonicalPda (len := 8) hF₁ hHi hderivePda hreq_10, fun validPool => ?_⟩
  have capEq : (EpochPool.read s' (dataPtr pool)).epochMintCap = targetCap := by svm_struct_update
  refine ⟨by svm_struct_update, capEq ▸ hmulDiv_2_1.trans (hmulDiv_2 ▸ rfl),
    capEq ▸ hmulDiv_2_1.symm ▸ Nat.le_trans (mul_bps_div_le (UInt64.le_iff_toNat_le.mp hreq_15))
      (hmulDiv_2.symm ▸ mul_bps_div_le rate),
    fun above apart => copied_key_at_entry validPool (by decide) apart above hHi hframe (fun x => by
      split_or_imp
      all_goals exact fun w => inSpan_of_field validPool (by decide) w) hcopy_1⟩
/-- Freeze before claim. A successful `SubmitReceipt` ran strictly before `claimOpenSlot` of its pool's epoch and
    a successful `ClaimEpoch` ran at or after it. For one schedule and epoch every accepted submission therefore
    precedes every claim: the target's `totalScore` cannot grow once claims are open, so all claimants of that
    target's pool share one per-target score denominator (other targets' pools have their own).
    The grace window `epochLen / 2` is at least one slot and shorter than an epoch once `epochLen ≥ 2`. -/
theorem incentives_submit_claim_disjoint_windows (input input' : Ptr) (s s' t t' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLo' : 49 ≤ t.stackSp.toNat)
    (hHi' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (submit : handleSubmitReceipt input s = .ok () s')
    (claim : handleClaimEpoch input' t = .ok () t') :
    ∃ n cfg ix progId target pool n' cfg' ix' progId' pool', parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      parseIxOnly input' t = .ok (n', cfg', ix', progId') t ∧ nextCursor cfg' t = .ok pool' t ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let c' := IncentiveConfig.read t (dataPtr cfg')
      let e := (EpochPool.read s (dataPtr pool)).epoch
      let e' := (EpochPool.read t (dataPtr pool')).epoch
      s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat ∧
      claimOpenSlotNat c'.genesisSlot.toNat c'.epochLenSlots.toNat e'.toNat ≤ t.slot.toNat ∧
      (c'.genesisSlot = c.genesisSlot → c'.epochLenSlots = c.epochLenSlots → e' = e → s.slot.toNat < t.slot.toNat) ∧
      (2 ≤ c.epochLenSlots.toNat → 1 ≤ c.epochLenSlots.toNat / 2 ∧ c.epochLenSlots.toNat / 2 < c.epochLenSlots.toNat ∧
        (submitGraceSlots c.epochLenSlots).toNat = c.epochLenSlots.toNat / 2) := by
  obtain ⟨n, cfg, ix, progId, target, pool, _, _, hp, h1, h2, _, _, _, _, _, _, early, _⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi submit
  obtain ⟨n', cfg', ix', progId', pool', _, _, _, _, hp', h1', _, _, _, _, _, _, _, _, _, _, late, _⟩ :=
    incentives_claimEpoch_strictly_bounded input' t t' hLo' hHi' claim
  refine ⟨n, cfg, ix, progId, target, pool, n', cfg', ix', progId', pool', hp, h1, h2, hp', h1', early, late,
    fun genesis len epoch => Nat.lt_of_lt_of_le early (genesis ▸ len ▸ epoch ▸ late :),
    fun two => ⟨by omega, by omega, submitGraceSlots_toNat _⟩⟩
/-- What a successful `InitIncentives` wrote: an empty target set, a target bound within `1 ..= 1024`, a delay of
    at least one epoch, epochs of at least two slots, the full emission rate and no pending rate. -/
abbrev Born (s' : SvmState) (cfg : AccountView) : Prop :=
  let c := IncentiveConfig.read s' (dataPtr cfg)
  c.targetCount = 0 ∧ 1 ≤ c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  c.activeMintBps = 10_000 ∧ 2 ≤ c.epochLenSlots.toNat ∧ c.pendingMintActivateEpoch = 0 ∧
  c.pendingMintBps = 0 ∧ c.weightReserve = 0
/-- What `InitIncentives` checked of the reward mint in `s` and stored in `s'`. The mint is a classic SPL mint
    account (owned by the pinned token program, `82` bytes, initialized). Its `mint_authority` is
    `COption::Some` (tag `1` at offset `0`) of the canonical program address of `["incm", cfg.key]` (key at offset
    `4`), so only this program's `ClaimEpoch` can mint. Its `freeze_authority` is `COption::None` (tag `0` at
    offset `46`), so no holder's token account can be frozen: a plain SPL mint, the kind `RewardModule` burns
    with `burnMode = 0`. The config stores exactly this mint's key. -/
abbrev MintBound (s s' : SvmState) (cfg mint tokProg : AccountView) (progId : Ptr) : Prop :=
  accKey s tokProg = splTokenProgId ∧ readPubkey s (ownerPtr mint) = readPubkey s (keyPtr tokProg) ∧
  s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ s.readU8 (dataPtr mint + 45) = 1 ∧
  s.readU32 (dataPtr mint + 0) = 1 ∧ s.readU32 (dataPtr mint + 46) = 0 ∧
  (AboveStack (keyPtr cfg) 32 → AboveStack progId 32 → AboveStack (dataPtr mint + 4) 32 →
    CanonicalPda s TAG_INC_MINT (keyPtr cfg) (keyPtr cfg) 0 progId (readPubkey s (dataPtr mint + 4))) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size →
    spansDisjoint (dataPtr cfg) IncentiveConfig.size (keyPtr mint) 32 → AboveStack (keyPtr mint) 32 →
    (IncentiveConfig.read s' (dataPtr cfg)).mint = readPubkey s (keyPtr mint))
private theorem init_spec {input : Ptr} {s s' : SvmState} (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId mint tokProg, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok mint s ∧ nextCursor mint s = .ok tokProg s ∧
      (SpanValid (dataPtr cfg) IncentiveConfig.size → Born s' cfg) ∧ MintBound s s' cfg mint tokProg progId := by
  run_unfolded h [handleInitIncentives, checkRec, checkSplMint]
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, mint, tokProg, hparse, hcursor, hcursor_1, fun _ => ?_,
    htokProg, hreq_6, hreq_7, hreq_8, hreq_13, hreq_9, fun aboveCfg aboveProg aboveAuth => ?_,
    fun valid apart aboveKey => ?_⟩
  · simp only [UInt64.le_iff_toNat_le] at hreq_11 hreq_12
    have hM : (IncentiveConfig.read s' v.2.1.dataPtr).maxTargets = s.readU64 (v.2.2.1.ptr + 41) := by svm_struct_update
    have hE : (IncentiveConfig.read s' v.2.1.dataPtr).epochLenSlots = s.readU64 (v.2.2.1.ptr + 25) := by
      svm_struct_update
    have hD : (IncentiveConfig.read s' v.2.1.dataPtr).activationDelayEpochs = s.readU64 (v.2.2.1.ptr + 33) := by
      svm_struct_update
    exact ⟨by svm_struct_update, hM ▸ hreq_12.1, hM ▸ hreq_12.2, hD ▸ hreq_11.2, by svm_struct_update,
      hE ▸ hreq_11.1, by svm_struct_update, by svm_struct_update, by svm_struct_update⟩
  · have found := hderivePda aboveCfg ⟨aboveCfg.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) aboveCfg.2⟩ aboveProg
    rwa [← hreq_14, input_pubkey_kept hF₁ hHi aboveAuth] at found
  · refine copied_key_at_entry valid (by decide) apart aboveKey hHi hframe (fun x => by
      split_or_imp
      all_goals exact fun w => inSpan_of_field valid (by decide) w) hcopy_2
theorem incentives_init_birth_bounds (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      (SpanValid (dataPtr cfg) IncentiveConfig.size → Born s' cfg) :=
  let ⟨n, cfg, ix, progId, _, _, hp, _, _, born, _⟩ := init_spec hLo hHi h
  ⟨n, cfg, ix, progId, hp, born⟩
/-- The receipt offsets read by `SubmitReceipt` are the live `PvReceipt` and `InsReceipt` layouts, including the
    queued-withdrawal fields at `88` and `112`, and neither live magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity : PercolatorVault.PvRecOff.size = 152 ∧ PercolatorVault.PvRecOff.vault = 8 ∧
    PercolatorVault.PvRecOff.owner = 40 ∧ PercolatorVault.PvRecOff.shares = 72 ∧
    PercolatorVault.PvRecOff.startSlot = 104 ∧ PercolatorVault.MAGIC_PVREC = VAULT_RECEIPT_MAGIC ∧
    InsuranceModule.InsRecOff.size = 136 ∧ InsuranceModule.InsRecOff.pool = 16 ∧
    InsuranceModule.InsRecOff.owner = 48 ∧ InsuranceModule.InsRecOff.shares = 8 ∧
    InsuranceModule.InsRecOff.startSlot = 104 ∧ InsuranceModule.MAGIC_INS_RECPT = INS_RECEIPT_MAGIC ∧
    PercolatorVault.PvRecOff.pendingWithdrawShares = 88 ∧ PercolatorVault.PvRecOff.withdrawRequestSlot = 112 ∧
    InsuranceModule.InsRecOff.pendingWithdrawShares = 88 ∧ InsuranceModule.InsRecOff.withdrawRequestSlot = 112 ∧
    VAULT_RECEIPT_MAGIC ≠ 0 ∧ VAULT_RECEIPT_MAGIC ≠ MAGIC_CLOSED ∧ INS_RECEIPT_MAGIC ≠ 0 ∧
    INS_RECEIPT_MAGIC ≠ MAGIC_CLOSED := by decide
/-- The only token-program CPI of the incentives program is the capped `MintTo` of `ClaimEpoch`, reached after a
    CPI-free prefix. Initialization, pool creation, receipt submission and governance application are CPI-free.
    `AllocRecord` invokes only the System program (`incentives_allocRecord_system_only_and_canonical_pda`). -/
theorem incentives_only_cpi_is_capped_mint (input : Ptr) :
    CpiHandlerFree (handleInitIncentives input) ∧ CpiHandlerFree (handleInitEpochPool input) ∧
    CpiHandlerFree (handleSubmitReceipt input) ∧ CpiHandlerFree (handleApplyGovProposal input) ∧
    CpiHandlerFree (claimPrefix input) ∧ handleClaimEpoch input = (claimPrefix input >>= fun a =>
      tokenMintToSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 TAG_INC_MINT a.2.2.2.2.2.1 a.2.2.2.2.2.2) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free, by cpi_free, rfl⟩
/-- Governance can at best reallocate weights among at most `maxTargets` targets or dial future emissions down.
    1. Compiled step: `ApplyGovProposal` is CPI-free (it cannot mint or move funds), writes only the config, the
       applied marker and the target record (`Applied`, so every `EpochPool` and `ReceiptCheckpoint` is
       untouched), keeps every birth-frozen field (`GovSafe`), and changes a rate or weight only by the
       timelocked write `Sched.apply` at `currentEpoch + activationDelayEpochs`.
    2. One write: every epoch before `cur + delay`, the current one included, reads the value that was in force at
       `cur`. A past epoch `e ≤ cur` reads exactly what it read before whenever its pending value was settled.
       `effValue_unsettled_past_epoch_can_change` shows that this side condition is needed, and
       `incentives_no_open_epoch_rewrite` shows the handler enforces it for every epoch still open to receipts.
    3. Any sequence of applied proposals: the frozen fields never change, the target count stays within
       `maxTargets`, and at every epoch `0 ≤ effectiveEpochMint ≤ baseEpochMint ≤ terminalEpochMint`. While all
       writes land within one delay window, every epoch before its end keeps its value.
    4. The same bound and timelock hold for the weight of any target. -/
theorem gov_at_best_future_tail_emissions_only :
    (∀ input s s', 249 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleApplyGovProposal input s = .ok () s' → CpiHandlerFree (handleApplyGovProposal input) ∧
        ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧
        nextCursor applied s = .ok target s ∧ Applied s s' cfg prop applied target progId) ∧
    (∀ (x : Sched) (cur delay next e : UInt64), cur.toNat + delay.toNat < 2 ^ 64 →
      (e.toNat < cur.toNat + delay.toNat → (x.apply cur delay next).inForce e = x.inForce cur) ∧
      (e.toNat ≤ cur.toNat → 1 ≤ delay.toNat →
        x.activate = 0 ∨ x.activate.toNat ≤ e.toNat ∨ cur.toNat < x.activate.toNat →
        (x.apply cur delay next).inForce e = x.inForce e)) ∧
    (∀ (lo hi : Nat) (c c' : IncentiveConfig), GovTrace lo hi c c' →
      Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
      (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 → ∀ e : UInt64,
        effectiveEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat
            ((rateOf c').inForce e).toNat e.toNat ≤
          baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ∧
        baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat e.toNat ≤
          c.terminalEpochMint.toNat) ∧ (hi ≤ lo + c.activationDelayEpochs.toNat → ∀ v : UInt64,
        (∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c).inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + c.activationDelayEpochs.toNat → (rateOf c').inForce e = v)) ∧
    (∀ (delay : UInt64) (lo hi : Nat) (x y : Sched), SchedTrace delay lo hi x y →
      (x.active.toNat ≤ 10_000 → x.pending.toNat ≤ 10_000 → ∀ e : UInt64, (y.inForce e).toNat ≤ 10_000) ∧
      (hi ≤ lo + delay.toNat → ∀ v : UInt64, (∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) →
        ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v)) := by
  refine ⟨incentives_applyGov_cpi_free_timelocked_and_schedule_immutable, fun x cur delay next e fits =>
    ⟨fun early => effValue_window fits early, fun past one settled =>
      Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past settled).symm⟩,
    fun lo hi c c' trace => ?_, fun delay lo hi x y trace =>
      ⟨fun ha hp => schedTrace_bounded trace ha hp, fun short v held => schedTrace_timelocked trace short held⟩⟩
  obtain ⟨frozen, count, sched⟩ := govTrace_safe trace
  exact ⟨frozen, count, fun ha hp e =>
    (incentives_effectiveEpochMint_bounded_and_zero_capable _ _ _ _ _).1 (schedTrace_bounded sched ha hp e),
    fun short v held => schedTrace_timelocked sched short held⟩
/-- Receipts cannot be faked or spent twice, directly over the compiled handlers.
    No fake receipt (`ReceiptGenuine` in `Submitted`): the target is a program-owned record at the canonical
    address of `["inct", cfg, targetKey]`, the receipt is owned by `target.receiptProgram`, has the exact size
    (`152` or `136`) and live magic of its layout, and names `target.targetKey`. By
    `incentives_receipt_layout_parity` a live magic is neither zero nor the closed-receipt tombstone.
    No double spend: the checkpoint sits at the canonical address of `["incc", cfg, receipt]`, the pool at that of
    `["incp", target.key, epoch]` (`PoolOpened`), and one key tuple has one canonical address. An existing checkpoint is
    bound to its config, receipt and target, `lastEpoch` never decreases, the counted-slot watermark only grows
    and a resubmission at the same or an earlier slot scores zero, only shares not queued for withdrawal score
    and only up to the request slot, `forfeitPrev ≠ 0` needs the receipt owner's signature (`ForfeitSigned`),
    and a claim needs `hasClaimed = 0` and sets it to `1` (`Claimed`). -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    (∀ input s s', 265 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleSubmitReceipt input s = .ok () s' → ∃ n cfg ix progId target pool chk receipt,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
        Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1))) ∧
    (∀ input s s', 49 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleClaimEpoch input s = .ok () s' → ∃ n cfg ix progId pool chk owner args mid,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok pool s ∧
        nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧ claimPrefix input s = .ok args mid ∧
        Claimed s mid cfg pool chk owner args.2.2.2.2.1) ∧
    (∀ input s s', 161 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleInitEpochPool input s = .ok () s' → ∃ n cfg ix progId target pool,
        parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok target s ∧
        nextCursor target s = .ok pool s ∧ PoolOpened s s' cfg target pool ix.ptr progId) ∧
    (∀ (s : SvmState) (tag : UInt32) (k1 k2 len pid : UInt64) (a b : Pubkey),
      CanonicalPda s tag k1 k2 len pid a → CanonicalPda s tag k1 k2 len pid b → a = b) ∧
    (∀ shares pending : UInt64, (activeShares shares pending).toNat = shares.toNat - pending.toNat) ∧
    (∀ start epochStart counted now epochEnd req : UInt64,
      (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
      (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
        req.toNat - max (max start.toNat epochStart.toNat) counted.toNat)) :=
  ⟨incentives_submitReceipt_readonly_and_anti_double_count, incentives_claimEpoch_strictly_bounded,
    incentives_initEpochPool_cap_within_schedule, fun _ _ _ _ _ _ _ _ => canonicalPda_unique, activeShares_toNat,
    uncountedSlots_clipped⟩
theorem incentives_init_checks_mint_and_freeze_auth (input : Ptr) (s s' : SvmState) (hLo : 145 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId mint tokProg, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok mint s ∧ nextCursor mint s = .ok tokProg s ∧ MintBound s s' cfg mint tokProg progId :=
  let ⟨n, cfg, ix, progId, mint, tokProg, hp, h1, h2, _, mb⟩ := init_spec hLo hHi h
  ⟨n, cfg, ix, progId, mint, tokProg, hp, h1, h2, mb⟩
/-- `AllocRecord` (op 5) checks the canonical record address and invokes only the System program, for each of
    the four record kinds: `0` epoch pool `["incp", target, epoch]` (8-byte second seed), `1` checkpoint
    `["incc", cfg, receipt]`, `2` applied marker `["inca", cfg, proposal]` and `3` target `["inct", cfg, targetKey]`.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `record` at that canonical
    address and writes no account data (`Allocated`). The rest of the instruction is `allocTail`: SDK `Transfer`,
    `Allocate` and `Assign` calls, and every invocation in the CPI trace names `sysProg.key`. No token-program
    call exists on this path, so it cannot `MintTo`, and by `WritesOnly.kept` no `IncentiveConfig` or `EpochPool`
    byte is written by the program. -/
theorem incentives_allocRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocRecord input s = .ok () s') : CpiHandlerFree (allocRecPrefix input) ∧
    handleAllocRecord input = (allocRecPrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) ∧
    ∃ n payer ix progId record sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok record s ∧ nextCursor record s = .ok sysProg s ∧
      allocRecPrefix input s = .ok args mid ∧ args.2.1 = record ∧ args.2.2.1 = sysProg ∧ s.readU8 (ix.ptr + 1) ≤ 3 ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Allocated s mid s' record sysProg progId TAG_INC_POOL (ix.ptr + 10) (ix.ptr + 42) 8) ∧
      (s.readU8 (ix.ptr + 1) = 1 →
        Allocated s mid s' record sysProg progId TAG_INC_CHK (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 2 →
        Allocated s mid s' record sysProg progId TAG_INC_APPLIED (ix.ptr + 10) (ix.ptr + 42) 32) ∧
      (s.readU8 (ix.ptr + 1) = 3 →
        Allocated s mid s' record sysProg progId TAG_INC_TARGET (ix.ptr + 10) (ix.ptr + 42) 32) := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold allocRecPrefix at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, ⟨⟩⟩ := (bind_ok_iff ..).mp pre
  have all := allocated hLo hHi alloc tail
  refine ⟨n, payer, ix, progId, record, sysProg, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, hreq_1,
    fun k => (k ▸ all :), fun k => (k ▸ all :), fun k => (k ▸ all :), fun k => (k ▸ all :)⟩
theorem incentives_drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : IncentivesModule.drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64) (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = IncentivesModule.DEAD_MAGIC ∧ s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold IncentivesModule.drainClosedAccount at h
  svm_symexec h
  have := hAccMagicDisj
  rw [← UInt64.add_zero (dataPtr acc)] at this hDestMagicDisj ⊢
  refine ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
abbrev IncentivesDrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
theorem incentives_closeReceiptCheckpoint_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 41 ≤ s.stackSp.toNat) (_hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseReceiptCheckpoint input s = .ok () s') : ∃ n cfg ix progId chk owner dest target pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok chk s ∧
      nextCursor chk s = .ok owner s ∧ nextCursor owner s = .ok dest s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).cfg = readPubkey s (keyPtr cfg) ∧
      (ReceiptCheckpoint.read s (dataPtr chk)).owner = readPubkey s (keyPtr owner) ∧
      claimOpenSlotNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat
        (ReceiptCheckpoint.read s (dataPtr chk)).lastEpoch.toNat ≤ s.slot.toNat ∧
      ((ReceiptCheckpoint.read s (dataPtr chk)).hasClaimed = 1 ∨
        (ReceiptCheckpoint.read s (dataPtr chk)).epochScore = 0 ∨
        (if 2 ≤ ix.len.toNat then s.readU8 (ix.ptr + 1) else 0) = 1) ∧
      IncentivesDrainTargetChoice pre owner dest target 2 ∧ (SpanValid (dataPtr chk) ReceiptCheckpoint.size →
        (ReceiptCheckpoint.read pre (dataPtr chk)).epochScore = 0 ∧
        (ReceiptCheckpoint.read pre (dataPtr chk)).hasClaimed = 0) ∧
      IncentivesModule.drainClosedAccount chk target pre = .ok () s' := by
  run_unfolded +split h [handleCloseReceiptCheckpoint, claimOpenSlot, checkRec, IncentivesModule.resolveDrainDest]
  all_goals
    exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, s₃, hparse, hcursor, hcursor_1, hcursor_2, hreq_8, hkey,
      hkey_1, claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.le_iff_toNat_le.mp hreq_9,
      (or_assoc.mp hreq_10).imp_right (.imp_right fun forfeit => by
        first | cases forfeit | simpa [show 2 ≤ _ from UInt64.le_iff_toNat_le.mp hc] using forfeit),
      by first | exact .inl rfl | exact .inr rfl, fun valid => ⟨by svm_struct_update, by svm_struct_update⟩, h⟩
theorem incentives_closeReceiptCheckpoint_later_slots_cannot_resubmit_last_epoch
    (inputClose inputSub : Ptr) (sClose sClose' sSub sSub' : SvmState)
    (hLoClose : 41 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoSub : 265 ≤ sSub.stackSp.toNat) (hHiSub : sSub.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseReceiptCheckpoint inputClose sClose = .ok () sClose')
    (sub : handleSubmitReceipt inputSub sSub = .ok () sSub') :
    ∃ nClose cfgClose ixClose progIdClose chkClose ownerClose destClose
      nSub cfgSub ixSub progIdSub targetSub poolSub chkSub receiptSub,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok chkClose sClose ∧ nextCursor chkClose sClose = .ok ownerClose sClose ∧
      nextCursor ownerClose sClose = .ok destClose sClose ∧
      parseIxOnly inputSub sSub = .ok (nSub, cfgSub, ixSub, progIdSub) sSub ∧
      nextCursor cfgSub sSub = .ok targetSub sSub ∧ nextCursor targetSub sSub = .ok poolSub sSub ∧
      nextCursor poolSub sSub = .ok chkSub sSub ∧ nextCursor chkSub sSub = .ok receiptSub sSub ∧
      (sClose.slot.toNat ≤ sSub.slot.toNat → (IncentiveConfig.read sClose (dataPtr cfgClose)).genesisSlot =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).genesisSlot →
        (IncentiveConfig.read sClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sSub (dataPtr cfgSub)).epochLenSlots →
        (ReceiptCheckpoint.read sClose (dataPtr chkClose)).lastEpoch = (EpochPool.read sSub (dataPtr poolSub)).epoch →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, -, -, -, hCloseLate, -⟩ :=
    incentives_closeReceiptCheckpoint_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨_, _, _, _, _, _, _, _, hpSub, hs1, hs2, hs3, hs4, -, -, -, -, hSubEarly, -⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count inputSub sSub sSub' hLoSub hHiSub sub
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hpSub, hs1, hs2, hs3, hs4,
    fun hLater gEq lEq eEq => by grind⟩
theorem incentives_closeAppliedProposal_drains_after_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseAppliedProposal input s = .ok () s') : ∃ n cfg ix progId prop applied dest entry pre,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧ readPubkey s (ownerPtr prop) =
        readPubkey s (dataPtr cfg + IncentiveConfig.govProgramOff) ∧
      s.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
      s.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC ∧
      readPubkey s (dataPtr prop + GovProposal.realmOff) = readPubkey s (dataPtr cfg + IncentiveConfig.govRealmOff) ∧
      readPubkey s (dataPtr applied + AppliedProposal.cfgOff) = readPubkey s (keyPtr cfg) ∧
      AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
      (AppliedProposal.read entry (dataPtr applied)).proposalId = (GovProposal.read entry (dataPtr prop)).proposalId ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
      (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat +
          ((IncentiveConfig.read entry (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
            (IncentiveConfig.read entry (dataPtr cfg)).epochLenSlots.toNat ≤ entry.slot.toNat ∧
      (SpanValid (dataPtr applied) AppliedProposal.size → (AppliedProposal.read pre (dataPtr applied)).applied = 0) ∧
      IncentivesModule.drainClosedAccount applied dest pre = .ok () s' := by
  run_unfolded h [handleCloseAppliedProposal, applyDeadlineSlot, checkRec, checkPdaKey]
  have fit := applyDeadline_toNat hadd hmul hadd_1
  exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, s₁, s₃, hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_8,
    hreq_9, hreq_10, hreq_11, hreq_12, atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, hreq_14, fit.1,
    fit.2 ▸ UInt64.le_iff_toNat_le.mp hreq_15, fun valid => by svm_struct_update, h⟩
theorem incentives_closeAppliedProposal_later_slots_cannot_reapply
    (inputClose inputApp : Ptr) (sClose sClose' sApp sApp' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoApp : 249 ≤ sApp.stackSp.toNat) (hHiApp : sApp.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseAppliedProposal inputClose sClose = .ok () sClose')
    (app : handleApplyGovProposal inputApp sApp = .ok () sApp') :
    ∃ nClose cfgClose ixClose progIdClose propClose appliedClose destClose entryClose
      nApp cfgApp ixApp progIdApp propApp appliedApp targetApp,
      parseIxOnly inputClose sClose = .ok (nClose, cfgClose, ixClose, progIdClose) sClose ∧
      nextCursor cfgClose sClose = .ok propClose sClose ∧ nextCursor propClose sClose = .ok appliedClose sClose ∧
      nextCursor appliedClose sClose = .ok destClose sClose ∧ SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputApp sApp = .ok (nApp, cfgApp, ixApp, progIdApp) sApp ∧
      nextCursor cfgApp sApp = .ok propApp sApp ∧ nextCursor propApp sApp = .ok appliedApp sApp ∧
      nextCursor appliedApp sApp = .ok targetApp sApp ∧ (sClose.slot.toNat ≤ sApp.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sApp (dataPtr propApp)).votingEndSlot →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).activationDelayEpochs =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).activationDelayEpochs →
        (IncentiveConfig.read entryClose (dataPtr cfgClose)).epochLenSlots =
          (IncentiveConfig.read sApp (dataPtr cfgApp)).epochLenSlots → False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, -, -, -, -, hCloseLate, -⟩ :=
    incentives_closeAppliedProposal_drains_after_deadline inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨_, _, _, _, _, _, _, hpApp, ha1, ha2, ha3, hAppEarly⟩ :=
    incentives_applyGov_before_deadline inputApp sApp sApp' hLoApp hHiApp app
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpApp, ha1, ha2, ha3,
    fun hLater sEnd sDelay sLen => by grind [hEntryClose.slotEq]⟩
/-- User story: governance reaches future emissions only. It cannot mint, move funds, change the frozen curve or
    lift any epoch above it, a new value is not in force before `currentEpoch + delay`
    (`gov_at_best_future_tail_emissions_only`), and no epoch that still accepts receipts has its weight or rate
    rewritten (`incentives_no_open_epoch_rewrite`). -/
story_theorem story_gov_future_emissions_only := gov_at_best_future_tail_emissions_only ∧
  incentives_no_open_epoch_rewrite
/-- User story: issuance is strictly capped. A pool opens only during its own epoch with a cap inside the
    birth-frozen schedule, a claim keeps the pool within that cap, any sequence of claims mints at most the summed
    schedule, the mint's only authority is this program's address and it has no freeze authority, the only token
    CPI is the capped `MintTo`, and record allocation calls only the System program. -/
story_theorem story_incentives_issuance_strictly_capped := incentives_initEpochPool_cap_within_schedule ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_cumulative_issuance_bounded ∧
  incentives_init_checks_mint_and_freeze_auth ∧ incentives_only_cpi_is_capped_mint ∧
  incentives_allocRecord_system_only_and_canonical_pda
/-- User story: earning needs no close or move of a position, and the split is fair. `SubmitReceipt` reads the
    live receipt and writes only the checkpoint and the pool, every submission of an epoch precedes every claim of
    it so all claimants of a target's pool share that target's score denominator (the pool pays at most
    `targetCap = floor(epochBudget * targetWeight / 10_000)`), and governance cannot change the weight or rate of
    an epoch that still accepts receipts. -/
story_theorem story_incentives_no_close_and_fair_split := incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_submit_claim_disjoint_windows ∧ incentives_no_open_epoch_rewrite
/-- User story: no fake receipt and no receipt spent twice, over the compiled handlers and the live receipt
    layouts. -/
story_theorem story_incentives_no_fake_or_double_spend_receipt := incentives_receipt_no_fake_and_no_double_spend ∧
  incentives_receipt_layout_parity
/-- Canceling a pending change (`pending := 0, activate := 0`) before it activates (`cur < activate`)
    preserves every current and past epoch (`e ≤ cur`) and eliminates the pending change for all future
    epochs (`activate ≤ e`), leaving `active` in force everywhere while keeping it bounded by `10_000`. -/
theorem effValue_veto_pending {active pending activate cur e : UInt64}
    (hpend : cur.toNat < activate.toNat) (hact : active.toNat ≤ 10_000) : effValue active 0 0 e = active ∧
    (e.toNat ≤ cur.toNat → effValue active 0 0 e = effValue active pending activate e) ∧
    (activate.toNat ≤ e.toNat → effValue active 0 0 e = active) ∧ (effValue active 0 0 e).toNat ≤ 10_000 := by
  grind [effValue, UInt64.le_iff_toNat_le]
/-- A vetoed proposal (`passed = 2`) can never pass `ApplyGovProposal`. -/
theorem incentives_applyGov_rejects_vetoed {input : Ptr} {s s' : SvmState}
    {n : UInt64} {cfg prop : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s) (hc : nextCursor cfg s = .ok prop s)
    (hveto : (GovProposal.read s (dataPtr prop)).passed = 2) : handleApplyGovProposal input s ≠ .ok () s' := by
  intro h
  obtain ⟨-, _, _, _, _, prop', _, _, hp', hc', -, -, hApplied⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  cases hp'.symm.trans hp
  cases hc'.symm.trans hc
  exact absurd (hveto.symm.trans hApplied.2.2.2.1) (by decide)
/-- Releasing a target's pending reservation restores its active bound. -/
abbrev vetoWeightReserve (c : IncentiveConfig) (t : IncentiveTarget) : UInt64 :=
  let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
  c.weightReserve - oldBound + t.activeWeight
/-- What a successful `VetoPendingActivation` checked in `s` and wrote in `s'`. -/
abbrev VetoPending (s s' : SvmState) (cfg origProp target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr origProp)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr origProp) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧ p.realm = c.govRealm ∧ p.passed = 2 ∧
  0 < c.epochLenSlots.toNat ∧ c.genesisSlot.toNat ≤ s.slot.toNat ∧
  (p.actionKind = 2 ∨ p.actionKind = 0 ∨ p.actionKind = 1) ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr origProp + GovProposal.targetKeyOff) 32) ∧
  (p.actionKind = 1 → AboveStack (keyPtr target) 32 → AboveStack (dataPtr origProp + GovProposal.targetKeyOff) 32 →
    readPubkey s (keyPtr target) = p.targetKey) ∧
  (SpanValid (dataPtr cfg) IncentiveConfig.size → SpanValid (dataPtr target) IncentiveTarget.size →
    spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size →
    let c' := IncentiveConfig.read s' (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let t' := IncentiveTarget.read s' (dataPtr target)
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr target, IncentiveTarget.size)] ∧ Frozen c c' ∧
    (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    (c.activeMintBps.toNat ≤ 10_000 → c.pendingMintBps.toNat ≤ 10_000 →
      (c'.activeMintBps.toNat ≤ 10_000 ∧ c'.pendingMintBps.toNat ≤ 10_000 ∧
        ∀ e : UInt64, (effValue c'.activeMintBps c'.pendingMintBps
          c'.pendingMintActivateEpoch e).toNat ≤ 10_000)) ∧
    (p.actionKind = 2 → cur.toNat < c.pendingMintActivateEpoch.toNat ∧ c.pendingMintPropId = p.proposalId ∧
      c' = { c with
        pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } ∧
      t' = t ∧ ∀ e : UInt64, effValue c'.activeMintBps c'.pendingMintBps
        c'.pendingMintActivateEpoch e = c.activeMintBps) ∧
    (p.actionKind = 0 → cur.toNat < t.pendingActivateEpoch.toNat ∧ t.pendingPropId = p.proposalId ∧
      t.activeWeight = 0 ∧ 0 < c.targetCount.toNat ∧ c' = { c with
        targetCount := c.targetCount - 1
        weightReserve := vetoWeightReserve c t } ∧
      t' = { t with
        magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = 0) ∧
    (p.actionKind = 1 → cur.toNat < t.pendingActivateEpoch.toNat ∧ t.pendingPropId = p.proposalId ∧
      c' = { c with weightReserve := vetoWeightReserve c t } ∧
      t' = { t with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
      ∀ e : UInt64, effValue t'.activeWeight t'.pendingWeight
        t'.pendingActivateEpoch e = t.activeWeight))
local macro "kindNe " h:ident : term => `(fun k => absurd (k.symm.trans $h) (by decide))
theorem incentives_vetoPendingActivation_spec (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    CpiHandlerFree (handleVetoPendingActivation input) ∧ ∃ n cfg ix progId origProp target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok origProp s ∧ nextCursor origProp s = .ok target s ∧
      VetoPending s s' cfg origProp target progId := by
  refine ⟨by cpi_free, ?_⟩
  run_unfolded +split h [handleVetoPendingActivation, checkRec, checkPdaKey]
  rotate_left 3
  cases h
  all_goals refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
    hreq_5, hreq_7, hreq_8, hreq_9, UInt64.lt_iff_toNat_lt.mp hreq_10.1, UInt64.le_iff_toNat_le.mp hreq_10.2, ?_⟩
  · refine ⟨.inl hc, kindNe hc, kindNe hc, fun validCfg validTarget apart => ?_⟩
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 } := by svm_struct_update
    have hc₁ := IncentiveConfig.read_congr validCfg fun x hx =>
      input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))
    refine ⟨by close_writes_only hframe, hc' ▸ frozen_refl _, fun hle => hc' ▸ hle,
      fun ha _ => ⟨hc' ▸ ha, hc' ▸ Nat.zero_le _, fun e => by simpa [hc', effValue] using ha⟩,
      fun _ => ⟨congrArg IncentiveConfig.pendingMintActivateEpoch hc₁ ▸ UInt64.lt_iff_toNat_lt.mp hreq_11,
        (congrArg IncentiveConfig.pendingMintPropId hc₁).symm.trans hreq_12, hc', by svm_struct_update,
        fun e => by simp [hc', effValue]⟩, kindNe hc, kindNe hc⟩
  · refine ⟨.inr (.inl hc_2), fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda hreq_15,
      kindNe hc_2, fun validCfg validTarget apart => ?_⟩
    have hc₂ := IncentiveConfig.read_congr validCfg fun x hx =>
      input_mem_kept (hF₁.trans_same hF₂) hHi x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))
    have ht₂ := IncentiveTarget.read_congr validTarget fun x hx =>
      input_mem_kept (hF₁.trans_same hF₂) hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    rw [show s₂.readU64 (v.2.1.dataPtr + IncentiveConfig.targetCountOff) = _ from
      congrArg IncentiveConfig.targetCount hc₂] at hsub
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        targetCount := (IncentiveConfig.read s (dataPtr v.2.1)).targetCount - 1
        weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
          (IncentiveTarget.read s (dataPtr target)) } := hc₂ ▸ ht₂ ▸ by svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) = { IncentiveTarget.read s (dataPtr target) with
        magic := 0, pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by svm_struct_update
    have hzeroW := (congrArg IncentiveTarget.activeWeight ht₂).symm.trans hreq_18
    refine ⟨by close_writes_only hframe, hc' ▸ frozen_refl _,
      fun hle => hc' ▸ Nat.le_trans (MathAuto.toNat_sub_eq (b := 1) hsub ▸ Nat.sub_le _ _) hle,
      fun ha hp => hc' ▸ ⟨ha, hp, fun _ => effValue_le (bound := 10_000) ha hp⟩, kindNe hc_2,
      fun _ => ⟨congrArg IncentiveTarget.pendingActivateEpoch ht₂ ▸ UInt64.lt_iff_toNat_lt.mp hreq_16,
        (congrArg IncentiveTarget.pendingPropId ht₂).symm.trans hreq_17, hzeroW,
        Nat.lt_of_lt_of_le (by decide) hsub, hc', ht', fun e => by simp [ht', effValue, hzeroW]⟩, kindNe hc_2⟩
  · have hk1 : (GovProposal.read s (dataPtr origProp)).actionKind = 1 := hc_1.resolve_left hc_2
    refine ⟨.inr (.inr hk1), kindNe hk1, fun _ aboveTgt aboveProp =>
      (input_pubkey_kept hF₁ hHi aboveTgt).symm.trans (hreq_15.trans (input_pubkey_kept hF₁ hHi aboveProp)),
      fun validCfg validTarget apart => ?_⟩
    have hc₁ := IncentiveConfig.read_congr validCfg fun x hx =>
      input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validCfg.1 hx.1))
    have ht₁ := IncentiveTarget.read_congr validTarget fun x hx =>
      input_mem_kept hF₁ hHi x (Nat.not_lt_of_ge (Nat.le_trans validTarget.1 hx.1))
    have hc' : IncentiveConfig.read s' (dataPtr v.2.1) = { IncentiveConfig.read s (dataPtr v.2.1) with
        weightReserve := vetoWeightReserve (IncentiveConfig.read s (dataPtr v.2.1))
          (IncentiveTarget.read s (dataPtr target)) } := hc₁ ▸ ht₁ ▸ by svm_struct_update
    have ht' : IncentiveTarget.read s' (dataPtr target) = { IncentiveTarget.read s (dataPtr target) with
        pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } := by svm_struct_update
    refine ⟨by close_writes_only hframe, hc' ▸ frozen_refl _, fun hle => hc' ▸ hle,
      fun ha hp => hc' ▸ ⟨ha, hp, fun _ => effValue_le (bound := 10_000) ha hp⟩, kindNe hk1, kindNe hk1,
      fun _ => ⟨congrArg IncentiveTarget.pendingActivateEpoch ht₁ ▸ UInt64.lt_iff_toNat_lt.mp hreq_16,
        (congrArg IncentiveTarget.pendingPropId ht₁).symm.trans hreq_17, hc', ht', fun e => by simp [ht', effValue]⟩⟩
/-- User story: why a 51% governance attack only hurts itself. Governance holds no custody, mint, or freeze
    authority and is strictly limited to future tail emissions (`gov_at_best_future_tail_emissions_only`,
    `gov_no_mint_authority_or_treasury`, `incentives_only_cpi_is_capped_mint`), every voter's stake stays
    locked in full-reserve non-custodial escrow until `votingEndSlot` (`gov_participation_risk_free`,
    `gov_escrow_solvency_trace`), and any pending proposal can be vetoed before activation by a strict
    `50% + 1 + ε` counter-vote (`gov_veto_requires_strict_veto_majority_and_window`,
    `incentives_vetoPendingActivation_spec`, `effValue_veto_pending`). -/
story_theorem gov_51pct_bounded_to_future_emissions_and_locked_stake :=
  gov_at_best_future_tail_emissions_only ∧ gov_no_mint_authority_or_treasury ∧
  incentives_only_cpi_is_capped_mint ∧ gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  gov_veto_requires_strict_veto_majority_and_window ∧ incentives_vetoPendingActivation_spec ∧ effValue_veto_pending
/-- Smooth warm-up: epoch 0 starts at `init` (when `init ≤ terminal`) and each epoch rises by at most `ramp`,
    both in `Nat` and in the compiled `baseEpochMint`. -/
theorem incentives_warmup_epoch0_and_step_bound (init ramp terminal : Nat) (hInit : init ≤ terminal) :
    baseEpochMintNat init ramp terminal 0 = init ∧
    (∀ e, baseEpochMintNat init ramp terminal (e + 1) ≤ baseEpochMintNat init ramp terminal e + ramp) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat → (baseEpochMint i r t 0).toNat = i.toNat ∧
      (baseEpochMint i r t (e + 1)).toNat ≤ (baseEpochMint i r t e).toNat + r.toNat := by
  refine ⟨by grind [baseEpochMintNat], fun e => by grind [baseEpochMintNat], fun i r t e hLe => ?_⟩
  grind [baseEpochMint_toNat, baseEpochMintNat,
    Nat.mul_le_mul_right r.toNat (UInt64.toNat_add e 1 ▸ Nat.mod_le (e.toNat + 1) (2 ^ 64))]
/-- A target owns its cap and its receipt denominator. Other targets' receipts are excluded. -/
def isolatedTargetScore (target : Nat) (receipts : List (Nat × Nat)) : Nat :=
  ((receipts.filter (fun r => r.1 == target)).map Prod.snd).sum
def targetEpochCapNat (budget weight : Nat) : Nat := budget * weight / 10_000
/-- Appending arbitrarily inflated shares of another target changes neither this target's denominator
    nor its cap nor any payout. This quantifies over the other target's complete receipt history. -/
theorem incentives_cross_target_cap_isolated (a b budget weight score : Nat)
    (receipts inflated : List (Nat × Nat)) (different : b ≠ a) (foreign : ∀ r ∈ inflated, r.1 = b) :
    let cap := targetEpochCapNat budget weight
    isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts ∧
    (cap, score * cap / isolatedTargetScore a (receipts ++ inflated)) =
      (cap, score * cap / isolatedTargetScore a receipts) := by
  have empty : inflated.filter (fun r => r.1 == a) = [] := List.filter_eq_nil_iff.mpr (by grind)
  simp only [isolatedTargetScore, List.filter_append, empty, List.append_nil, and_self]
theorem Kit.sum_map_le {α : Type} (keys : List α) {f g : α → Nat} (le : ∀ t ∈ keys, f t ≤ g t) :
    (keys.map f).sum ≤ (keys.map g).sum := by induction keys with grind
private theorem targetCaps_mul_le (budget : Nat) (weights : List Nat) :
    (weights.map (targetEpochCapNat budget)).sum * 10_000 ≤ budget * weights.sum := by
  induction weights with grind [targetEpochCapNat, Nat.mul_add]
/-- Flooring each target's slice conserves the global budget, which itself stays below the base curve. -/
theorem incentives_global_epoch_cap_conserved (init ramp terminal bps epoch : Nat) (weights : List Nat)
    (weightBound : weights.sum ≤ 10_000) (rateBound : bps ≤ 10_000) :
    let base := baseEpochMintNat init ramp terminal epoch
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ base := by
  have total := targetCaps_mul_le (effectiveEpochMintNat init ramp terminal bps epoch) weights
  have bound := Nat.mul_le_mul_left (effectiveEpochMintNat init ramp terminal bps epoch) weightBound
  exact ⟨by omega, mul_bps_div_le rateBound⟩
/-- Every epoch's selectable weight fits its stored reservation, including epochs before activation. -/
theorem incentives_effective_weight_le_reservation (active pending activate epoch : UInt64) :
    (effValue active pending activate epoch).toNat ≤ (targetWeightBound active pending activate).toNat := by
  grind [effValue, targetWeightBound]
/-- Summing effective weights cannot exceed the sum of reservations. -/
theorem incentives_effective_weights_le_reserve (targets : List IncentiveTarget) (epoch : UInt64) :
    (targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).sum ≤
      (targets.map (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum :=
  sum_map_le targets fun _ _ => incentives_effective_weight_le_reservation ..
/-- The reservation invariant implies the global cap for the actual target schedules at every epoch. -/
theorem incentives_reserved_global_epoch_cap (targets : List IncentiveTarget) (epoch : UInt64)
    (init ramp terminal bps : Nat) (reserve : Nat) (accounted : (targets.map
      (fun t => (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat)).sum = reserve)
    (reserved : reserve ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    ((targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)).map
      (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  exact incentives_global_epoch_cap_conserved _ _ _ _ _ _
    (Nat.le_trans (incentives_effective_weights_le_reserve targets epoch) (accounted ▸ reserved)) rate
/-- Registry schedules are the target records whose reservation fields the handlers update. -/
abbrev TargetSchedule := IncentiveTarget
def scheduleBound (t : TargetSchedule) : Nat :=
  (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat
def sumBounds (targets : List TargetSchedule) : Nat := (targets.map scheduleBound).sum
/-- Exact reservation accounting, together with the checked global basis-point bound. -/
def TargetRegistryInv (cfgReserve : Nat) (targets : List TargetSchedule) : Prop :=
  cfgReserve = sumBounds targets ∧ cfgReserve ≤ BPS_DEN.toNat
/-- Checked transitions mirror genesis insertion, AddTarget, SetWeight, and both target veto actions.
    Permutation lets any registered target be selected without assuming a particular registry order. -/
inductive RegistryStep : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | genesis (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.pendingWeight = 0 → t.pendingActivateEpoch = 0 → r + t.activeWeight.toNat ≤ BPS_DEN.toNat →
      RegistryStep r ts (r + t.activeWeight.toNat) (t :: ts)
  | addTarget (r : Nat) (ts : List TargetSchedule) (t : TargetSchedule) :
      t.activeWeight = 0 → t.pendingActivateEpoch ≠ 0 →
      r + scheduleBound t ≤ BPS_DEN.toNat → RegistryStep r ts (r + scheduleBound t) (t :: ts)
  | setWeight (r : Nat) (ts : List TargetSchedule) (old next : TargetSchedule) :
      scheduleBound old ≤ r → r - scheduleBound old + scheduleBound next ≤ BPS_DEN.toNat →
      RegistryStep r (old :: ts) (r - scheduleBound old + scheduleBound next) (next :: ts)
  | vetoAdd (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      old.activeWeight = 0 → scheduleBound old ≤ r → RegistryStep r (old :: ts) (r - scheduleBound old) ts
  | vetoWeight (r : Nat) (ts : List TargetSchedule) (old : TargetSchedule) :
      scheduleBound old ≤ r → RegistryStep r (old :: ts) (r - scheduleBound old + old.activeWeight.toNat)
        ({ old with pendingWeight := 0, pendingActivateEpoch := 0 } :: ts)
  | reorder (r : Nat) (ts us : List TargetSchedule) : ts.Perm us → RegistryStep r ts r us
theorem incentives_registry_empty : TargetRegistryInv 0 [] := ⟨rfl, by decide⟩
/-- Every checked registry operation preserves exact accounting and the global bound. -/
theorem incentives_registry_step_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (step : RegistryStep r ts r' us) : TargetRegistryInv r' us := by
  cases step with
  | reorder ts us perm => exact ⟨inv.1.trans (perm.map _).sum_nat, inv.2⟩
  | _ => grind [TargetRegistryInv, sumBounds, scheduleBound, targetWeightBound]
inductive RegistryTrace : Nat → List TargetSchedule → Nat → List TargetSchedule → Prop
  | start (r : Nat) (ts : List TargetSchedule) : RegistryTrace r ts r ts
  | step {r r' r'' : Nat} {ts us vs : List TargetSchedule} :
      RegistryTrace r ts r' us → RegistryStep r' us r'' vs → RegistryTrace r ts r'' vs
theorem incentives_registry_trace_preserved {r r' : Nat} {ts us : List TargetSchedule}
    (inv : TargetRegistryInv r ts) (trace : RegistryTrace r ts r' us) : TargetRegistryInv r' us := match trace with
  | .start .. => inv
  | .step tr move => incentives_registry_step_preserved (incentives_registry_trace_preserved inv tr) move
/-- Cancellation returns the active reservation, with ordinary natural arithmetic and no wrapping. -/
theorem incentives_veto_reserve_nat (c : IncentiveConfig) (t : TargetSchedule)
    (oldFits : scheduleBound t ≤ c.weightReserve.toNat) (bounded : c.weightReserve.toNat ≤ BPS_DEN.toNat) :
    (vetoWeightReserve c t).toNat = c.weightReserve.toNat - scheduleBound t + t.activeWeight.toNat ∧
    (vetoWeightReserve c t).toNat ≤ BPS_DEN.toNat := by
  grind [scheduleBound, targetWeightBound, BPS_DEN]
/-- From empty genesis, arbitrarily many insertions, reweights and vetoes conserve every epoch's budget. -/
theorem incentives_registry_trace_global_cap {reserve : Nat} {targets : List TargetSchedule}
    (trace : RegistryTrace 0 [] reserve targets) (epoch : UInt64) (init ramp terminal bps : Nat)
    (rate : bps ≤ 10_000) :
    let weights := targets.map (fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)
    let budget := effectiveEpochMintNat init ramp terminal bps epoch.toNat
    weights.sum ≤ BPS_DEN.toNat ∧ (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧
      budget ≤ baseEpochMintNat init ramp terminal epoch.toNat := by
  obtain ⟨rfl, fits⟩ := incentives_registry_trace_preserved incentives_registry_empty trace
  exact ⟨Nat.le_trans (incentives_effective_weights_le_reserve targets epoch) fits,
    incentives_reserved_global_epoch_cap targets epoch init ramp terminal bps _ rfl fits rate⟩
/-- The birth postcondition starts the registry trace with no reserved weight. -/
theorem incentives_born_registry (s : SvmState) (cfg : AccountView) (born : Born s cfg) :
    TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat [] := by
  exact born.2.2.2.2.2.2.2.2 ▸ incentives_registry_empty
/-- The genesis loop's immediately active targets form the initial segment of a registry trace. -/
theorem incentives_genesis_registry (targets : List TargetSchedule)
    (idle : ∀ t ∈ targets, t.pendingWeight = 0 ∧ t.pendingActivateEpoch = 0)
    (bounded : sumBounds targets ≤ BPS_DEN.toNat) : RegistryTrace 0 [] (sumBounds targets) targets := by
  induction targets with
  | nil => exact .start 0 []
  | cons t ts ih =>
    have total : sumBounds (t :: ts) = sumBounds ts + t.activeWeight.toNat := by
      grind [sumBounds, scheduleBound, targetWeightBound]
    rw [total] at bounded ⊢
    exact .step (ih (by grind) (by omega)) (.genesis _ ts t (idle t (by simp)).1 (idle t (by simp)).2 bounded)
/-- Both target veto actions preserve registry accounting using the compiled handler's `VetoPending` postcondition. -/
theorem incentives_veto_registry_preserved (s s' : SvmState) (cfg prop target : AccountView) (progId : Ptr)
    (post : VetoPending s s' cfg prop target progId) (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size)
    (rest : List TargetSchedule) (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest)) :
    let kind := (GovProposal.read s (dataPtr prop)).actionKind
    (kind = 0 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat rest) ∧
    (kind = 1 → TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest)) := by
  obtain ⟨_, _, _, _, _, add, weight⟩ := post.2.2.2.2.2.2.2.2.2 validCfg validTarget apart
  grind [TargetRegistryInv, sumBounds, scheduleBound, targetWeightBound, BPS_DEN]
/-- Target-indexed claims retain separate cumulative ledgers, only registered keys can claim, and
    `cumMinted` is the running total of all payouts. -/
inductive TargetClaimTrace (keys : List Nat) (cap : Nat → Nat) : (Nat → Nat) → Nat → Prop
  | nil : TargetClaimTrace keys cap (fun _ => 0) 0
  | claim {minted : Nat → Nat} {cumMinted : Nat} (t payout : Nat) :
      TargetClaimTrace keys cap minted cumMinted → t ∈ keys → minted t + payout ≤ cap t →
      TargetClaimTrace keys cap (fun u => if u = t then minted t + payout else minted u) (cumMinted + payout)
private theorem sum_update_of_mem {keys : List Nat} (nodup : keys.Nodup) (t : Nat) (minted : Nat → Nat) (payout : Nat) :
    (keys.map (fun u => if u = t then minted t + payout else minted u)).sum =
      (keys.map minted).sum + if t ∈ keys then payout else 0 := by induction keys with grind
theorem incentives_target_claim_trace_bounded {keys : List Nat} {cap minted : Nat → Nat} {cumMinted : Nat}
    (trace : TargetClaimTrace keys cap minted cumMinted) : ∀ target, minted target ≤ cap target := by
  induction trace with grind
/-- The running payout total of a claim trace over distinct registered keys is exactly the per-key sum. -/
theorem incentives_target_claim_trace_exact {keys : List Nat} (nodup : keys.Nodup) {cap minted : Nat → Nat}
    {cumMinted : Nat} (trace : TargetClaimTrace keys cap minted cumMinted) : cumMinted = (keys.map minted).sum := by
  induction trace with simp_all [sum_update_of_mem nodup, List.map_const']
/-- Any number and order of claims across registered target pools pays out exactly the per-key sum, which stays
    below their summed caps and the epoch budget. -/
theorem incentives_target_indexed_global_issuance (keys : List Nat) (nodup : keys.Nodup)
    (weight minted : Nat → Nat) (cumMinted : Nat) (init ramp terminal bps epoch : Nat)
    (trace : TargetClaimTrace keys (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t)) minted cumMinted)
    (weights : (keys.map weight).sum ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    cumMinted = (keys.map minted).sum ∧
    cumMinted ≤ (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ∧
    (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ≤ budget ∧
    budget ≤ baseEpochMintNat init ramp terminal epoch := by
  have exact := incentives_target_claim_trace_exact nodup trace
  exact ⟨exact, exact ▸ sum_map_le keys fun t _ => incentives_target_claim_trace_bounded trace t,
    by simpa only [List.map_map, Function.comp_def] using
      incentives_global_epoch_cap_conserved init ramp terminal bps epoch (keys.map weight) weights rate⟩
/-- The compiled reweight operation subtracts the old reservation and adds the new maximum exactly,
    with checked subtraction/addition and a global 10,000 bps guard. -/
theorem incentives_setWeight_reserve_accounted (cfg target : AccountView) (progId pData : Ptr)
    (newValue cur activation proposal : UInt64) (graceOver : Bool) (s s' : SvmState)
    (_validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (_validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (_apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (h : applySetWeight cfg target progId pData newValue cur activation proposal graceOver s = .ok () s') :
    let c := IncentiveConfig.read s (dataPtr cfg)
    let t := IncentiveTarget.read s (dataPtr target)
    let oldBound := targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch
    let active := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
    let newBound := if newValue > active then newValue else active
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat =
      c.weightReserve.toNat - oldBound.toNat + newBound.toNat ∧
    (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat ≤ 10_000 := by
  intro c t oldBound active newBound
  run_unfolded h [applySetWeight, checkRec, promotable]
  rw [show (IncentiveConfig.read s' (dataPtr cfg)).weightReserve = c.weightReserve - oldBound + newBound by
    svm_struct_update]
  exact ⟨(MathAuto.toNat_add_eq hadd).trans (congrArg (· + _) (MathAuto.toNat_sub_eq hsub)),
    UInt64.le_iff_toNat_le.mp (by assumption)⟩
/-- The compiled AddTarget writes exactly the reservation needed by its new timelocked target. -/
theorem incentives_addTarget_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (count maxTargets weight activate proposal : UInt64) (kind : UInt8) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat rest)
    (h : applyAddTarget cfg target progId pData count maxTargets weight activate proposal kind s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  run_unfolded h [applyAddTarget, checkSized]
  have reserve : (IncentiveConfig.read s' (dataPtr cfg)).weightReserve =
      (IncentiveConfig.read s (dataPtr cfg)).weightReserve + weight := by svm_struct_update
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight = 0 := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  change (IncentiveConfig.read s _).weightReserve.toNat + _ < _ at hadd
  change (IncentiveConfig.read s _).weightReserve + _ ≤ _ at hreq_6
  grind [TargetRegistryInv, sumBounds, scheduleBound, targetWeightBound, BPS_DEN]
/-- The compiled SetWeight replaces the old target reservation with its new selectable maximum. -/
theorem incentives_setWeight_registry_preserved (cfg target : AccountView) (progId pData : Ptr)
    (weight cur activate proposal : UInt64) (grace : Bool) (s s' : SvmState)
    (validCfg : SpanValid (dataPtr cfg) IncentiveConfig.size)
    (validTarget : SpanValid (dataPtr target) IncentiveTarget.size)
    (apart : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr target) IncentiveTarget.size)
    (activation : activate ≠ 0) (rest : List TargetSchedule)
    (inv : TargetRegistryInv (IncentiveConfig.read s (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s (dataPtr target) :: rest))
    (h : applySetWeight cfg target progId pData weight cur activate proposal grace s = .ok () s') :
    TargetRegistryInv (IncentiveConfig.read s' (dataPtr cfg)).weightReserve.toNat
      (IncentiveTarget.read s' (dataPtr target) :: rest) := by
  have reserve := incentives_setWeight_reserve_accounted cfg target progId pData weight cur activate proposal grace
    s s' validCfg validTarget apart h
  run_unfolded h [applySetWeight, checkRec, promotable]
  let t := IncentiveTarget.read s (dataPtr target)
  have active : (IncentiveTarget.read s' (dataPtr target)).activeWeight =
      effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur := by svm_struct_update
  have pending : (IncentiveTarget.read s' (dataPtr target)).pendingWeight = weight := by svm_struct_update
  have epoch : (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch = activate := by svm_struct_update
  grind [TargetRegistryInv, sumBounds, scheduleBound, targetWeightBound, BPS_DEN]
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
