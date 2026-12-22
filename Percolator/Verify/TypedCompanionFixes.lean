import Percolator.Verify.AbstractKernelSpecs
import Percolator.Matcher
import Percolator.OracleAdapter
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.EwmaOracle
import LeanSVM.Verify.Token2022Specs
import Percolator.LimitMatcher
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.SharePoolMath
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
namespace Percolator.Verify.TypedCompanionFixes
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator.OracleAdapter
private theorem boundedDiscount (half matched side : Nat) (le : matched ≤ side) : half * matched / side ≤ half := by
  rw [Nat.mul_comm half matched]
  apply SharePoolMath.redeemAssets_le_assets .unoffset matched side half le
  simp [SharePoolMath.PoolConfig.unoffset]
theorem matcher_notional_weighted_discount_bound (B S h : Nat) (isBuy : Bool) :
    let sideTotal := if isBuy then B else S
    let discount := Matcher.notionalDiscountNat h (min B S) sideTotal
    discount ≤ h / 2 ∧ (B = S → 0 < B → discount = h / 2) ∧ discount * sideTotal ≤ (h / 2) * min B S := by
  dsimp only [Matcher.notionalDiscountNat]
  cases isBuy
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals refine ⟨boundedDiscount _ _ _ (by omega), fun eq pos => ?_, Nat.div_mul_le_self ..⟩
  all_goals simp only [← eq, Nat.min_self, Nat.mul_div_cancel _ pos]
theorem matcher_one_atom_opposite (h : Nat) (hBps : h ≤ 10_000) : Matcher.notionalDiscountNat h (min 1_000_000 1)
    1_000_000 = 0 := by
  exact Nat.div_eq_of_lt (show (h / 2) * 1 < 1_000_000 by omega)
private def notionalValue (n : Matcher.Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat
theorem notional_compare (a b : Matcher.Notional) : a.le b = true ↔ notionalValue a ≤ notionalValue b := by
  unfold Matcher.Notional.le notionalValue
  svm_u64_arith
private theorem matcher_mulHi64_eq (a b : UInt64) : Matcher.mulHi64 a b = Core.Kernels.mulHi64 a b := rfl
private theorem notional_scale (a : Matcher.Notional) (factor : UInt64) (fits : notionalValue a * factor.toNat < 2 ^
    128) : notionalValue (a.scale factor) = notionalValue a * factor.toNat := by
  unfold Matcher.Notional.scale notionalValue at *
  rw [Nat.add_mul, Nat.mul_right_comm] at fits ⊢
  simp only [UInt64.toNat_add, UInt64.toNat_mul, matcher_mulHi64_eq, Core.Kernels.Specs.mulHi64_spec]
  have := Nat.div_add_mod (a.lo.toNat * factor.toNat) (2^64)
  omega
private theorem searchDiscount_correct (side numerator : Matcher.Notional) (limit : UInt64) (q : Nat) (limitBound :
    limit.toNat ≤ 5000) (qBound : q ≤ limit.toNat) (accept : ∀ candidate : UInt64, candidate.toNat ≤ limit.toNat
    → ((side.scale candidate).le numerator = true ↔ candidate.toNat ≤ q)) : ∀ (n : Nat) (d bit : UInt64),
    bit.toNat = 2 ^ n / 2 → bit.toNat ≤ 4096 → d.toNat ≤ q → q < d.toNat + 2 ^ n → (Matcher.searchDiscount
    side numerator limit d bit).toNat = q := by
  intro n
  induction n with
  | zero =>
    intro d bit hbit _ lo hi
    have hz : bit = 0 := UInt64.toNat_inj.mp hbit
    simp [hz, Matcher.searchDiscount, Nat.pow_zero] at hi ⊢
    omega
  | succ n ih =>
    intro d bit hbit bound lo hi
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)] at hbit
    have pos : bit > 0 := UInt64.lt_iff_toNat_lt.mpr (hbit ▸ Nat.two_pow_pos n)
    have sum : (d + bit).toNat = d.toNat + bit.toNat := u64_add_toNat_noWrap (by omega)
    have half : (bit / 2).toNat = 2 ^ n / 2 := by rw [UInt64.toNat_div, hbit, show (2 : UInt64).toNat = 2 by rfl]
    have fits : (decide (d + bit ≤ limit) && (side.scale (d + bit)).le numerator) = true ↔ (d + bit).toNat ≤ q := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      refine ⟨fun ⟨h, ok⟩ => (accept _ h).1 ok, fun ok => ?_⟩
      have h := Nat.le_trans ok qBound
      exact ⟨h, (accept _ h).2 ok⟩
    rw [Nat.pow_succ] at hi
    rw [Matcher.searchDiscount, dite_eq_left pos]
    dsimp only
    split
    all_goals rename_i choice
    all_goals rw [fits] at choice
    all_goals exact ih _ _ half (by omega) (by omega) (by omega)
theorem matcher_searchDiscount_exact (side matched : Matcher.Notional) (halfSp : UInt64) (sidePositive : 0 <
    notionalValue side) (matchedBound : notionalValue matched ≤ notionalValue side) (spreadBound : halfSp.toNat ≤
    10_000) (wideBound : notionalValue side * 5000 < 2 ^ 128) : (Matcher.searchDiscount side (matched.scale (halfSp /
    2)) (halfSp / 2) 0 4096).toNat = Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue
    side) := by
  let half := halfSp / 2
  let q := Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue side)
  have hHalf : half.toNat = halfSp.toNat / 2 := rfl
  have hHalfBound : half.toNat ≤ 5000 := by omega
  have hNumerator : notionalValue (matched.scale half) = half.toNat * notionalValue matched := by
    rw [notional_scale, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul matchedBound hHalfBound) wideBound
  have hQ : q ≤ half.toNat := boundedDiscount _ _ _ matchedBound
  have hAccept (candidate : UInt64) (bounded : candidate.toNat ≤ half.toNat) :
      (side.scale candidate).le (matched.scale half) = true ↔ candidate.toNat ≤ q := by
    rw [notional_compare, notional_scale side candidate, hNumerator]
    · unfold q Matcher.notionalDiscountNat
      rw [← hHalf, Nat.le_div_iff_mul_le sidePositive, Nat.mul_comm (notionalValue side)]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans bounded hHalfBound)) wideBound
  exact searchDiscount_correct side (matched.scale half) half q hHalfBound hQ hAccept
    13 0 4096 rfl (by decide) (Nat.zero_le q) (Nat.lt_of_le_of_lt (Nat.le_trans hQ hHalfBound) (by decide))
/-! ### Hybrid carry gate -/
theorem basePublicationId_pure (feed : AccountView) (feedType : UInt8) : PureM (basePublicationId feed feedType) := by
  unfold basePublicationId
  exact SvmPeel.PureOp.pureM
theorem prepareHybridBase_pure (adp mkt feed percProg : AccountView) (adpLen curSlot : UInt64) (feedType : UInt8)
    (baseValid : Bool) : PureM (prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid) := by
  letI : SvmPeel.PureOp (basePublicationId feed feedType) := ⟨basePublicationId_pure feed feedType⟩
  unfold prepareHybridBase requireHybridFallback
  intro state result tail execution
  split at execution
  all_goals svm_peel_all execution
  all_goals try split at execution
  all_goals try svm_peel_all execution
  all_goals simp_all
theorem oracleAdapter_hybrid_ah_horizon_bounded {α : Type} (adp mkt feed percProg : AccountView) (curSlot : UInt64)
    (feedType : UInt8) (baseValid : Bool) (s : SvmState) (continueCrank : UInt64 → SolanaM α) (ownerOk : pubkeyEq
    (ownerPtr mkt) (keyPtr percProg) s = .ok true s) (sizeOk : AccountView.dataLen mkt s = .ok MktOff.size s)
    (noNewBase : baseValid = false ∨ ∃ id, basePublicationId feed feedType s = .ok id s ∧ id ≠
    0xffffffffffffffff ∧ id + 1 ≤ s.readU64 (dataPtr adp + AdpOff.lastBaseId)) (expired : curSlot.toNat - (s.readU64
    (dataPtr adp + AdpOff.lastValidBaseSlot)).toNat > (s.readU64 (dataPtr mkt + MktOff.maxStaleness)).toNat) :
    (prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot feedType baseValid >>= continueCrank) s = .err
    OErr.feedStale s := by
  have hAge : ¬ curSlot - s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤
      s.readU64 (dataPtr mkt + MktOff.maxStaleness) := by
    rw [UInt64.le_iff_toNat_le, MathAuto.toNat_sub_eq (by omega)]
    omega
  unfold prepareHybridBase
  rcases noNewBase with rfl | ⟨id, hRead, hId, hOld⟩
  all_goals
    by_cases hZ : s.readU64 (dataPtr adp + AdpOff.lastBaseId) = 0
    all_goals try cases baseValid
  all_goals simp_all [requireHybridFallback, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail,
      SolanaM.pure, loadU64, rawLoadU64,
      gt_iff_lt, ← UInt64.not_le]
theorem oracleAdapter_carry_preserves_base_clock (aData : Ptr) (curSlot : UInt64) (s : SvmState) :
    commitBasePublication aData 0 curSlot s = .ok () s := by
  simp [commitBasePublication, Pure.pure, SolanaM.pure]
theorem commitBasePublication_preserves_config {aData : Ptr} {newId curSlot off : UInt64} {s s' : SvmState} (committed
    : commitBasePublication aData newId curSlot s = .ok () s') (fits : aData.toNat + AdpOff.hybridSize.toNat < 2 ^ 64)
    (config : off.toNat < AdpOff.size.toNat) : s'.mem (aData + off) = s.mem (aData + off) := by
  have _ := fits
  unfold commitBasePublication at committed
  svm_symexec +split committed
  all_goals svm_frame_close
theorem percolatorVault_fresh_receipt_requires_signer {input : Ptr} {s s' : SvmState} {n : UInt64} {vault receipt :
    AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} (parsed : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (cursor : nextCursor vault s = .ok receipt s) (fresh : s.readU32 (dataPtr receipt +
    PercolatorVault.PvRecOff.magic) = 0) (success : PercolatorVault.handleDepositVault input s = .ok () s') :
    AccountView.isSigner receipt s = .ok true s := by
  unfold PercolatorVault.handleDepositVault at success
  svm_symexec success using [PercolatorVault.checkPvVault, PercolatorVault.requireNonDup,
    PercolatorVault.checkSplTokenProg]
  cases hparse.symm.trans parsed
  cases hcursor.symm.trans cursor
  simp only [fresh, beq_self_eq_true, ↓reduceIte] at success
  obtain ⟨signed, hs, run⟩ := SvmPeel.bind_pureM_ok success
  simpa only [(SvmPeel.bind_require_ok run).1] using hs
theorem rewardModule_virtBids_rejects_overcap (p r v : UInt64) (s s' : SvmState)
    (h : RewardModule.computeVirtBidsU64 p r s = .ok v s') : v ≤ RewardModule.MAX_VIRT_BIDS := by
  unfold RewardModule.computeVirtBidsU64 at h
  split at h
  all_goals svm_peel_fast h
  all_goals
    obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    svm_peel_branches h
    exact hret ▸ hreq
theorem rewardModule_maxEpochPot_at_maxRate (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) : ∃ s1,
    RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok 4_611_686_018_427 s1 ∧ (s1.stackSp = s.stackSp ∨
    s1.stackSp = s.stackSp - 8) := by
  obtain ⟨q, s1, hq, hqv, hsp1, -⟩ := LeanSVM.Math.mulDiv64_succeeds
    (RewardModule.MAX_VIRT_BIDS % 1_000_000_000_000) POS_SCALE 1_000_000_000_000 s
    (by decide) (by decide) hsp
  obtain rfl : q = 18427 := UInt64.toNat_inj.mp (hqv.trans (by decide))
  exact ⟨s1, (bind_ok_iff ..).mpr ⟨18427, s1, hq, rfl⟩, hsp1⟩
theorem rewardModule_startEpoch_excess_rollover_conserved (s : SvmState) (hsp : 16 ≤ s.stackSp.toNat) :
    let totalPot : UInt64 := 5_000_000_000_000
    let maxPot : UInt64 := 4_611_686_018_427
    let epochPot : UInt64 := if totalPot ≤ maxPot then totalPot else maxPot
    let excessRoll : UInt64 := totalPot - epochPot
    (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok maxPot s1) ∧ epochPot.toNat + excessRoll.toNat =
        totalPot.toNat ∧ 0 < excessRoll.toNat ∧ (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok
        maxPot s1 ∧ ∃ v s2, RewardModule.computeVirtBidsU64 epochPot 1_000_000_000_000 s1 = .ok v s2 ∧ 1 ≤
        v.toNat ∧ v ≤ RewardModule.MAX_VIRT_BIDS) := by
  intro totalPot maxPot epochPot excessRoll
  obtain ⟨s1, h1, hsp1⟩ := rewardModule_maxEpochPot_at_maxRate s (by omega)
  refine ⟨⟨s1, h1⟩, by decide, by decide, s1, h1, ?_⟩
  have room : 8 ≤ s1.stackSp.toNat := by
    rcases hsp1 with eq | eq
    all_goals
      rw [eq]
      svm_u64_arith
  obtain ⟨v, t, run, value, _, _⟩ := LeanSVM.Math.mulDiv64Ceil_succeeds epochPot
    1_000_000_000_000 POS_SCALE s1 (by decide) (by decide) room
  obtain rfl : v = 4_611_686_018_427_000_000 := UInt64.toNat_inj.mp (value.trans (by decide))
  refine ⟨4_611_686_018_427_000_000, t, ?_, by decide, by decide⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), s1, (require_ok_iff ..).mpr ⟨by decide, rfl⟩, (bind_ok_iff ..).mpr ⟨_, t, run, ?_⟩⟩
  exact (bind_ok_iff ..).mpr ⟨(), t, (require_ok_iff ..).mpr ⟨by decide, rfl⟩, rfl⟩
/-- At `MAX_RATE_E6`, the init-time bound makes the full-pot `minBatch` check decisive:
    the capped pot remains positive and never falls below the configured batch. -/
theorem rewardModule_startEpoch_never_belowMinBatch_at_maxRate
    (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (totalPot minBatch : UInt64) (hPos : 1 ≤ minBatch)
    (hInit : minBatch ≤ 4_611_686_018_427) (hTotal : minBatch ≤ totalPot) :
    ∃ s1 epochPot,
      RewardModule.maxEpochPotU64 RewardModule.MAX_RATE_E6 s =
        .ok 4_611_686_018_427 s1 ∧
      epochPot = (if totalPot ≤ 4_611_686_018_427 then totalPot else 4_611_686_018_427) ∧
      0 < epochPot ∧ minBatch ≤ epochPot := by
  obtain ⟨s1, hMax, _⟩ := rewardModule_maxEpochPot_at_maxRate s hsp
  refine ⟨s1, if totalPot ≤ 4_611_686_018_427 then totalPot else 4_611_686_018_427, hMax, rfl, ?_, ?_⟩
  all_goals split
  · exact UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 1) (UInt64.le_trans hPos hTotal)
  · decide
  · exact hTotal
  · exact hInit
theorem oracleAdapter_maxOracleStaleness_rejects_extremes : OracleAdapter.MAX_ORACLE_STALENESS = MAX_STALENESS ∧ ¬
    (200_000 ≤ OracleAdapter.MAX_ORACLE_STALENESS) ∧ ¬ (0xFFFFFFFFFFFFFFFF ≤ OracleAdapter.MAX_ORACLE_STALENESS)
    := by decide
theorem limitMatcher_crankTrailing_requires_active (input : Ptr) (s s' : SvmState) (h :
    LimitMatcher.handleCrankTrailing input s = .ok () s') : ∃ (ctx mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId
    : Ptr) (s1 : SvmState), parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, mkt, ix, progId) s1 ∧ s1.readU8
    (dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
  unfold LimitMatcher.handleCrankTrailing at h
  svm_symexec h 20
  exact ⟨_, _, _, _, _, hparse, by assumption⟩
theorem percolatorVault_ammSlot_feedAge_bounded (mcData : Ptr) (i mcCount : UInt64) (s s' : SvmState) (h :
    PercolatorVault.checkAmmNoCustomFeedLoop mcData i mcCount s = .ok () s') (hi : i < mcCount) :
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    1 ≤ s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ∧ s.readU64 (sPtr +
        OracleAmmMatcher.AmmSlotOff.maxFeedAge) ≤ 300 := by
  rw [PercolatorVault.checkAmmNoCustomFeedLoop, dite_eq_left hi] at h
  svm_peel_loop h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  exact ⟨hreq.1.2, hreq.2⟩
private theorem getClockSlotAndTs_ok {slot ts : UInt64} {s s' : SvmState}
    (h : getClockSlotAndTs s = .ok (slot, ts) s') : slot = s.slot ∧ ts = s.unixTimestamp := by
  unfold getClockSlotAndTs at h
  obtain ⟨buf, _, alloc, h⟩ := SymExec.step_bind h
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain ⟨_, _, _, fields, _, _, h⟩ := SymExec.step_sysGetClock h
  obtain ⟨ok, h⟩ := bind_require_ok h
  rcases fields with ⟨_, rfl, _⟩ | ⟨_, _, _, _, sl, _, _, _, time⟩
  · contradiction
  svm_peel_all h
  simp only [UInt64.add_zero, sl, time, pure_ok_iff] at h
  exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1⟩
open EwmaOracle in
theorem ewmaOracle_triggerSettle_requires_active_and_fresh_pyth (input : Ptr) (s s' : SvmState) (h :
    EwmaOracle.handleTriggerSettle input s = .ok () s') : ∃ (n : UInt64) (cfg mkt settleFeed : AccountView) (ix :
    LeanSVM.ByteSlice) (progId : Ptr) (sClock sFeed : SvmState) (quote : UInt64 × UInt64),
      let d := dataPtr cfg
      let feedKind := sClock.readU8 (d + EwoOff.settleFeedKind)
      let flags := sClock.readU8 (d + EwoOff.flags)
      let settleMaxAge := sClock.readU64 (d + EwoOff.settleMaxAge)
      let maxFeedAge := sClock.readU64 (d + EwoOff.maxFeedAge)
      let liveKind := sClock.readU8 (d + EwoOff.feedKind)
      let maxAge := if feedKind != liveKind then settleMaxAge else min settleMaxAge maxFeedAge
      let pubTime := sClock.readU64 (dataPtr settleFeed + PythOff.publishTime)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok
          settleFeed s ∧ s.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧ getClockSlotAndTs s = .ok (s.slot,
          s.unixTimestamp) sClock ∧ parseOracleFeed settleFeed (d + EwoOff.settleFeed) (d + EwoOff.settleFeedOwner) (d
          + EwoOff.settleFeedId) feedKind ((flags &&& FLAG_PIN_SETTLE_FID) != 0) false maxAge s.slot s.unixTimestamp
          sClock = .ok quote sFeed ∧ (feedKind = FEED_PYTH_V2 → (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) =
          0 ∧ ((pubTime ≤ s.unixTimestamp ∧ s.unixTimestamp - pubTime ≤ maxAge) ∨ (s.unixTimestamp < pubTime
          ∧ pubTime - s.unixTimestamp ≤ 30)) ∧ sClock.readU64 (dataPtr settleFeed + PythOff.postedSlot) ≤
          s.slot) := by
  unfold EwmaOracle.handleTriggerSettle at h
  svm_symexec h
  obtain ⟨⟨curSlot, curTs⟩, sClock, hClock, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, rfl⟩ := getClockSlotAndTs_ok hClock
  svm_symexec h
  obtain ⟨quote, sFeed, hOracle, _⟩ := SymExec.step_bind h
  have ageSel (c : Bool) (a b : UInt64) :
      (if (c || a < b) = true then a else b) = if c = true then a else min a b := by
    cases c
    all_goals simp [UInt64.min_def]
    all_goals grind only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_inj]
  rw [ageSel] at hOracle
  refine ⟨_, _, _, _, _, _, sClock, sFeed, quote,
    hparse, hcursor, hcursor_1, by assumption, hClock, hOracle, ?_⟩
  intro hPyth
  rw [hPyth] at hOracle ⊢
  unfold parseOracleFeed at hOracle
  simp only [show (FEED_PYTH_V2 == FEED_CUSTOM) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hOracle
  svm_peel_branches hOracle
  all_goals simpa only [Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, Bool.not_eq_false, and_assoc] using hguard
@[local svm_step_spec] private theorem stepRejectMint {tm len : UInt64} {ty : UInt16} {α : Type} {f : Unit → SolanaM
    α} {s t : SvmState} {v : α} (run : (RewardModule.rejectMintExt tm len ty >>= f) s = .ok v t) :
    LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s ∧ f () s = .ok v t := by
  obtain ⟨⟨⟩, _, check, tail⟩ := SymExec.step_bind run
  unfold RewardModule.rejectMintExt at check
  obtain ⟨off, found, guard⟩ := SvmPeel.bind_pureM_ok check
  obtain ⟨eq, rfl⟩ := (require_ok_iff ..).mp guard
  exact ⟨beq_iff_eq.mp eq ▸ found, tail⟩
theorem rewardModule_token2022_rejects_unsafe_extensions (tm len : UInt64) (s s' : SvmState) (h :
    RewardModule.checkToken2022MintTlv tm len s = .ok () s') : s' = s ∧ len ≠ 355 ∧ ∀ ty ∈ [3, 4, 6, 9, 10,
    12, 14, 16, 24, 25, 26, 28], LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.checkToken2022MintTlv at h
  svm_peel_loop h
  refine ⟨hpost, hreq, fun ty mem => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption
/-- Issue #98 Item 3: `InitVault` enforces `depositCap = 0 ∨ minDeposit ≤ depositCap`. -/
theorem percolatorVault_initVault_enforces_minDeposit_le_depositCap {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleInitVault input s = .ok () s') :
    ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg allowedMatcherProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) s ∧
      (s.readU64 (ix.ptr + 12) = 0 ∨ s.readU64 (ix.ptr + 20) ≤ s.readU64 (ix.ptr + 12)) := by
  unfold PercolatorVault.handleInitVault at h
  svm_symexec +split h using [PercolatorVault.checkSplTokenOwnerPtr, OracleAmmMatcher.ammOptIxU64]
  all_goals
    refine ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId,
      hparse, ?_⟩
    rcases hreq_7.2 with hCap | hLe
    · exact Or.inl hCap
    · exact Or.inr hLe
/-- Issue #98 Item 5a: `DepositVault` requires `ix.len = 9 ∨ 17 ≤ ix.len.toNat`. -/
theorem percolatorVault_depositVault_enforces_ix_len {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleDepositVault input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ (ix.len = 9 ∨ 17 ≤ ix.len.toNat) := by
  unfold PercolatorVault.handleDepositVault at h
  svm_symexec h using [PercolatorVault.checkPvVault, PercolatorVault.requireNonDup,
    PercolatorVault.checkSplTokenProg]
  exact ⟨n, vault, ix, progId, hparse, hreq.2.elim Or.inl (fun h17 => Or.inr (UInt64.le_iff_toNat_le.mp h17))⟩
/-- Issue #98 Item 5a (rejection): `DepositVault` rejects truncated `10 ≤ ix.len < 17` payloads. -/
theorem percolatorVault_depositVault_rejects_truncated_minShares {input : Ptr} {s : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hTrunc : 10 ≤ ix.len.toNat ∧ ix.len.toNat < 17) :
    PercolatorVault.handleDepositVault input s = .err Err.invalidInstructionData s := by
  have hCond : (n >= 10 && (ix.len == 9 || ix.len >= 17)) = false := by
    simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    intro _
    refine ⟨fun h9 => ?_, fun h17 => ?_⟩
    · have : ix.len.toNat = 9 := congrArg UInt64.toNat h9
      omega
    · have hLe := UInt64.le_iff_toNat_le.mp h17
      have h17n : (17 : UInt64).toNat = 17 := rfl
      omega
  unfold PercolatorVault.handleDepositVault
  simp only [Bind.bind, SolanaM.bind]
  rw [hp]
  dsimp only
  simp only [SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
end Percolator.Verify.TypedCompanionFixes
