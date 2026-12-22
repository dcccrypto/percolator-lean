import Percolator.Oracles.Proofs.OraclesCpiBound
import Percolator.Oracles.Proofs.OraclesPyth
import Percolator.Oracles.Proofs.EwmaOracleCrank

/-!
# Percolator.Oracles.Proofs.EwmaPyth

Compact helper leaf (`< 450L`) for `EwmaOracle` Pyth V2 validity, post-CPI cfg-store
framing (`STATE_SETTLING` irreversibility + `STATE_LIVE` preservation), and `commitTx`
post-state/frame extraction.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

private theorem ewo_ba_u16_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 2 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    Audit.byteArrayReadU16 a off = Audit.byteArrayReadU16 b off := by
  unfold Audit.byteArrayReadU16
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide)]

private theorem ewo_ba_u32_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 4 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem ewo_ba_u64_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    ewo_ba_u32_eq fun k hk => h k (by omega)
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    ewo_ba_u32_eq fun k hk => by
      have := h (4 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  unfold byteArrayReadU64
  rw [hLo, hHi]

private theorem ewo_ba_pk_eq {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  congr 1
  · exact ewo_ba_u64_eq fun k hk => h k (by omega)
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (8 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (16 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  · exact ewo_ba_u64_eq fun k hk => by
      have := h (24 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this

theorem ewmaImmutableEq_of_bytes {d1 d0 : ByteArray}
    (h0 : ∀ off, off < 4 → byteArrayRead d1 off = byteArrayRead d0 off)
    (h1 : ∀ off, 5 ≤ off → off < 336 → byteArrayRead d1 off = byteArrayRead d0 off)
    (h2 : ∀ off, 360 ≤ off → off < 368 → byteArrayRead d1 off = byteArrayRead d0 off) :
    EwmaImmutableEq (readEwma d1) (readEwma d0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ewo_ba_u32_eq fun k hk => h0 _ (by
      rw [show EwoOff.magic.toNat = 0 from rfl]
      omega)
  · exact h1 5 (by decide) (by decide)
  · exact h1 6 (by decide) (by decide)
  · exact h1 7 (by decide) (by decide)
  · exact h1 8 (by decide) (by decide)
  · exact h1 9 (by decide) (by decide)
  · exact ewo_ba_u16_eq fun k hk => h1 _ (by
      rw [show EwoOff.ahBandBps.toNat = 10 from rfl]
      omega) (by
      rw [show EwoOff.ahBandBps.toNat = 10 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.percProg.toNat = 16 from rfl]
      omega) (by
      rw [show EwoOff.percProg.toNat = 16 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.market.toNat = 48 from rfl]
      omega) (by
      rw [show EwoOff.market.toNat = 48 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeed.toNat = 80 from rfl]
      omega) (by
      rw [show EwoOff.liveFeed.toNat = 80 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeedOwner.toNat = 112 from rfl]
      omega) (by
      rw [show EwoOff.liveFeedOwner.toNat = 112 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.liveFeedId.toNat = 144 from rfl]
      omega) (by
      rw [show EwoOff.liveFeedId.toNat = 144 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeed.toNat = 176 from rfl]
      omega) (by
      rw [show EwoOff.settleFeed.toNat = 176 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeedOwner.toNat = 208 from rfl]
      omega) (by
      rw [show EwoOff.settleFeedOwner.toNat = 208 from rfl]
      omega)
  · exact ewo_ba_pk_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleFeedId.toNat = 240 from rfl]
      omega) (by
      rw [show EwoOff.settleFeedId.toNat = 240 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxFeedAge.toNat = 272 from rfl]
      omega) (by
      rw [show EwoOff.maxFeedAge.toNat = 272 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxConfBps.toNat = 280 from rfl]
      omega) (by
      rw [show EwoOff.maxConfBps.toNat = 280 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.markHorizonSlots.toNat = 288 from rfl]
      omega) (by
      rw [show EwoOff.markHorizonSlots.toNat = 288 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.expirySlot.toNat = 296 from rfl]
      omega) (by
      rw [show EwoOff.expirySlot.toNat = 296 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.minSettlePrice.toNat = 304 from rfl]
      omega) (by
      rw [show EwoOff.minSettlePrice.toNat = 304 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.maxSettlePrice.toNat = 312 from rfl]
      omega) (by
      rw [show EwoOff.maxSettlePrice.toNat = 312 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleMaxAge.toNat = 320 from rfl]
      omega) (by
      rw [show EwoOff.settleMaxAge.toNat = 320 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h1 _ (by
      rw [show EwoOff.settleMaxConfBps.toNat = 328 from rfl]
      omega) (by
      rw [show EwoOff.settleMaxConfBps.toNat = 328 from rfl]
      omega)
  · exact ewo_ba_u64_eq fun k hk => h2 _ (by
      rw [show EwoOff.decaySlots.toNat = 360 from rfl]
      omega) (by
      rw [show EwoOff.decaySlots.toNat = 360 from rfl]
      omega)

private theorem ewo_w16_out {s : SvmState} {p x : UInt64} {v : UInt16}
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hx : ¬ inSpanNat p 2 x) :
    (s.writeU16 p v).mem x = s.mem x := by
  unfold SvmState.writeU16 SvmState.writeU8
  have hNe0 : x ≠ p := fun hEq => hx (by
    unfold inSpanNat
    rw [hEq]
    omega)
  have hNe1 : x ≠ p + 1 := fun hEq => hx (by
    unfold inSpanNat
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [hEq, u64_add_toNat_noWrap (by omega), h1]
    omega)
  simp only [hNe0, hNe1, beq_iff_eq, ↓reduceIte]

theorem ewo_w64_out {s : SvmState} {p x : UInt64} {v : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hx : ¬ inSpanNat p 8 x) :
    (s.writeU64 p v).mem x = s.mem x := by
  unfold SvmState.writeU64 SvmState.writeU32
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hp2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have hp4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hp6 : (p + 4 + 2).toNat = p.toNat + 6 := by
    rw [u64_add_toNat_noWrap (by omega), hp4, h2]
  rw [ewo_w16_out (by omega) (by
        unfold inSpanNat at hx ⊢
        omega),
      ewo_w16_out (by omega) (by
        unfold inSpanNat at hx ⊢
        omega),
      ewo_w16_out (by omega) (by
        unfold inSpanNat at hx ⊢
        omega),
      ewo_w16_out (by omega) (by
        unfold inSpanNat at hx ⊢
        omega)]

theorem ewo_postCpi_settling_stores {cData nextMark curSlot settledP : UInt64} {s post : SvmState}
    (hAcc : ACC_MEM_LO.toNat ≤ cData.toNat) (hNW : cData.toNat + 376 ≤ 2 ^ 64)
    (hOk : (do
      storeU64 cData EwoOff.ewmaPrice nextMark
      storeU64 cData EwoOff.lastCrankSlot curSlot
      if nextMark == settledP then
        storeU8 cData EwoOff.state STATE_TERMINATED) s = .ok () post) :
    post.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = s.mem x) ∧
    (∀ x : UInt64,
      x.toNat ≠ cData.toNat + 4 →
      ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
      ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
      post.mem x = s.mem x) ∧
    post.readU64 (cData + EwoOff.ewmaPrice) = nextMark ∧
    post.readU64 (cData + EwoOff.lastCrankSlot) = curSlot ∧
    post.readU8 (cData + EwoOff.state) =
      (if nextMark == settledP then STATE_TERMINATED else s.readU8 (cData + EwoOff.state)) := by
  have hO4 : (cData + EwoOff.state).toNat = cData.toNat + 4 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.state.toNat = 4 from rfl]
      omega)
  have hO336 : (cData + EwoOff.ewmaPrice).toNat = cData.toNat + 336 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.ewmaPrice.toNat = 336 from rfl]
      omega)
  have hO352 : (cData + EwoOff.lastCrankSlot).toNat = cData.toNat + 352 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.lastCrankSlot.toNat = 352 from rfl]
      omega)
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  obtain ⟨_, s2, h2, h3⟩ := step_bind hOk
  unfold storeU64 rawStoreU64 at h1 h2
  cases h1
  cases h2
  have hS1Out : ∀ x : UInt64, ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
      (s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).mem x = s.mem x := fun x hx =>
    ewo_w64_out (by omega) (by
      unfold inSpanNat
      omega)
  have hS2Out : ∀ x : UInt64, ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
      ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
        (cData + EwoOff.lastCrankSlot) curSlot).mem x =
      (s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).mem x := fun x hx =>
    ewo_w64_out (by omega) (by
      unfold inSpanNat
      omega)
  by_cases hEq : (nextMark == settledP) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hEq)] at h3
    unfold storeU8 rawStoreU8 at h3
    cases h3
    have hS3Out : ∀ x : UInt64, x.toNat ≠ cData.toNat + 4 →
        (((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).writeU8
          (cData + EwoOff.state) STATE_TERMINATED).mem x =
        ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).mem x := by
      intro x hx
      unfold SvmState.writeU8
      have hNe : x ≠ cData + EwoOff.state := fun he => hx (by
        rw [he, hO4])
      simp only [hNe, beq_iff_eq, ↓reduceIte]
    have hOut : ∀ x : UInt64, x.toNat ≠ cData.toNat + 4 →
        ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
        ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
        (((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).writeU8
          (cData + EwoOff.state) STATE_TERMINATED).mem x = s.mem x := fun x h4 h336 h352 =>
      (hS3Out x h4).trans ((hS2Out x h352).trans (hS1Out x h336))
    refine ⟨rfl, fun x hx => hOut x (by omega) (by omega) (by omega), hOut, ?_, ?_, ?_⟩
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact (hS3Out x (by omega)).trans (hS2Out x (by omega))).trans
          (SvmState.readU64_writeU64_same s _ nextMark)
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact hS3Out x (by omega)).trans
          (SvmState.readU64_writeU64_same _ _ curSlot)
    · simp only [hEq, ↓reduceIte, SvmState.readU8, SvmState.writeU8, beq_self_eq_true]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hEq)] at h3
    cases h3
    have hOut : ∀ x : UInt64, x.toNat ≠ cData.toNat + 4 →
        ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
        ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
        ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).mem x = s.mem x := fun x _ h336 h352 =>
      (hS2Out x h352).trans (hS1Out x h336)
    refine ⟨rfl, fun x hx => hOut x (by omega) (by omega) (by omega), hOut, ?_, ?_, ?_⟩
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact hS2Out x (by omega)).trans (SvmState.readU64_writeU64_same s _ nextMark)
    · exact SvmState.readU64_writeU64_same _ _ curSlot
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, SvmState.readU8]
      exact (hS2Out _ (by omega)).trans (hS1Out _ (by omega))

theorem ewo_postCpi_live_stores {cData nextMark curSlot rawP : UInt64} {liveConfOk : Bool}
    {s post : SvmState}
    (hAcc : ACC_MEM_LO.toNat ≤ cData.toNat) (hNW : cData.toNat + 376 ≤ 2 ^ 64)
    (hOk : (do
      storeU64 cData EwoOff.ewmaPrice nextMark
      storeU64 cData EwoOff.lastCrankSlot curSlot
      if rawP > 0 && liveConfOk then
        let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
        storeU64 cData EwoOff.lastLivePrice flooredP) s = .ok () post) :
    post.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = s.mem x) ∧
    (∀ x : UInt64,
      ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
      ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
      ¬ (cData.toNat + 368 ≤ x.toNat ∧ x.toNat < cData.toNat + 376) →
      post.mem x = s.mem x) ∧
    post.readU64 (cData + EwoOff.ewmaPrice) = nextMark ∧
    post.readU64 (cData + EwoOff.lastCrankSlot) = curSlot := by
  have hO336 : (cData + EwoOff.ewmaPrice).toNat = cData.toNat + 336 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.ewmaPrice.toNat = 336 from rfl]
      omega)
  have hO352 : (cData + EwoOff.lastCrankSlot).toNat = cData.toNat + 352 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.lastCrankSlot.toNat = 352 from rfl]
      omega)
  have hO368 : (cData + EwoOff.lastLivePrice).toNat = cData.toNat + 368 :=
    u64_add_toNat_noWrap (by
      rw [show EwoOff.lastLivePrice.toNat = 368 from rfl]
      omega)
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  obtain ⟨_, s2, h2, h3⟩ := step_bind hOk
  unfold storeU64 rawStoreU64 at h1 h2
  cases h1
  cases h2
  have hS1Out : ∀ x : UInt64, ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
      (s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).mem x = s.mem x := fun x hx =>
    ewo_w64_out (by omega) (by
      unfold inSpanNat
      omega)
  have hS2Out : ∀ x : UInt64, ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
      ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
        (cData + EwoOff.lastCrankSlot) curSlot).mem x =
      (s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).mem x := fun x hx =>
    ewo_w64_out (by omega) (by
      unfold inSpanNat
      omega)
  by_cases hLv : (decide (rawP > 0) && liveConfOk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hLv)] at h3
    unfold storeU64 rawStoreU64 at h3
    cases h3
    have hS3Out : ∀ x : UInt64, ¬ (cData.toNat + 368 ≤ x.toNat ∧ x.toNat < cData.toNat + 376) →
        (((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).writeU64
          (cData + EwoOff.lastLivePrice) (if rawP < BPS_DEN then BPS_DEN else rawP)).mem x =
        ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).mem x := fun x hx =>
      ewo_w64_out (by omega) (by
        unfold inSpanNat
        omega)
    have hOut : ∀ x : UInt64,
        ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
        ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
        ¬ (cData.toNat + 368 ≤ x.toNat ∧ x.toNat < cData.toNat + 376) →
        (((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).writeU64
          (cData + EwoOff.lastLivePrice) (if rawP < BPS_DEN then BPS_DEN else rawP)).mem x =
          s.mem x := fun x h336 h352 h368 =>
      (hS3Out x h368).trans ((hS2Out x h352).trans (hS1Out x h336))
    refine ⟨rfl, fun x hx => hOut x (by omega) (by omega) (by omega), hOut, ?_, ?_⟩
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact (hS3Out x (by omega)).trans (hS2Out x (by omega))).trans
          (SvmState.readU64_writeU64_same s _ nextMark)
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact hS3Out x (by omega)).trans
          (SvmState.readU64_writeU64_same _ _ curSlot)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hLv)] at h3
    cases h3
    have hOut : ∀ x : UInt64,
        ¬ (cData.toNat + 336 ≤ x.toNat ∧ x.toNat < cData.toNat + 344) →
        ¬ (cData.toNat + 352 ≤ x.toNat ∧ x.toNat < cData.toNat + 360) →
        ¬ (cData.toNat + 368 ≤ x.toNat ∧ x.toNat < cData.toNat + 376) →
        ((s.writeU64 (cData + EwoOff.ewmaPrice) nextMark).writeU64
          (cData + EwoOff.lastCrankSlot) curSlot).mem x = s.mem x := fun x h336 h352 _ =>
      (hS2Out x h352).trans (hS1Out x h336)
    refine ⟨rfl, fun x hx => hOut x (by omega) (by omega) (by omega), hOut, ?_, ?_⟩
    · exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact hS2Out x (by omega)).trans (SvmState.readU64_writeU64_same s _ nextMark)
    · exact SvmState.readU64_writeU64_same _ _ curSlot

private theorem ewo_ba_readU64_of_mem {d : ByteArray} {p0 : AccountView} {post : SvmState}
    {off : Nat} (hOff : off + 8 ≤ d.size) (hP0 : p0.toNat + 88 + off + 8 ≤ 2 ^ 64)
    (hD0 : (dataPtr p0).toNat = p0.toNat + 88)
    (hRead : ∀ i, i < d.size → byteArrayRead d i = post.mem (dataPtr p0 + UInt64.ofNat i)) :
    byteArrayReadU64 d off = post.readU64 (dataPtr p0 + UInt64.ofNat off) := by
  have hByte : ∀ k : Nat, k < 8 →
      byteArrayRead d (off + k) = post.mem (dataPtr p0 + UInt64.ofNat off + UInt64.ofNat k) := by
    intro k hk
    rw [hRead (off + k) (by omega)]
    congr 1
    apply UInt64.toNat_inj.mp
    have hA : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAK : (UInt64.ofNat (off + k)).toNat = off + k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hD0, hAK,
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), hD0, hA]
        omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, hK]
    omega
  have hB4 : ∀ k : Nat, k < 4 →
      byteArrayRead d (off + 4 + k) =
        post.mem (dataPtr p0 + UInt64.ofNat off + 4 + UInt64.ofNat k) := by
    intro k hk
    have h1 := hByte (4 + k) (by omega)
    rw [← Nat.add_assoc] at h1
    rw [h1]
    congr 1
    apply UInt64.toNat_inj.mp
    have hA : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h4K : (UInt64.ofNat (4 + k)).toNat = 4 + k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), hD0, hA]
      omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, h4K,
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), hD0, hA]
          omega),
          u64_add_toNat_noWrap (by omega), hD0, hA, h4]
        omega),
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), hD0, hA]
        omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, h4, hK]
    omega
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  dsimp only
  have h0 := hByte 0 (by decide)
  have h1 := hByte 1 (by decide)
  have h2 := hByte 2 (by decide)
  have h3 := hByte 3 (by decide)
  have h4 := hB4 0 (by decide)
  have h5 := hB4 1 (by decide)
  have h6 := hB4 2 (by decide)
  have h7 := hB4 3 (by decide)
  simp only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
    show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem ewmaCrank_slot0_post_and_frame
    {c : Chain} {cfg mkt liveFeed ewoPda percProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState} {cpiNewP : UInt64}
    (hB : AgaveTxBounds c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix)
    (hLive : EwmaLive c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest))
    (hWrt : metaIsWritable (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) cfg.key = true)
    (hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd1 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[1]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat)
    (hPostOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      x.toNat ≠ (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 4 →
      ¬ ((accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 336 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 344) →
      ¬ ((accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 352 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 360) →
      ¬ ((accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 368 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 376) →
      ¬ ((accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 88 +
           (c.acctOrEmpty mkt.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) →
      post.mem x = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem x)
    (hEwmaP : post.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.ewmaPrice) = cpiNewP)
    (hLastSl : post.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.lastCrankSlot) = c.slot)
    (hSettleState :
      (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_SETTLING →
      post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
        (if cpiNewP == (readEwma (c.acctOrEmpty cfg.key).data).settledPrice
         then STATE_TERMINATED else STATE_SETTLING) ∧
      ∀ off, 368 ≤ off → off < 376 →
        post.mem (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
        (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem
          (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off))
    (hLiveState :
      (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_LIVE →
      post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
        STATE_LIVE) :
    let ms := cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest
    let e0 := readEwma (c.acctOrEmpty cfg.key).data
    ∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
      let e1 := readEwma a'.data
      EwmaImmutableEq e1 e0 ∧
      e1.ewmaPrice = cpiNewP ∧ e1.lastCrankSlot = c.slot ∧
      (e0.state = STATE_SETTLING →
        e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
        e1.state = (if cpiNewP == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
      (e0.state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) ∧
      (∀ k, k ≠ cfg.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k) := by
  let ms := cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid hB
    (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid hB
    (j := 1) (by simp) hnd1
  have hDj01 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hI0 hI1 hDj01
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPad2 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hD0 : (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)).toNat =
      (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hDisj01 : ∀ x : UInt64,
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat ≤
        x.toNat →
      x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
        88 + (c.acctOrEmpty cfg.key).data.size →
      ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat +
           88 + (c.acctOrEmpty mkt.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) := by
    intro x hlo hhi hIn1
    rcases hDj01 with h1 | h2
    · omega
    · omega
  have hSerByte : ∀ off, off < 376 →
      (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty cfg.key).data off := fun off hoff => by
    have hS := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid hB
      (j := 0) (by simp) hnd0 off (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [SvmState.readU8] using hS
  obtain ⟨a', hAcc', hSz', hRead'⟩ := commitTx_slot0_readback c
    (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid post hB hLive
    (by simp) hnd0 (by
      simp only [List.getElem_cons_zero]
      omega)
    (fun x hlo hhi => hPostOut x (by omega) (by omega) (by omega) (by omega) (by omega)
      (hDisj01 x (by omega) (by omega)))
    (fun hWF => by
      simp only [List.getElem_cons_zero, hWrt] at hWF
      cases hWF)
  simp only [List.getElem_cons_zero] at hAcc' hSz' hRead'
  have hOffNat : ∀ off, off < 376 →
      (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + off :=
    fun off hoff => by
      have hO : (UInt64.ofNat off).toNat = off := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by
        rw [hD0, hO]
        omega), hD0, hO]
  have hBytePres : ∀ off, off < 376 →
      off ≠ 4 → ¬ (336 ≤ off ∧ off < 344) → ¬ (352 ≤ off ∧ off < 360) → ¬ (368 ≤ off ∧ off < 376) →
      byteArrayRead a'.data off = byteArrayRead (c.acctOrEmpty cfg.key).data off := by
    intro off hoff h4 h336 h352 h368
    rw [hRead' off (by omega),
      hPostOut (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (hDisj01 _ (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega))]
    exact hSerByte off hoff
  have hImm : EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data) :=
    ewmaImmutableEq_of_bytes
      (fun off hoff => hBytePres off (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun off h1 h2 => hBytePres off (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun off h1 h2 => hBytePres off (by omega) (by omega) (by omega) (by omega) (by omega))
  have hSettledPres : (readEwma a'.data).settledPrice =
      (readEwma (c.acctOrEmpty cfg.key).data).settledPrice :=
    ewo_ba_u64_eq fun k hk => hBytePres _ (by
      rw [show EwoOff.settledPrice.toNat = 344 from rfl]
      omega) (by
      rw [show EwoOff.settledPrice.toNat = 344 from rfl]
      omega) (by
      rw [show EwoOff.settledPrice.toNat = 344 from rfl]
      omega) (by
      rw [show EwoOff.settledPrice.toNat = 344 from rfl]
      omega) (by
      rw [show EwoOff.settledPrice.toNat = 344 from rfl]
      omega)
  have hEwmaEq : (readEwma a'.data).ewmaPrice = cpiNewP :=
    (ewo_ba_readU64_of_mem (d := a'.data)
      (p0 := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)
      (post := post) (off := 336) (by omega) (by omega) hD0 hRead').trans hEwmaP
  have hLastEq : (readEwma a'.data).lastCrankSlot = c.slot :=
    (ewo_ba_readU64_of_mem (d := a'.data)
      (p0 := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)
      (post := post) (off := 352) (by omega) (by omega) hD0 hRead').trans hLastSl
  have hStRB : (readEwma a'.data).state = post.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) := by
    have h4 := hRead' 4 (by omega)
    exact h4
  have hFrame : ∀ k, k ≠ cfg.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k := by
    intro k hk0 hk1
    exact commitTx_crank_other_accts_unchanged c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid post hB hLive (by simp) hnd0 hnd1
      (fun x hAcc hNot0 hNot1 => by
        simp only [List.getElem_cons_zero] at hNot0
        exact hPostOut x hAcc (fun h4 => hNot0 ⟨by omega, by omega⟩)
          (fun hIn => hNot0 ⟨by omega, by omega⟩) (fun hIn => hNot0 ⟨by omega, by omega⟩)
          (fun hIn => hNot0 ⟨by omega, by omega⟩) hNot1)
      k hk0 hk1
  refine ⟨a', hAcc', hImm, hEwmaEq, hLastEq, fun hSet => ?_, fun hLv => ?_, hFrame⟩
  · obtain ⟨hStEq, hLLPMem⟩ := hSettleState hSet
    have hLLPEq : (readEwma a'.data).lastLivePrice =
        (readEwma (c.acctOrEmpty cfg.key).data).lastLivePrice :=
      ewo_ba_u64_eq fun k hk => by
        rw [show EwoOff.lastLivePrice.toNat = 368 from rfl]
        rw [hRead' (368 + k) (by omega), hLLPMem (368 + k) (by omega) (by omega)]
        exact hSerByte (368 + k) (by omega)
    exact ⟨hSettledPres, hLLPEq, hStRB.trans hStEq⟩
  · exact ⟨hStRB.trans (hLiveState hLv), hSettledPres⟩

theorem ewo_live_parseOracleFeed_pyth_facts
    {c : Chain} {pid : Pubkey} {cfg mkt liveFeed ewoPda percProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {curSlot curTs rawP rawC : UInt64} {s1 : SvmState}
    (hB : AgaveTxBounds c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix)
    (hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd2 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[2]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat)
    (hSlEq : curSlot = c.slot) (hTsEq : curTs = c.unixTimestamp)
    (hS1Mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem x)
    (hPF : parseOracleFeed
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeed)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeedOwner)
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.liveFeedId)
      (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind))
      ((s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.flags) &&&
        FLAG_PIN_LIVE_FID) != 0)
      true
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge))
      curSlot curTs s1 = .ok (rawP, rawC) s1) :
    let e0 := readEwma (c.acctOrEmpty cfg.key).data
    let lData := (c.acctOrEmpty liveFeed.key).data
    let pv := readPythV2 lData
    e0.feedKind ≤ FEED_SWITCHBOARD ∧
    (0 < rawP → rawP ≤ MAX_PRICE) ∧
    (0 < rawP → e0.feedKind = FEED_PYTH_V2 →
      PythOff.minSize.toNat ≤ lData.size ∧
      pv.disc = DISC_PYTH_V2 ∧ pv.verLevel = 1 ∧
      0 < pv.rawPrice ∧ (pv.rawPrice >>> 63) = 0 ∧
      pythFreshOk pv c.slot c.unixTimestamp e0.maxFeedAge ∧
      pythScaleOk pv.rawPrice pv.rawConf pv.rawExpo rawP rawC) ∧
    (rawP = 0 → e0.feedKind = FEED_PYTH_V2 →
      ¬ pythFreshOk pv c.slot c.unixTimestamp e0.maxFeedAge) := by
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  simp only [List.getElem_cons_zero] at hI0
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) (by omega)
  have hFkEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind) =
      (readEwma (c.acctOrEmpty cfg.key).data).feedKind := by
    have h6 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.feedKind).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + 6 := by
      rw [u64_add_toNat_noWrap (by
        rw [hD0, show EwoOff.feedKind.toNat = 6 from rfl]
        omega), hD0, show EwoOff.feedKind.toNat = 6 from rfl]
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 6 (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1Mem _ (by omega)).trans hR
  have hMAEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge) =
      (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge := by
    have h272 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + 272 := by
      rw [u64_add_toNat_noWrap (by
        rw [hD0, show EwoOff.maxFeedAge.toNat = 272 from rfl]
        omega), hD0, show EwoOff.maxFeedAge.toNat = 272 from rfl]
    have h1 : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge) =
        (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).readU64
          (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge) :=
      readU64_eq_of_inSpanNat (by omega) fun x hx =>
        hS1Mem x (by
          unfold inSpanNat at hx
          omega)
    have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 272 (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero] at hR
    exact h1.trans (by
      rw [show EwoOff.maxFeedAge = UInt64.ofNat 272 from rfl]
      exact hR)
  obtain ⟨hFtLe, _, _, hMaxP⟩ := parseOracleFeed_type_size_max hPF
  rw [hFkEq] at hFtLe
  refine ⟨hFtLe, hMaxP, fun hPos hPy => ?_, fun hZero hPy => ?_⟩
  · rw [hFkEq, hPy, hMAEq, hSlEq, hTsEq] at hPF
    obtain ⟨_, hSz, hDisc, hVl, _, hPrPos, hPrSign, hDisj⟩ :=
      parseOracleFeed_pyth_slot_ok hB (j := 2) (by simp) hnd2 hS1Mem hPF
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz hDisc hVl hPrPos hPrSign hDisj
    rcases hDisj with ⟨hP0, _, _, _⟩ | ⟨hFresh, hScale, _, _⟩
    · exact absurd (hP0 ▸ hPos) (UInt64.lt_irrefl 0)
    · exact ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale⟩
  · rw [hFkEq, hPy, hMAEq, hSlEq, hTsEq] at hPF
    obtain ⟨_, _, _, _, _, _, _, hDisj⟩ :=
      parseOracleFeed_pyth_slot_ok hB (j := 2) (by simp) hnd2 hS1Mem hPF
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hDisj
    rcases hDisj with ⟨_, _, _, hNF⟩ | ⟨_, _, hPos, _⟩
    · exact hNF
    · exact absurd (hZero ▸ hPos) (UInt64.lt_irrefl 0)

end Percolator.Oracles.Proofs
