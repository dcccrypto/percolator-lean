import Percolator.Reward.Proofs.RewardStartFundedFwd
import Percolator.Reward.Proofs.RewardClaimLivenessPrep
import Percolator.Verify.TypedRewardModuleSpecs

/-!
# Percolator.Reward.Proofs.RewardStartFundedExec

Core-free forward execution of REAL compiled `RewardModule.dispatch` Op 1 (`StartEpoch`) under
`fundedCreditCpi avail` in `.committed` mode (`linked = [pubkeyToBytes percProg]`), proving
`dispatch ACC_MEM_LO s0 = .ok () sFinal`, `startEpochTail` witness, exact `quoteVault` credit,
and exact 3-region memory frame (`cfg` data, `ep` data, `qVault` SPL amount).

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

private theorem store_accs7_corefree (p2 p3 p4 p5 p6 p7 p8 : Ptr) (s0 : SvmState)
    (hSp0 : s0.stackSp = STACK_MEM_HI) :
    ∃ a7 sA7,
      (∀ (f : Ptr → SolanaM Unit),
        (do
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 p2
          storeU64 accs7 8 p3
          storeU64 accs7 16 p4
          storeU64 accs7 24 p5
          storeU64 accs7 32 p6
          storeU64 accs7 40 p7
          storeU64 accs7 48 p8
          f accs7) s0 = f a7 sA7) ∧
      sA7.readU64 a7 = p2 ∧ sA7.readU64 (a7 + 8) = p3 ∧ sA7.readU64 (a7 + 16) = p4 ∧
      sA7.readU64 (a7 + 24) = p5 ∧ sA7.readU64 (a7 + 32) = p6 ∧ sA7.readU64 (a7 + 40) = p7 ∧
      sA7.readU64 (a7 + 48) = p8 ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sA7.mem x = s0.mem x) ∧
      sA7.stackSp = STACK_MEM_HI - 56 ∧
      sA7.cpiHandler = s0.cpiHandler ∧ sA7.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA7.cpiBaselineMem = s0.cpiBaselineMem ∧ sA7.txDataAllocated = s0.txDataAllocated ∧
      sA7.callerProgramId = s0.callerProgramId ∧
      sA7.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA7.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sA7.slot = s0.slot := by
  let a7 : Ptr := STACK_MEM_HI - 56
  have hA7Nat : a7.toNat = STACK_MEM_HI.toNat - 56 := by decide
  have hStLo : 1024 ≤ STACK_MEM_HI.toNat := by decide
  have hStMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOff (k : UInt64) (hk : k.toNat ≤ 48) : (a7 + k).toNat = a7.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hFitLe (k : UInt64) (hk : k.toNat ≤ 48) : (a7 + k).toNat + 8 ≤ 2 ^ 64 := by
    have := hOff k hk
    omega
  have hDisj (a b : UInt64) (ha : a.toNat ≤ 48) (hb : b.toNat ≤ 48)
      (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      spansDisjoint (a7 + a) 8 (a7 + b) 8 := by
    unfold spansDisjoint
    have := hOff a ha
    have := hOff b hb
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hDisj0 (b : UInt64) (hb : 8 ≤ b.toNat ∧ b.toNat ≤ 48) : spansDisjoint a7 8 (a7 + b) 8 := by
    simpa [UInt64.add_zero] using hDisj 0 b (by decide) hb.2 (Or.inl hb.1)
  let sA7 : SvmState :=
    (((((((({ s0 with stackSp := a7 }).writeU64 (a7 + 0) p2).writeU64 (a7 + 8) p3).writeU64
      (a7 + 16) p4).writeU64 (a7 + 24) p5).writeU64 (a7 + 32) p6).writeU64
      (a7 + 40) p7).writeU64 (a7 + 48) p8)
  refine ⟨a7, sA7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro f
    have hAlloc : stackAlloc 56 s0 = .ok a7 { s0 with stackSp := a7 } := by
      unfold stackAlloc rawStackAlloc
      rw [hSp0]
      rfl
    rw [bind_ok hAlloc]
    rfl
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (by omega) (hDisj0 48 (by decide)).symm,
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 40 (by decide)) (by omega) (hDisj0 40 (by decide)).symm,
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 32 (by decide)) (by omega) (hDisj0 32 (by decide)).symm,
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 24 (by decide)) (by omega) (hDisj0 24 (by decide)).symm,
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 16 (by decide)) (by omega) (hDisj0 16 (by decide)).symm,
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 8 (by decide)) (by omega) (hDisj0 8 (by decide)).symm]
    simp [UInt64.add_zero]
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (hFitLe 8 (by decide))
          (hDisj 48 8 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 40 (by decide)) (hFitLe 8 (by decide))
          (hDisj 40 8 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 32 (by decide)) (hFitLe 8 (by decide))
          (hDisj 32 8 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 24 (by decide)) (hFitLe 8 (by decide))
          (hDisj 24 8 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 16 (by decide)) (hFitLe 8 (by decide))
          (hDisj 16 8 (by decide) (by decide) (Or.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (hFitLe 16 (by decide))
          (hDisj 48 16 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 40 (by decide)) (hFitLe 16 (by decide))
          (hDisj 40 16 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 32 (by decide)) (hFitLe 16 (by decide))
          (hDisj 32 16 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 24 (by decide)) (hFitLe 16 (by decide))
          (hDisj 24 16 (by decide) (by decide) (Or.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (hFitLe 24 (by decide))
          (hDisj 48 24 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 40 (by decide)) (hFitLe 24 (by decide))
          (hDisj 40 24 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 32 (by decide)) (hFitLe 24 (by decide))
          (hDisj 32 24 (by decide) (by decide) (Or.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (hFitLe 32 (by decide))
          (hDisj 48 32 (by decide) (by decide) (Or.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 40 (by decide)) (hFitLe 32 (by decide))
          (hDisj 40 32 (by decide) (by decide) (Or.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [sA7]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hFitLe 48 (by decide)) (hFitLe 40 (by decide))
          (hDisj 48 40 (by decide) (by decide) (Or.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _
  · intro x hx
    have hOut (k : UInt64) (hk : k.toNat ≤ 48) : ¬ inSpan (a7 + k) 8 x := by
      unfold inSpan
      have := hOff k hk
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    dsimp only [sA7]
    rw [mem_writeU64_outside_span _ _ x _ (hFitLe 48 (by decide)) (hOut 48 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 40 (by decide)) (hOut 40 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 32 (by decide)) (hOut 32 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 24 (by decide)) (hOut 24 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 16 (by decide)) (hOut 16 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 8 (by decide)) (hOut 8 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hFitLe 0 (by decide)) (hOut 0 (by decide))]

private theorem startEpochTail_active_ne1_ok (cfg ep : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hF : StartEpochFrame cfg ep s0)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hMin1 : 1 ≤ s0.readU64 (dataPtr cfg + RewOff.minBatchQuote))
    (hGeMin : s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hNe1 : s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ≠ 1)
    (hRLo : MIN_RATE_E6 ≤ s0.readU64 (dataPtr cfg + RewOff.reserveRateE6))
    (hRHi : s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    ∃ s',
      startEpochTail cfg ep false pulled s0 = .ok () s' ∧
      1 ≤ (s'.readU64 (dataPtr ep + EpochOff.virtBids)).toNat ∧
      s'.readU64 (dataPtr ep + EpochOff.virtBids) ≤ MAX_VIRT_BIDS ∧
      (s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) = POS_SCALE →
        s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ≤ MAX_VIRT_BIDS →
        s'.readU64 (dataPtr ep + EpochOff.quotePot) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ∧
        s'.readU64 (dataPtr ep + EpochOff.virtBids) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled) := by
  let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
  let resRate := s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)
  have hMin1N : 1 ≤ (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)).toNat :=
    UInt64.le_iff_toNat_le.mp hMin1
  have hGeMinN : (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)).toNat ≤ totalPot.toNat :=
    UInt64.le_iff_toNat_le.mp hGeMin
  have h0V : (0 : UInt64).toNat = 0 := rfl
  have hTotPos : 0 < totalPot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hRLoN : MIN_RATE_E6.toNat ≤ resRate.toNat := UInt64.le_iff_toNat_le.mp hRLo
  have hMinRateN : MIN_RATE_E6.toNat = 1000 := rfl
  obtain ⟨s', hTerm, _, _, hNorm⟩ := startEpochTail_terminal_succeeds cfg ep pulled s0 hF hPotNW hTotPos
    (fun _ => ⟨by
      change 1 ≤ resRate.toNat
      omega, hRHi⟩)
  obtain ⟨maxPot, sMax, sVB, hMaxOk, _, hQpEq, _, _, _, hVbOk, hVbLo, hVbHi⟩ := hNorm ⟨hGeMin, hNe1⟩
  have hPosScaleEq : resRate = POS_SCALE → totalPot ≤ MAX_VIRT_BIDS →
      s'.readU64 (dataPtr ep + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr ep + EpochOff.virtBids) = totalPot := by
    intro hR1 hLeM
    have hMaxEq : maxPot = MAX_VIRT_BIDS ∧ 8 ≤ sMax.stackSp.toNat := by
      have hMaxOk1 : maxEpochPotU64 POS_SCALE s0 = .ok maxPot sMax := hR1 ▸ hMaxOk
      unfold maxEpochPotU64 at hMaxOk1
      simp only [show (POS_SCALE == 0) = false from by decide,
        show (MAX_VIRT_BIDS / POS_SCALE > 0xFFFFFFFFFFFFFFFF / POS_SCALE) = false from by decide,
        Bool.false_eq_true, ↓reduceIte] at hMaxOk1
      obtain ⟨frac, s1, hMd, hAdd⟩ := (bind_ok_iff ..).mp hMaxOk1
      have hSp8 : 8 ≤ s0.stackSp.toNat := (hF.hSp.mono (by decide)).1
      have hFrN : frac.toNat = 387903 := by
        have h := (Math.mulDiv64_ok_spec _ _ _ _ _ _ hSp8 hMd).2.1
        exact h.trans (by decide)
      unfold checkedAdd64 at hAdd
      obtain ⟨_, s2, hReqA, hPureA⟩ := (bind_ok_iff ..).mp hAdd
      have hS2Eq : s2 = s1 := ((require_ok_iff ..).mp hReqA).2
      have hResEq : MAX_VIRT_BIDS / POS_SCALE * POS_SCALE + frac = maxPot :=
        Option.some.inj (congrArg (fun r => match r with | .ok x _ => some x | .err _ _ => none) hPureA)
      have hStEq : s2 = sMax :=
        Option.some.inj (congrArg (fun r => match r with | .ok _ st => some st | .err _ _ => none) hPureA)
      have hMaxV : maxPot = MAX_VIRT_BIDS := by
        rw [← hResEq]
        apply UInt64.toNat_inj.mp
        have hM : (MAX_VIRT_BIDS / POS_SCALE * POS_SCALE).toNat = 4_611_686_018_427_000_000 := by decide
        have hV : MAX_VIRT_BIDS.toNat = 4_611_686_018_427_387_903 := by decide
        rw [u64_add_toNat_noWrap (by omega)]
        omega
      refine ⟨hMaxV, ?_⟩
      rw [← hStEq, hS2Eq]
      have hSp64 := hF.hSp.1
      rcases (Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMd).2.2.1 with hEqSp | hSubSp
      · rw [hEqSp]
        omega
      · rw [hSubSp, u64_sub_toNat_noWrap (by
          have : (8 : UInt64).toNat = 8 := rfl
          exact UInt64.le_iff_toNat_le.mpr (by omega))]
        have : (8 : UInt64).toNat = 8 := rfl
        omega
    have hEpEq : (if totalPot ≤ maxPot then totalPot else maxPot) = totalPot :=
      ite_eq_left (hMaxEq.1 ▸ hLeM)
    have hQp1 : s'.readU64 (dataPtr ep + EpochOff.quotePot) = totalPot := hQpEq.trans hEpEq
    have hVb1 : s'.readU64 (dataPtr ep + EpochOff.virtBids) = totalPot := by
      have hVbOk1 : computeVirtBidsU64 totalPot POS_SCALE sMax =
          .ok (s'.readU64 (dataPtr ep + EpochOff.virtBids)) sVB := by
        dsimp only [resRate, totalPot] at hR1 hEpEq
        rw [hR1, hEpEq] at hVbOk
        exact hVbOk
      unfold computeVirtBidsU64 at hVbOk1
      simp only [show ¬ (POS_SCALE > POS_SCALE) from by decide, ↓reduceIte] at hVbOk1
      obtain ⟨v, s1, hCeil, hReq⟩ := (bind_ok_iff ..).mp hVbOk1
      obtain ⟨_, s2, _, hPure⟩ := (bind_ok_iff ..).mp hReq
      have hVe : v = s'.readU64 (dataPtr ep + EpochOff.virtBids) :=
        Option.some.inj (congrArg (fun r => match r with | .ok x _ => some x | .err _ _ => none) hPure)
      have hSpec := (Math.mulDiv64Ceil_ok_spec totalPot POS_SCALE POS_SCALE v sMax s1 hMaxEq.2 hCeil).2.1
      apply UInt64.toNat_inj.mp
      rw [← hVe, hSpec]
      have hP : POS_SCALE.toNat = 1_000_000 := rfl
      rw [hP]
      omega
    exact ⟨hQp1, hVb1⟩
  have hNotLt : decide (totalPot < s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) = false :=
    decide_eq_false (UInt64.not_lt.mpr hGeMin)
  have hNe1B : (totalPot == 1) = false := beq_false_of_ne hNe1
  have hEq : startEpochTail cfg ep false pulled s0 = startEpochTail cfg ep true pulled s0 := by
    unfold startEpochTail
    have hAdd := checkedAdd64_succeeds (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) pulled s0 hPotNW
    have hReq1 : SolanaM.require (decide (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot) ||
        (false && decide (0 < totalPot))) RErr.belowMinBatch s0 = .ok () s0 :=
      require_succeeds _ _ _ (by simp [totalPot, hGeMin])
    have hReq2 : SolanaM.require (decide (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot) ||
        (true && decide (0 < totalPot))) RErr.belowMinBatch s0 = .ok () s0 :=
      require_succeeds _ _ _ (by simp [totalPot, hGeMin])
    change (loadU64 (dataPtr cfg) RewOff.rolloverQuote >>= _) s0 =
      (loadU64 (dataPtr cfg) RewOff.rolloverQuote >>= _) s0
    rw [bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.rolloverQuote s0 = .ok _ s0),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.rolloverQuote s0 = .ok _ s0),
      bind_ok hAdd, bind_ok hAdd,
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.minBatchQuote s0 = .ok _ s0),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.minBatchQuote s0 = .ok _ s0),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.reserveRateE6 s0 = .ok _ s0),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.reserveRateE6 s0 = .ok _ s0),
      bind_ok hReq1, bind_ok hReq2]
    dsimp only [totalPot] at hNotLt hNe1B
    simp only [hNotLt, hNe1B, Bool.false_or, Bool.and_false]
  rw [hEq]
  exact ⟨s', hTerm, hVbLo, hVbHi, hPosScaleEq⟩

/-- Executes `RewardModule.dispatch` Op 1 (`StartEpoch`) under `fundedCreditCpi avail` in
    `.committed` mode, returning post-CPI & final states with `startEpochTail` witness and
    3-region memory frame (`cfg` data, `ep` data, `qVault` SPL amount). -/
theorem startEpoch_funded_credit_run {c : Chain} {rewPid percProg cfgKey epKey dex mkt rewAuth
    qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct} {avail : UInt64}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg)
      [] startEpochIx rewPid)
    (hLkCfg : c.accts cfgKey = some cfg0) (hLkEp : c.accts epKey = some ep0)
    (hLkDex : c.accts dex = some dex0) (hLkMkt : c.accts mkt = some mkt0)
    (hLkDv : c.accts dexVault = some dv0) (hLkQv : c.accts qVault = some qv0)
    (hCfgOwn : cfg0.owner = rewPid) (hCfgSz : cfg0.data.size = 408)
    (hCfgMag : rewMagic cfg0.data = MAGIC_REWARD)
    (hCfgProg : rewPercProg cfg0.data = percProg)
    (hCfgDex : rewDex cfg0.data = dex) (hCfgMkt : rewMarket cfg0.data = mkt)
    (hCfgMint : rewQuoteMint cfg0.data = qMint) (hCfgQv : rewQuoteVault cfg0.data = qVault)
    (hAct0 : rewActiveQuote cfg0.data = 0)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data)
    (hRollNw : (rewRolloverQuote cfg0.data).toNat + avail.toNat < 2 ^ 64)
    (hGeMin : rewMinBatch cfg0.data ≤ rewRolloverQuote cfg0.data + avail)
    (hTotNe1 : rewRolloverQuote cfg0.data + avail ≠ 1)
    (hRLo : MIN_RATE_E6 ≤ rewReserveRate cfg0.data)
    (hRHi : rewReserveRate cfg0.data ≤ MAX_RATE_E6)
    (hEpNw : (rewActiveEpochId cfg0.data).toNat + 1 < 2 ^ 64)
    (hSlotNw : c.slot.toNat + (rewEpochSlots cfg0.data).toNat < 2 ^ 64)
    (hEpOwn : ep0.owner = rewPid) (hEpSz : ep0.data.size = 112) (hEpMag : epMagic ep0.data = 0)
    (hDexEx : dex0.executable = false)
    (hMktOwn : mkt0.owner = percProg) (hMktSz : mkt0.data.size = MktOff.size.toNat)
    (hMktEx : mkt0.executable = false)
    (hMktMag : byteArrayReadU32 mkt0.data MktOff.magic.toNat = MAGIC_MARKET)
    (hMktDex : byteArrayReadPubkey mkt0.data MktOff.dex.toNat = dex)
    (hMktId : byteArrayReadU64 mkt0.data MktOff.marketId.toNat = rewMarketId cfg0.data)
    (hMktRec : byteArrayReadPubkey mkt0.data MktOff.rewardRecipient.toNat = rewAuth)
    (hMktAvail : byteArrayReadU64 mkt0.data MktOff.rewardAccrued.toNat = avail)
    (hAvailPos : 0 < avail)
    (hMktStat : byteArrayRead mkt0.data MktOff.status.toNat = STATUS_ACTIVE)
    (hMintOwn : (c.acctOrEmpty qMint).owner = splTokenProgId)
    (hDvEx : dv0.executable = false)
    (hQvOwn : qv0.owner = splTokenProgId) (hQvSz : qv0.data.size = 165)
    (hQvEx : qv0.executable = false) (hQvAuth : byteArrayReadPubkey qv0.data 32 = rewAuth)
    (hQvNw : qv0.splAmount.toNat + avail.toNat < 2 ^ 64)
    (hPda : RewPdaReady cfgKey rewAuth rewPid (rewPdaBump cfg0.data)) :
    let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg
    let s0 : SvmState := { serializeTxWithCpi c ms [] startEpochIx rewPid (fundedCreditCpi avail) with
      linkedCalleeProgs := [pubkeyToBytes percProg] }
    ∃ sCpi sFinal,
      dispatch ACC_MEM_LO s0 = .ok () sFinal ∧
      startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail sCpi = .ok () sFinal ∧
      StartEpochFrame (S.slots.slotPtr 0) (S.slots.slotPtr 1) sCpi ∧
      sCpi.stackSp = STACK_MEM_HI - 56 - 632 ∧
      sCpi.slot = c.slot ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        sCpi.mem x = S.slots.sPre.mem x) ∧
      sCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = qv0.splAmount + avail ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 408 →
        sCpi.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat) ∧
      1 ≤ (sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat ∧
      sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) ≤ MAX_VIRT_BIDS ∧
      (rewReserveRate cfg0.data = POS_SCALE → rewRolloverQuote cfg0.data + avail ≤ MAX_VIRT_BIDS →
        sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) = rewRolloverQuote cfg0.data + avail ∧
        sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) = rewRolloverQuote cfg0.data + avail) := by
  intro ms s0
  have hS0Mem : s0.mem = S.slots.sPre.mem :=
    serializeTxWithCpi_mem c ms [] startEpochIx rewPid (fundedCreditCpi avail)
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId percProg).length = 10 := rfl
  have hRd8Eq (p : Ptr) : s0.readU8 p = S.slots.sPre.readU8 p := congrFun hS0Mem p
  have hRd32Eq (p : Ptr) : s0.readU32 p = S.slots.sPre.readU32 p := by
    change memReadU32 s0.mem p = memReadU32 S.slots.sPre.mem p
    rw [hS0Mem]
  have hRd64Eq (p : Ptr) : s0.readU64 p = S.slots.sPre.readU64 p := by
    change memReadU64 s0.mem p = memReadU64 S.slots.sPre.mem p
    rw [hS0Mem]
  have hRdPkEq (p : Ptr) : readPubkey s0 p = readPubkey S.slots.sPre p := by
    unfold readPubkey
    rw [hRd64Eq, hRd64Eq, hRd64Eq, hRd64Eq]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkCfg
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkEp
  have hA3 : S.slots.acct ⟨3, by omega⟩ = mkt0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkMkt
  have hA5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty qMint := rfl
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hK (j : Nat) (hj : j < 10) : readPubkey s0 (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, by omega⟩ :=
    (hRdPkEq _).trans (S.facts j (by omega)).key
  have hOwn (j : Nat) (hj : j < 10) :
      readPubkey s0 (ownerPtr (S.slots.slotPtr j)) = (S.slots.acct ⟨j, by omega⟩).owner :=
    (hRdPkEq _).trans (S.facts j (by omega)).owner
  have hPid : readPubkey s0 S.slots.progIdPtr = rewPid :=
    (hRdPkEq _).trans (serializeTx_progId_eq c ms [] startEpochIx rewPid S.bounds)
  have hParse0 := funded_parseIxOnly_mem_eq hS0Mem.symm (TxForward.fwd_parseIxOnly S.slots).run
  have hNc (j : Nat) (hj : j + 1 < 10) :
      AccountView.nextCursor (S.slots.slotPtr j) s0 = .ok (S.slots.slotPtr (j + 1)) s0 :=
    funded_nextCursor_mem_eq hS0Mem.symm (TxForward.fwd_nextCursor S.slots (i := j) (by omega)).run
  have hNd (j : Nat) (hj : j < 10) :
      RewardModule.requireNonDup (S.slots.slotPtr j) s0 = .ok () s0 := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup
    have hM : s0.readU8 (S.slots.slotPtr j) = ABI.nonDupMarker :=
      (hRd8Eq _).trans (S.slots.slot_info (S.nonDup ⟨j, by omega⟩)).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (S.slots.slotPtr j) s0 = .ok (s0.readU8 (S.slots.slotPtr j)) s0), hM]
    exact require_succeeds _ _ _ rfl
  have hWr (j : Nat) (hj : j < 10) (hw : metaIsWritable ms (S.slots.key ⟨j, by omega⟩) = true) :
      AccountView.isWritable (S.slots.slotPtr j) s0 = .ok true s0 := by
    have h1 := isWritable_fwd S ⟨j, by omega⟩ hw
    have hR := hRd8Eq (S.slots.slotPtr j + ABI.accIsWritableOffset)
    unfold AccountView.isWritable rawLoadU8 at h1 ⊢
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h1 ⊢
    rw [hR]
    exact congrArg (SvmStep.ok · s0) (SvmStep.ok.inj h1).1
  have hDL (j : Nat) (hj : j < 10) :
      AccountView.dataLen (S.slots.slotPtr j) s0 =
        .ok (UInt64.ofNat (S.slots.acct ⟨j, by omega⟩).data.size) s0 := by
    change SvmStep.ok (s0.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)) s0 = _
    rw [hRd64Eq, (S.facts j (by omega)).dataLen]
  have hCfgPk (o : UInt64) (ho : o.toNat + 32 ≤ 408) :
      readPubkey s0 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadPubkey cfg0.data o.toNat := by
    have h1 := (S.facts 0 (by omega)).readPubkey o (by
      rw [hA0, hCfgSz]
      exact ho)
    rw [hA0] at h1
    exact (hRdPkEq _).trans h1
  have hDispPull : dispatch ACC_MEM_LO s0 =
      startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
        (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 := by
    rw [dispatch_eq_start_funded S (by decide) (by decide)]
    unfold handleStartEpoch
    rw [bind_ok hParse0]
    dsimp only
    rw [bind_ok (require_succeeds _ _ _ (by
        rw [hLen10]
        decide)),
      bind_ok (hNc 0 (by omega)), bind_ok (hNc 1 (by omega)), bind_ok (hNc 2 (by omega)),
      bind_ok (hNc 3 (by omega)), bind_ok (hNc 4 (by omega)), bind_ok (hNc 5 (by omega)),
      bind_ok (hNc 6 (by omega)), bind_ok (hNc 7 (by omega)), bind_ok (hNc 8 (by omega))]
    simp only [Nat.reduceAdd]
    have hCfgChk : checkRewardCfg (S.slots.slotPtr 0) S.slots.progIdPtr s0 = .ok () s0 := by
      unfold checkRewardCfg
      have hMag0 : loadU32 (dataPtr (S.slots.slotPtr 0)) RewOff.magic s0 = .ok MAGIC_REWARD s0 := by
        change SvmStep.ok (s0.readU32 (dataPtr (S.slots.slotPtr 0) + 0)) s0 = _
        have h1 := (S.facts 0 (by omega)).readU32 0 (by
          rw [hA0, hCfgSz]
          decide)
        rw [hA0] at h1
        exact congrArg (SvmStep.ok · s0) ((hRd32Eq _).trans (h1.trans hCfgMag))
      rw [bind_ok (pubkeyEq_fwd ((hOwn 0 (by omega)).trans ((hA0 ▸ hCfgOwn).trans hPid.symm))),
        bind_ok (require_succeeds _ _ _ rfl), bind_ok (hDL 0 (by omega)),
        bind_ok (require_succeeds _ _ _ (by
          rw [hA0, hCfgSz]
          rfl)),
        bind_ok hMag0]
      exact require_succeeds _ _ _ (beq_self_eq_true _)
    rw [bind_ok (hNd 0 (by omega)), bind_ok (hNd 1 (by omega)), bind_ok (hNd 2 (by omega)),
      bind_ok (hNd 3 (by omega)), bind_ok (hNd 4 (by omega)), bind_ok (hNd 5 (by omega)),
      bind_ok (hNd 6 (by omega)), bind_ok (hNd 7 (by omega)), bind_ok (hNd 8 (by omega)),
      bind_ok (hNd 9 (by omega)),
      bind_ok (hWr 0 (by omega) (by
        change metaIsWritable ms cfgKey = true
        simp [metaIsWritable, ms, startEpochMetas])),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (hWr 1 (by omega) (by
        change metaIsWritable ms epKey = true
        simp [metaIsWritable, ms, startEpochMetas])),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok hCfgChk,
      bind_ok (pubkeyEq_fwd ((hOwn 1 (by omega)).trans ((hA1 ▸ hEpOwn).trans hPid.symm))),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (hDL 1 (by omega)),
      bind_ok (require_succeeds _ _ _ (by
        rw [hA1, hEpSz]
        rfl)),
      bind_ok (show loadU32 (dataPtr (S.slots.slotPtr 1)) 0 s0 = .ok 0 s0 by
        change SvmStep.ok (s0.readU32 (dataPtr (S.slots.slotPtr 1) + 0)) s0 = _
        have h1 := (S.facts 1 (by omega)).readU32 0 (by
          rw [hA1, hEpSz]
          decide)
        rw [hA1] at h1
        exact congrArg (SvmStep.ok · s0) ((hRd32Eq _).trans (h1.trans hEpMag))),
      bind_ok (require_succeeds _ _ _ (by decide)),
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote s0 = .ok 0 s0 by
        change SvmStep.ok (s0.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote)) s0 = _
        have h1 := (S.facts 0 (by omega)).readU64 RewOff.activeQuote (by
          rw [hA0, hCfgSz]
          decide)
        rw [hA0] at h1
        exact congrArg (SvmStep.ok · s0) ((hRd64Eq _).trans (h1.trans hAct0))),
      bind_ok (require_succeeds _ _ _ (by decide)),
      bind_ok (pubkeyEq_fwd ((hK 9 (by omega)).trans ((hCfgPk RewOff.percProg (by decide)).trans hCfgProg).symm)),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (pubkeyEq_fwd ((hK 2 (by omega)).trans ((hCfgPk RewOff.dex (by decide)).trans hCfgDex).symm)),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (pubkeyEq_fwd ((hK 3 (by omega)).trans ((hCfgPk RewOff.market (by decide)).trans hCfgMkt).symm)),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (pubkeyEq_fwd ((hK 5 (by omega)).trans ((hCfgPk RewOff.quoteMint (by decide)).trans hCfgMint).symm)),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (pubkeyEq_fwd ((hK 7 (by omega)).trans ((hCfgPk RewOff.quoteVault (by decide)).trans hCfgQv).symm)),
      bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (checkTokenOr2022Prog_spl_fwd (hK 8 (by omega))),
      bind_ok (requireKeyEq_fwd ((hOwn 5 (by omega)).trans ((hA5 ▸ hMintOwn).trans (hK 8 (by omega)).symm))),
      bind_ok (requireKeyEq_fwd ((hOwn 7 (by omega)).trans ((hA7 ▸ hQvOwn).trans (hK 8 (by omega)).symm))),
      bind_ok (hDL 7 (by omega)),
      bind_ok (require_succeeds _ _ _ (by
        rw [hA7, hQvSz]
        decide)),
      bind_ok (pubkeyEq_fwd (by
        have h1 := (S.facts 7 (by omega)).readPubkey 32 (by
          rw [hA7, hQvSz]
          decide)
        rw [hA7] at h1
        exact (hRdPkEq _).trans (h1.trans (hQvAuth.trans (hK 4 (by omega)).symm)))),
      bind_ok (require_succeeds _ _ _ rfl)]
  obtain ⟨a7, sA7, hA7Run, hA70, hA71, hA72, hA73, hA74, hA75, hA76, hA7Abv, hA7Sp,
    hA7Cpi, hA7Link, hA7Base, hA7Alloc, hA7Cal, hA7Priv, hA7Orig, hA7Sl⟩ :=
    store_accs7_corefree (S.slots.slotPtr 2) (S.slots.slotPtr 3) (S.slots.slotPtr 4)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) s0 rfl
  have hA7AbvPre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sA7.mem x = S.slots.sPre.mem x :=
    fun x hx => (hA7Abv x hx).trans (congrFun hS0Mem x)
  have hMaxLen : ∀ j (hj : j < 10),
      (S.slots.acct ⟨j, by
        rw [show ms.length = 10 from rfl]
        exact hj⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := fun j hj => by
    have hSz := S.sizes (S.slots.accMeta ⟨j, by omega⟩) (List.getElem_mem (by omega))
    have hMax : MAX_PERMITTED_DATA_LENGTH = MAX_ACCOUNT_DATA_LEN.toNat := rfl
    exact hMax ▸ hSz
  have hRoomA7 : StackRoom sA7 633 := by
    unfold StackRoom
    rw [hA7Sp]
    exact ⟨by decide, by decide⟩
  obtain ⟨sCpi, hCpiOk, hCpiSp, hCpiSl, hCpiFr, hCpiQv⟩ :=
    cpi_credit_fwd S hLkDex hLkMkt hLkDv hLkQv hDexEx hMktEx hDvEx hQvEx hQvSz hMaxLen hPda
      hA70 hA71 hA72 hA73 hA74 hA75 hA76 hRoomA7 hA7AbvPre
      hA7Cpi hA7Link hA7Base hA7Alloc hA7Cal hA7Priv hA7Orig hA7Sl
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hI0 hI1 hI7
  rw [hA0, hCfgSz] at hI0
  rw [hA1, hEpSz] at hI1
  rw [hA7, hQvSz] at hI7
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hCfgCpi64 (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      sCpi.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + o) (by omega) fun x hx => by
      apply hCpiFr x (by
        unfold inSpan at hx
        omega)
      intro hIn7
      exact slot_inSlotFull_disjoint S (i := 0) (j := 7) (by omega) (by omega) (by decide) (x := x)
        (by
          unfold inSlotFull inSpanNat
          rw [hA0, hCfgSz]
          unfold inSpan at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)
        (by
          unfold inSlotFull inSpanNat
          rw [hA7, hQvSz]
          unfold inSpan at hIn7
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega)
    have hPre := (S.facts 0 (by omega)).readU64 o (by
      rw [hA0, hCfgSz]
      exact ho)
    rw [hA0] at hPre
    exact hEq.trans hPre
  have hPreQv : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = qv0.splAmount := by
    have h1 := (S.facts 7 (by omega)).readU64 64 (by
      rw [hA7, hQvSz]
      decide)
    rw [hA7] at h1
    exact h1
  have h01Order : (S.slots.slotPtr 0).toNat + 88 + 408 ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + 88 + 112 ≤ (S.slots.slotPtr 0).toNat := by
    have hD01 : ∀ x, inSlotFull (S.slots.slotPtr 0) 408 x → inSlotFull (S.slots.slotPtr 1) 112 x → False :=
      fun x h0 h1 => slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide)
        (by
          rw [hA0, hCfgSz]
          exact h0)
        (by
          rw [hA1, hEpSz]
          exact h1)
    by_cases hLt : (S.slots.slotPtr 0).toNat ≤ (S.slots.slotPtr 1).toNat
    · left
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 1)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
    · right
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 0)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
  have hSpCpiVal : sCpi.stackSp = STACK_MEM_HI - 56 - 632 := hCpiSp.trans (congrArg (· - 632) hA7Sp)
  have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK1N : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hFrame : StartEpochFrame (S.slots.slotPtr 0) (S.slots.slotPtr 1) sCpi :=
    { hSp := by
        unfold StackRoom
        rw [hSpCpiVal]
        exact ⟨by decide, by decide⟩
      hAlign := by
        rw [hSpCpiVal]
        decide
      hAccC := by omega
      hAccE := by omega
      hC := by
        have : RewOff.size.toNat = 408 := rfl
        omega
      hE := by
        have : EpochOff.size.toNat = 112 := rfl
        omega
      hKC := by omega
      hKE := by omega
      hDisj := by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (112 : UInt64).toNat = 112 := rfl
        omega
      hKDC := by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      hKDE := by
        unfold spansDisjoint
        have : (112 : UInt64).toNat = 112 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      hEpNW := by
        rw [hCfgCpi64 RewOff.activeEpochId (by decide)]
        exact hEpNw
      hSlotNW := by
        rw [hCpiSl, hCfgCpi64 RewOff.epochSlots (by decide)]
        exact hSlotNw }
  obtain ⟨sFinal, hTailOk, hVbLo, hVbHi, hPosScale⟩ :=
    startEpochTail_active_ne1_ok (S.slots.slotPtr 0) (S.slots.slotPtr 1) avail sCpi hFrame
      (by
        rw [hCfgCpi64 RewOff.rolloverQuote (by decide)]
        exact hRollNw)
      (by
        rw [hCfgCpi64 RewOff.minBatchQuote (by decide)]
        exact hMin1)
      (by
        rw [hCfgCpi64 RewOff.minBatchQuote (by decide), hCfgCpi64 RewOff.rolloverQuote (by decide)]
        exact hGeMin)
      (by
        rw [hCfgCpi64 RewOff.rolloverQuote (by decide)]
        exact hTotNe1)
      (by
        rw [hCfgCpi64 RewOff.reserveRateE6 (by decide)]
        exact hRLo)
      (by
        rw [hCfgCpi64 RewOff.reserveRateE6 (by decide)]
        exact hRHi)
  have hPosScale' : rewReserveRate cfg0.data = POS_SCALE →
      rewRolloverQuote cfg0.data + avail ≤ MAX_VIRT_BIDS →
      sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) = rewRolloverQuote cfg0.data + avail ∧
      sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) = rewRolloverQuote cfg0.data + avail := by
    intro hR1 hLeM
    rw [hCfgCpi64 RewOff.reserveRateE6 (by decide), hCfgCpi64 RewOff.rolloverQuote (by decide)] at hPosScale
    exact hPosScale hR1 hLeM
  have hPostQ : sCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = qv0.splAmount + avail := by
    rw [hCpiQv, hPreQv]
  have hDispOk : dispatch ACC_MEM_LO s0 = .ok () sFinal := by
    rw [hDispPull]
    unfold startEpochPullAndTail
    have hMktMagRd : s0.readU32 (dataPtr (S.slots.slotPtr 3) + MktOff.magic) = MAGIC_MARKET := by
      have h1 := (S.facts 3 (by omega)).readU32 MktOff.magic (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRd32Eq _).trans (h1.trans hMktMag)
    have hMktDexRd : readPubkey s0 (dataPtr (S.slots.slotPtr 3) + MktOff.dex) = dex := by
      have h1 := (S.facts 3 (by omega)).readPubkey MktOff.dex (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRdPkEq _).trans (h1.trans hMktDex)
    have hMktIdRd : s0.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.marketId) = rewMarketId cfg0.data := by
      have h1 := (S.facts 3 (by omega)).readU64 MktOff.marketId (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRd64Eq _).trans (h1.trans hMktId)
    have hCfgIdRd : s0.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.marketId) = rewMarketId cfg0.data := by
      have h1 := (S.facts 0 (by omega)).readU64 RewOff.marketId (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at h1
      exact (hRd64Eq _).trans h1
    have hMktRecRd : readPubkey s0 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardRecipient) = rewAuth := by
      have h1 := (S.facts 3 (by omega)).readPubkey MktOff.rewardRecipient (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRdPkEq _).trans (h1.trans hMktRec)
    have hMktAvailRd : s0.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) = avail := by
      have h1 := (S.facts 3 (by omega)).readU64 MktOff.rewardAccrued (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRd64Eq _).trans (h1.trans hMktAvail)
    have hMktStatRd : s0.readU8 (dataPtr (S.slots.slotPtr 3) + MktOff.status) = STATUS_ACTIVE := by
      have h1 := (S.facts 3 (by omega)).readU8 MktOff.status (by
        rw [hA3, hMktSz]
        decide)
      rw [hA3] at h1
      exact (hRd8Eq _).trans (h1.trans hMktStat)
    have hBumpRd : sA7.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) = rewPdaBump cfg0.data := by
      have hB4 : RewOff.pdaBump.toNat = 4 := rfl
      have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.pdaBump) (by omega)
      have hPre := (S.facts 0 (by omega)).readU8 RewOff.pdaBump (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at hPre
      exact (hA7AbvPre _ (by omega)).trans hPre
    have hSubOk : checkedSub64 (qv0.splAmount + avail) qv0.splAmount Err.arithmeticOverflow sCpi =
        .ok avail sCpi := by
      have hGe : qv0.splAmount ≤ qv0.splAmount + avail := UInt64.le_iff_toNat_le.mpr (by
        rw [u64_add_toNat_noWrap hQvNw]
        omega)
      have hEq : qv0.splAmount + avail - qv0.splAmount = avail := by
        apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap hQvNw]
        omega
      simpa [hEq] using checkedSub64_succeeds (qv0.splAmount + avail) qv0.splAmount
        Err.arithmeticOverflow sCpi hGe
    have hStatNe : (STATUS_ACTIVE == STATUS_RESOLVED) = false := by decide
    rw [bind_ok (pubkeyEq_fwd ((hOwn 3 (by omega)).trans ((hA3 ▸ hMktOwn).trans (hK 9 (by omega)).symm)))]
    simp only [Bool.true_and]
    rw [bind_ok (hDL 3 (by omega))]
    simp only [hA3, hMktSz, show UInt64.ofNat MktOff.size.toNat = MktOff.size from rfl,
      beq_self_eq_true, ↓reduceIte]
    rw [bind_ok (show loadU32 (dataPtr (S.slots.slotPtr 3)) MktOff.magic s0 = .ok MAGIC_MARKET s0 from
          congrArg (SvmStep.ok · s0) hMktMagRd),
      bind_ok (pubkeyEq_fwd (hMktDexRd.trans (hK 2 (by omega)).symm)),
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 3)) MktOff.marketId s0 = .ok _ s0 from
        congrArg (SvmStep.ok · s0) hMktIdRd),
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.marketId s0 = .ok _ s0 from
        congrArg (SvmStep.ok · s0) hCfgIdRd),
      bind_ok (pubkeyEq_fwd (hMktRecRd.trans (hK 4 (by omega)).symm))]
    simp only [beq_self_eq_true, Bool.and_true]
    rw [bind_ok (show (pure true : SolanaM Bool) s0 = .ok true s0 from rfl)]
    simp only [↓reduceIte]
    rw [bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 3)) MktOff.rewardAccrued s0 = .ok avail s0 from
          congrArg (SvmStep.ok · s0) hMktAvailRd),
      bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 3)) MktOff.status s0 = .ok STATUS_ACTIVE s0 from
        congrArg (SvmStep.ok · s0) hMktStatRd)]
    simp only [Bool.not_true, hStatNe, Bool.false_or]
    rw [ite_eq_left hAvailPos,
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 7)) 64 s0 = .ok qv0.splAmount s0 from
        congrArg (SvmStep.ok · s0) ((hRd64Eq _).trans hPreQv))]
    refine (hA7Run _).trans ?_
    rw [bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump sA7 = .ok _ sA7 from
        congrArg (SvmStep.ok · sA7) hBumpRd),
      bind_ok hCpiOk,
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 7)) 64 sCpi = .ok (qv0.splAmount + avail) sCpi from
        congrArg (SvmStep.ok · sCpi) hPostQ),
      bind_ok hSubOk]
    exact hTailOk
  exact ⟨sCpi, sFinal, hDispOk, hTailOk, hFrame, hSpCpiVal, hCpiSl, hCpiFr, hPostQ, hCfgCpi64, hVbLo, hVbHi, hPosScale'⟩

end Percolator.Reward.Proofs
