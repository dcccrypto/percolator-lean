import LeanSVM.Verify
import LeanSVM.Verify.Token2022Specs
import Percolator.RewardModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM Input CPI Verify Verify.DoStep Verify.SvmPeel Verify.MathSpecs
open Percolator Percolator.RewardModule
namespace Percolator.Verify.TypedRewardModuleSpecs
instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (m : AccountView) : PureOp (isNativeMint m) := by
  unfold isNativeMint
  infer_instance
instance (a b c d : AccountView) : PureOp (checkInitializedTokAcc a b c d) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) (ty : UInt16) : PureOp (rejectMintExt tm len ty) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) : PureOp (checkToken2022MintTlv tm len) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  svm_symexec h
  have hmem : MemStackOr s s₁₇ (fun _ => False) := by svm_pres_close
  have ordered : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, call, h⟩ := SymExec.step_bind h
  unfold sysSha256 at call
  split at call
  · cases call
  cases call
  svm_peel_all h
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
  intro x hx
  apply Eq.trans (writeBytes_stack_preserves_acc_mem _ _ _ _ ?_ hx)
  · exact hmem x fun h => h.elim (fun _ => by omega) False.elim
  simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
  omega
theorem rewardModule_deposit_claim_conserved (input : Ptr) (s sBid sClaim sDisp : SvmState) : (handleSubmitBid input s
    = .ok () sBid → ∃ bidder cfg epochAcc bidReceipt, nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s =
    .ok bidReceipt s ∧ nextCursor bidReceipt s = .ok bidder s ∧ s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ 0 < s.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s.readU8 (dataPtr epochAcc + EpochOff.settled) = 0 ∧ readPubkey s (keyPtr epochAcc) = readPubkey s (dataPtr cfg +
    RewOff.activeEpochAcc)) ∧ (handleClaimQuote input s = .ok () sClaim → ∃ bidder cfg epochAcc bidReceipt
    quoteVault, s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (dataPtr epochAcc + EpochOff.settled) = 1
    ∧ s.readU32 (dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧ readPubkey s (dataPtr bidReceipt + BidOff.bidder)
    = readPubkey s (keyPtr bidder) ∧ readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)
    ∧ s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧ (dispatch input s = .ok () sDisp → ∃ ix :
    LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨ s.readU8 ix.ptr = 3 ∨
    s.readU8 ix.ptr = 4) ∧ (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧ epochQuotePaidNat Q B Bv + epochRolloverNat
    Q B Bv = Q) ∧ (∀ Q Bv (bids : List Nat), (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
    epochQuotePaidNat Q bids.sum Bv ∧ epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧ (spansDisjoint RewOff.percProg 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.market 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧ spansDisjoint RewOff.dex 32
    RewOff.rolloverQuote 8 ∧ spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧ spansDisjoint RewOff.market
    32 RewOff.totalTargetBurned 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, epochQuotePaid_le_pot, batch_solvency_all_bidders_claimable, by
    unfold spansDisjoint
    decide⟩
  all_goals intro h
  case refine_3 =>
    unfold dispatch at h
    svm_symexec h
    svm_peel_branches h
    all_goals exact ⟨ix, by simp_all only [beq_iff_eq, UInt64.add_zero, true_or, or_true]⟩
  all_goals
    first | unfold handleSubmitBid at h | unfold handleClaimQuote at h
    unfold checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    first | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, hcursor, hcursor_1, hcursor_2, ?_⟩
          | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, quoteVault, ?_⟩
    repeat' first | assumption | apply And.intro
private abbrev Stamp (c progKey dexKey marketKey : Ptr) (bump : UInt8) (s s' : SvmState) : Prop := s'.readU32 (c +
    RewOff.magic) = MAGIC_REWARD ∧ s'.readU8 (c + RewOff.pdaBump) = bump ∧ readPubkey s' (c + RewOff.percProg) =
    readPubkey s progKey ∧ readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧ readPubkey s' (c + RewOff.market)
    = readPubkey s marketKey ∧ s'.readU64 (c + RewOff.activeEpochId) = 0 ∧ s'.readU64 (c + RewOff.activeQuote) = 0
    ∧ s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧ s'.readU64 (c + RewOff.pendingClaims) = 0 ∧ s'.readU64 (c +
    RewOff.totalQuoteSpent) = 0 ∧ s'.readU64 (c + RewOff.totalTargetBurned) = 0
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (ix : LeanSVM.ByteSlice)
    : Prop := readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧ s.readU64 (dex + ABI.accDataLenOffset) =
    DexOff.size ∧ s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧ readPubkey s (ownerPtr mkt) = readPubkey s
    (keyPtr percProg) ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (dataPtr mkt +
    MktOff.magic) = MAGIC_MARKET ∧ readPubkey s (keyPtr dex) = readPubkey s (dataPtr mkt + MktOff.dex) ∧ readPubkey
    s (keyPtr quoteMint) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧ readPubkey s (keyPtr rewAuthPda) =
    readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ∧ ((dataPtr cfg).toNat + 400 < 2 ^ 64 → spansDisjoint
    (dataPtr cfg) 400 (keyPtr percProg) 32 → spansDisjoint (dataPtr cfg) 400 (keyPtr dex) 32 → spansDisjoint
    (dataPtr cfg) 400 (keyPtr mkt) 32 → ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat → ACC_MEM_LO.toNat ≤ (keyPtr
    dex).toNat → ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat → (keyPtr percProg).toNat + 32 ≤ 2 ^ 64 → (keyPtr
    dex).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr
    mkt.keyPtr (s.readU8 (ix.ptr + 1)) s s')
private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {bump mode qDec tDec : UInt8} {tail : SolanaM Unit}
    {pre s t : SvmState} (room : c.toNat + 400 < 2 ^ 64) (dp : spansDisjoint c 400 progKey 32)
    (dd : spansDisjoint c 400 dexKey 32) (dm : spansDisjoint c 400 marketKey 32)
    (ap : ACC_MEM_LO.toNat ≤ progKey.toNat) (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat)
    (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64) (nd : dexKey.toNat + 32 ≤ 2 ^ 64)
    (nm : marketKey.toNat + 32 ≤ 2 ^ 64) (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : (do
      zeroWords c 0 (RewOff.size >>> 3)
      storeU32 c RewOff.magic MAGIC_REWARD
      storeU8  c RewOff.pdaBump bump
      storeU8  c RewOff.burnMode mode
      storeU8  c RewOff.quoteDecimals qDec
      storeU8  c RewOff.targetDecimals tDec
      pubkeyCopy (c + RewOff.percProg)      progKey
      pubkeyCopy (c + RewOff.dex)           dexKey
      pubkeyCopy (c + RewOff.market)        marketKey
      tail) s = .ok () t) (keeps : ∀ u, tail u = .ok () t →
      memEqOutside t.mem u.mem (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352)) :
    Stamp c progKey dexKey marketKey bump pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  svm_symexec h
  have frame := keeps _ h
  have zeroed := (zeroWords_exact c 0 50 _ _ (show c.toNat + 0 + 50 * 8 < 2^64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    have preserved : t.readU64 (c + off) = s₁.readU64 (c + off) := by svm_frame_close
    rw [preserved]
    exact readU64_of_mem_zero _ _ (by omega) fun x hx hy =>
      zeroed x (show c.toNat + 0 ≤ x.toNat by omega) (show x.toNat < c.toNat + 0 + 50 * 8 by omega)
  repeat' first | apply And.intro | exact zero _ (by decide) (by decide) | svm_pres_close
/-- A guarded read-only prefix can be discarded when both arms reach the same continuation. -/
private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right
theorem rewardModule_init_pins_authorities (input : Ptr) (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitReward input s = .ok () s') : ∃ (n : UInt64) (cfg dex mkt
    percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice), Input.parseIxOnly input s =
    .ok (n, cfg, ix, progId) s ∧ s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) =
    readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + 0) = 0 ∧
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  svm_symexec h
  replace h := skipChecks h
  svm_peel_fast h
  replace h := skipChecks h
  svm_peel_fast h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := ite_jp_pureM_ok h
  svm_peel_fast h
  replace h := skipChecks h
  svm_peel_fast h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  svm_peel_fast h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  svm_peel_fast h
  obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
  svm_peel_fast h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  svm_peel_fast h
  replace h := skipChecks h
  svm_peel_fast h
  refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 13 with_reducible assumption
  intro room dp dd dm ap ad am np nd nm
  apply stamp_ok room dp dd dm ap ad am np nd nm (verify_acc_mem _ _ _ _ s sV hSp hHi verified) h
  intro u run
  svm_symexec +split run
  all_goals svm_frame_close
theorem rewardModule_epoch_layout_valid :
    EpochOff.claimedBids + 8 ≤ EpochOff.size ∧ EpochOff.size % 8 == 0 ∧
    spansDisjoint EpochOff.claimedQuote 8 EpochOff.claimedBids 8 ∧
    spansDisjoint EpochOff.quotePaid 8 EpochOff.claimedBids 8 := by
  unfold spansDisjoint
  decide

/-- When a resolved market's sub-minimum drain sets `virtBids = 0`, `nextReserveRateU64` never
    divides by zero or overflows and always returns a rate in `[MIN_RATE_E6, MAX_RATE_E6]`. -/
theorem rewardModule_nextReserveRate_virtZero_ok (prevRate Q B : UInt64) (s : SvmState)
    (hLo : MIN_RATE_E6 ≤ prevRate) (hHi : prevRate ≤ MAX_RATE_E6) (hQ : 0 < Q.toNat)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ r s', nextReserveRateU64 prevRate Q B 0 s = .ok r s' ∧
      MIN_RATE_E6 ≤ r ∧ r ≤ MAX_RATE_E6 := by
  unfold nextReserveRateU64
  have hMin : MIN_RATE_E6.toNat = 1 := rfl
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hHalf : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
  have hPos : POS_SCALE.toNat = 1_000_000 := rfl
  have hLoN := UInt64.le_iff_toNat_le.mp hLo
  have hHiN := UInt64.le_iff_toNat_le.mp hHi
  let upCap := if prevRate ≥ MAX_RATE_E6 >>> 1 then MAX_RATE_E6 else prevRate <<< 1
  have hUp : MIN_RATE_E6.toNat ≤ upCap.toNat ∧ upCap.toNat ≤ MAX_RATE_E6.toNat := by
    dsimp only [upCap]
    split
    · omega
    · rename_i hp
      have h1 := mt UInt64.le_iff_toNat_le.mpr hp
      have hsh : (prevRate <<< 1).toNat = prevRate.toNat * 2 := by
        change (prevRate <<< (1 : UInt64)).toNat = _
        rw [UInt64.toNat_shiftLeft]
        simp only [show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hUpLo : MIN_RATE_E6 ≤ upCap := UInt64.le_iff_toNat_le.mpr hUp.1
  have hUpHi : upCap ≤ MAX_RATE_E6 := UInt64.le_iff_toNat_le.mpr hUp.2
  by_cases hc : (B ≥ 0 && B > 0 && Q > 0) = true
  · rw [ite_eq_left hc]
    by_cases hq : B / Q ≥ 1_000_000
    · rw [ite_eq_left hq]
      exact ⟨upCap, s, rfl, hUpLo, hUpHi⟩
    · rw [ite_eq_right hq]
      have hlt := mt UInt64.le_iff_toNat_le.mpr hq
      rw [UInt64.toNat_div, show (1_000_000 : UInt64).toNat = 1_000_000 from rfl] at hlt
      have hdm := Nat.div_add_mod B.toNat Q.toNat
      have hmod := Nat.mod_lt B.toNat hQ
      have hmul1 : Q.toNat * (B.toNat / Q.toNat) ≤ Q.toNat * 999_999 :=
        Nat.mul_le_mul_left _ (by omega)
      have hBound : B.toNat * POS_SCALE.toNat / Q.toNat < 2 ^ 64 := by
        rw [hPos]
        have hmul2 := Nat.mul_lt_mul_of_pos_right (show B.toNat < 1_000_000 * Q.toNat by omega)
          (show 0 < 1_000_000 by decide)
        rw [Nat.mul_assoc, Nat.mul_comm Q.toNat, ← Nat.mul_assoc] at hmul2
        have hdiv2 : B.toNat * 1_000_000 / Q.toNat < 1_000_000_000_000 :=
          (Nat.div_lt_iff_lt_mul hQ).mpr hmul2
        omega
      have hQne : Q ≠ 0 := fun hz => by simp [hz] at hQ
      obtain ⟨cr, s', hcr, -, -, -⟩ := LeanSVM.Math.mulDiv64_succeeds B POS_SCALE Q s hQne hBound hSp
      let r1 := if cr < MIN_RATE_E6 then MIN_RATE_E6 else cr
      have hr1 : MIN_RATE_E6 ≤ r1 := by
        dsimp only [r1]
        split
        · exact UInt64.le_refl _
        · rename_i h1
          have := mt UInt64.lt_iff_toNat_lt.mpr h1
          exact UInt64.le_iff_toNat_le.mpr (by omega)
      refine ⟨if r1 > upCap then upCap else r1, s', (bind_ok_iff ..).mpr ⟨cr, s', hcr, rfl⟩, ?_, ?_⟩
      · split
        · exact hUpLo
        · exact hr1
      · split
        · exact hUpHi
        · rename_i h2
          have := mt UInt64.lt_iff_toNat_lt.mpr h2
          exact UInt64.le_iff_toNat_le.mpr (by omega)
  · rw [ite_eq_right hc]
    have hB0 : B = 0 := by
      by_cases hbz : B = 0
      · exact hbz
      · have hQpos : Q > 0 := UInt64.lt_iff_toNat_lt.mpr hQ
        have hb0 : (0 : UInt64) ≤ B := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
        have hbPos : B > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => hbz (UInt64.toNat_inj.mp hz))
        exact absurd (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb0, decide_eq_true hbPos⟩,
          decide_eq_true hQpos⟩) hc
    subst hB0
    rw [ite_eq_right (by decide)]
    have hsh : (prevRate >>> 1).toNat = prevRate.toNat / 2 := by
      change (prevRate >>> (1 : UInt64)).toNat = _
      rw [UInt64.toNat_shiftRight]
      simp only [show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    refine ⟨_, s, rfl, ?_, ?_⟩
    · split
      · exact UInt64.le_refl _
      · rename_i h1
        have := mt UInt64.lt_iff_toNat_lt.mpr h1
        exact UInt64.le_iff_toNat_le.mpr (by omega)
    · split
      · decide
      · exact UInt64.le_iff_toNat_le.mpr (by omega)

private theorem stackSp_sub8 {s s1 : SvmState} (hSp : StackRoom s 8)
    (hsp : s1.stackSp = s.stackSp ∨ s1.stackSp = s.stackSp - 8) :
    s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  have hSp1 := hSp.1
  have hSp2 := hSp.2
  rcases hsp with hs | hs
  · rw [hs]
    exact ⟨Nat.sub_le _ _, hSp2⟩
  · rw [hs, u64_sub_toNat_noWrap (show (8 : UInt64).toNat ≤ s.stackSp.toNat from hSp1)]
    exact ⟨Nat.le_refl _, by omega⟩

private theorem maxEpochPotU64_succeeds (r : UInt64) (s : SvmState) (hSp : StackRoom s 8) :
    ∃ mp s1, maxEpochPotU64 r s = .ok mp s1 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      s1.slot = s.slot ∧
      (s1.stackSp = s.stackSp ∨ s1.stackSp = s.stackSp - 8) ∧
      s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  unfold maxEpochPotU64
  by_cases hz : r == 0
  · simp only [hz, ↓reduceIte]
    exact ⟨_, s, rfl, memEqOutside_refl _ _, rfl, Or.inl rfl, Nat.sub_le _ _, hSp.2⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hrNe : r ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
    have hrPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hrNe (UInt64.toNat_inj.mp h)
    by_cases hq : MAX_VIRT_BIDS / r > 0xFFFFFFFFFFFFFFFF / POS_SCALE
    · simp only [hq, ↓reduceIte]
      exact ⟨_, s, rfl, memEqOutside_refl _ _, rfl, Or.inl rfl, Nat.sub_le _ _, hSp.2⟩
    · simp only [hq, ↓reduceIte]
      have hMaxNat : (0xFFFFFFFFFFFFFFFF / POS_SCALE : UInt64).toNat = 18_446_744_073_709 := by decide
      have hqLe : (MAX_VIRT_BIDS / r).toNat ≤ 18_446_744_073_709 :=
        hMaxNat ▸ Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr hq)
      have hPosNat : POS_SCALE.toNat = 1_000_000 := rfl
      have hVirtNat : MAX_VIRT_BIDS.toNat = 4_611_686_018_427_387_903 := by decide
      have hDivNat : (MAX_VIRT_BIDS / r).toNat = MAX_VIRT_BIDS.toNat / r.toNat := UInt64.toNat_div ..
      have hRemNat : (MAX_VIRT_BIDS % r).toNat = MAX_VIRT_BIDS.toNat % r.toNat := UInt64.toNat_mod ..
      have hFracLt : floorMulDiv (MAX_VIRT_BIDS % r).toNat POS_SCALE.toNat r.toNat < POS_SCALE.toNat := by
        unfold floorMulDiv
        rw [Nat.div_lt_iff_lt_mul hrPos, Nat.mul_comm POS_SCALE.toNat]
        exact Nat.mul_lt_mul_of_pos_right (hRemNat ▸ Nat.mod_lt _ hrPos) (by decide)
      obtain ⟨frac, s1, hmd, hqFrac, hsp, _⟩ :=
        Math.mulDiv64_succeeds (MAX_VIRT_BIDS % r) POS_SCALE r s hrNe
          (Nat.lt_trans hFracLt (by decide)) hSp.1
      have hMeta := MathSpecs.mulDiv64_preservesMeta (MAX_VIRT_BIDS % r) POS_SCALE r s frac s1 hmd
      have hSumLt : ((MAX_VIRT_BIDS / r) * POS_SCALE).toNat + frac.toNat < 2 ^ 64 := by
        have hMulEq : ((MAX_VIRT_BIDS / r) * POS_SCALE).toNat = (MAX_VIRT_BIDS / r).toNat * POS_SCALE.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by
            rw [hPosNat]
            omega)]
        rw [hMulEq, hqFrac]
        by_cases hEq : (MAX_VIRT_BIDS / r).toNat = 18_446_744_073_709
        · have hMod := (Nat.div_add_mod MAX_VIRT_BIDS.toNat r.toNat).symm
          have hModLt := Nat.mod_lt MAX_VIRT_BIDS.toNat hrPos
          have hR250 : r.toNat = 250_000 := by
            rw [hDivNat] at hEq
            rw [hEq, hVirtNat] at hMod
            rw [hVirtNat] at hModLt
            have hGe : r.toNat * 18_446_744_073_709 ≤ 4_611_686_018_427_387_903 := by
              rw [hMod]
              exact Nat.le_add_right _ _
            have hLt : 4_611_686_018_427_387_903 < r.toNat * 18_446_744_073_710 := by omega
            omega
          have hFrac250 : (MAX_VIRT_BIDS % r).toNat * POS_SCALE.toNat / r.toNat = 551_612 := by
            rw [hRemNat, hR250, hVirtNat, hPosNat]
          rw [hEq, hFrac250, hPosNat]
          omega
        · unfold floorMulDiv at hFracLt
          rw [hPosNat] at hFracLt ⊢
          omega
      have hAdd := (checkedAdd64_ok_iff ((MAX_VIRT_BIDS / r) * POS_SCALE) frac
        ((MAX_VIRT_BIDS / r) * POS_SCALE + frac) s1 s1).mpr
        ⟨hSumLt, rfl, u64_add_toNat_noWrap hSumLt, rfl⟩
      refine ⟨_, s1, (bind_ok_iff ..).mpr ⟨frac, s1, hmd, hAdd⟩,
        WritesWithin.mulDiv64_stack_frame _ _ _ _ _ _ hSp.1 hSp.2 hmd, hMeta.1, hsp, stackSp_sub8 hSp hsp⟩

private theorem getSlot_succeeds (s : SvmState) (hSp : StackRoom s 41)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s1, getSlot s = .ok s.slot s1 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have hSp1 := hSp.1
  have hSp2 := hSp.2
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h40' : ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := by decide
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (show (40 : UInt64).toNat ≤ s.stackSp.toNat by omega)
  have hNe : s.stackSp - 40 ≠ 0 := fun hz => by
    have := congrArg UInt64.toNat hz
    rw [hSub, UInt64.toNat_zero] at this
    omega
  have hAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨s2, hClk, hRd, -, -, -, -⟩ :=
    (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hNe (by omega) (by omega)
  have hFull : getSlot s = .ok s.slot s2 := by
    unfold getSlot stackAlloc rawStackAlloc
    dsimp only
    rw [h40', bind_ok_iff]
    refine ⟨s.stackSp - 40, { s with stackSp := s.stackSp - 40 }, rfl, (bind_ok_iff ..).mpr ⟨0, s2, hClk, ?_⟩⟩
    refine (bind_ok_iff ..).mpr ⟨(), s2, rfl, ?_⟩
    unfold loadU64 rawLoadU64
    rw [UInt64.add_zero, hRd]
  have hMem : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hOut (x : UInt64) (hx : ¬ x.toNat < STACK_MEM_HI.toNat) (k : UInt64) (hk : k.toNat ≤ 32)
        (v : UInt64) (st : SvmState) : (st.writeU64 (s.stackSp - 40 + k) v).mem x = st.mem x := by
      have hAdd := u64_add_toNat_noWrap (a := s.stackSp - 40) (b := k) (by omega)
      exact CPI.mem_writeU64_outside_nat st _ x v (by omega) (Or.inr (by omega))
    unfold sysGetClock at hClk
    rw [ite_eq_right (fun hz => hNe (beq_iff_eq.mp hz)), ite_eq_right (fun hb => by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hb
      omega)] at hClk
    cases hClk
    intro x hx
    dsimp only
    rw [hOut x hx 32 (by decide), hOut x hx 24 (by decide), hOut x hx 16 (by decide),
      hOut x hx 8 (by decide)]
    exact CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega))
  exact ⟨s2, hFull, hMem⟩

private theorem startEpoch_tail_writes (cfg epochAcc : AccountView)
    (curSlot endSlot newId epochPot excessRoll virtBids : UInt64) (s s' : SvmState)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (h : (do
      let eData := dataPtr epochAcc
      zeroWords eData 0 (EpochOff.size >>> 3)
      storeU32 eData EpochOff.magic MAGIC_EPOCH
      storeU8  eData EpochOff.settled 0
      pubkeyCopy (eData + EpochOff.cfg) (keyPtr cfg)
      storeU64 eData EpochOff.epochId newId
      storeU64 eData EpochOff.quotePot epochPot
      storeU64 eData EpochOff.virtBids virtBids
      storeU64 eData EpochOff.startSlot curSlot
      storeU64 eData EpochOff.endSlot endSlot
      let cData := dataPtr cfg
      pubkeyCopy (cData + RewOff.activeEpochAcc) (keyPtr epochAcc)
      storeU64 cData RewOff.activeEpochId newId
      storeU64 cData RewOff.activeQuote epochPot
      storeU64 cData RewOff.rolloverQuote excessRoll
      log64 EVT_EPOCH_START newId epochPot virtBids endSlot) s = .ok () s') :
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = virtBids ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
    s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = excessRoll := by
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals svm_frame_close

private theorem startEpoch_pot_tail (cfg epochAcc : AccountView)
    (mktTerminal : Bool) (pulled : UInt64) (s0 s' : SvmState)
    (_hSp : StackRoom s0 57)
    (_hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (_hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (h : startEpochTail cfg epochAcc mktTerminal pulled s0 = .ok () s') :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
    (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
    (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
      0 < totalPot ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      ∀ B : Nat, 0 < B →
        epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
        epochRolloverNat totalPot.toNat B 0 = 0) := by
  unfold startEpochTail at h
  svm_symexec h
  obtain ⟨maxPot, sMax, _, h⟩ := SymExec.step_bind h
  let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
  let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
  let isDust := mktTerminal && (totalPot < minBatch || totalPot == 1)
  let epochPot : UInt64 := if isDust || totalPot ≤ maxPot then totalPot else maxPot
  let excessRoll : UInt64 := totalPot - epochPot
  have hGate : totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot) := hreq
  have hSub : totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot := by
    intro hlt
    rcases hGate with hge | htr
    · exfalso
      have := UInt64.le_iff_toNat_le.mp hge
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact htr
  have hSum : epochPot + excessRoll = totalPot := by
    dsimp only [epochPot, excessRoll]
    by_cases hc : (isDust || totalPot ≤ maxPot) = true
    · rw [ite_eq_left hc, UInt64.sub_self, UInt64.add_zero]
    · rw [ite_eq_right hc]
      have hLe : maxPot ≤ totalPot := by
        have : ¬ (totalPot ≤ maxPot) := fun hle => hc (by simp [hle])
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (by
          have := mt UInt64.le_iff_toNat_le.mpr this
          omega))
      have hmLe := UInt64.le_iff_toNat_le.mp hLe
      have htLt : totalPot.toNat < 2 ^ 64 := totalPot.toBitVec.isLt
      exact UInt64.toNat_inj.mp (by
        rw [u64_add_toNat_noWrap (by
          rw [u64_sub_toNat_noWrap hmLe]
          omega), u64_sub_toNat_noWrap hmLe]
        omega)
  have hPost : ∃ virtBids : UInt64,
      (isDust = true → virtBids = 0) ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = virtBids ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = excessRoll := by
    rcases (do_ite_ok_iff ..).mp h with ⟨hcD, hv⟩ | ⟨hcD, hv⟩
    · obtain ⟨virtBids, sV, hv1, hvRest⟩ := SymExec.step_bind hv
      rcases (pure_ok_iff ..).mp hv1 with ⟨rfl, rfl⟩
      iterate 5 obtain ⟨_, _, _, hvRest⟩ := SymExec.step_bind hvRest
      obtain ⟨w1, w2, w3, w4⟩ := startEpoch_tail_writes cfg epochAcc _ _ _ epochPot excessRoll 0 _ s'
        hC hE hDisj hvRest
      exact ⟨0, fun _ => rfl, w1, w2, w3, w4⟩
    · obtain ⟨virtBids, sV, _, hvRest⟩ := SymExec.step_bind hv
      iterate 5 obtain ⟨_, _, _, hvRest⟩ := SymExec.step_bind hvRest
      obtain ⟨w1, w2, w3, w4⟩ := startEpoch_tail_writes cfg epochAcc _ _ _ epochPot excessRoll virtBids _ s'
        hC hE hDisj hvRest
      exact ⟨virtBids, fun hT => absurd hT hcD, w1, w2, w3, w4⟩
  obtain ⟨virtBids, hvZero, p1, p2, p3, p4⟩ := hPost
  refine ⟨hGate, hSub, p1.trans p3.symm, ?_, ?_⟩
  · rw [p3, p4]
    exact hSum
  · rintro ⟨hm, hcase⟩
    have hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled := by
      rcases hcase with hlt | h1
      · exact (hSub hlt).2
      · change 0 < totalPot
        dsimp only [totalPot]
        rw [h1]
        decide
    have hDustT : isDust = true := by
      dsimp only [isDust]
      rw [hm]
      rcases hcase with hlt | h1
      · simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hlt
      · simp only [Bool.true_and, Bool.or_eq_true, beq_iff_eq]
        exact Or.inr h1
    have hEpEq : epochPot = totalPot := by
      dsimp only [epochPot]
      rw [hDustT]
      simp
    have hExEq : excessRoll = 0 := by
      dsimp only [excessRoll]
      rw [hEpEq, UInt64.sub_self]
    refine ⟨hPos, p1.trans hEpEq, p3.trans hEpEq, p4.trans hExEq, p2.trans (hvZero hDustT), fun B hB => ?_⟩
    unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
    rw [ite_eq_right (fun hz => absurd hz (by omega)), Nat.add_zero, Nat.mul_div_cancel _ hB]
    exact ⟨rfl, Nat.sub_self _⟩

/-- Constructive terminal-dust liveness for `startEpochTail`: whenever `mktTerminal = true`,
    `0 < totalPot`, and `totalPot < minBatch ∨ totalPot = 1` (with non-wrapping arithmetic and
    disjoint `cfg`/`epochAcc` accounts + 57B stack room), `startEpochTail` succeeds and writes
    `virtBids = 0`, `quotePot = activeQuote = totalPot`, and `rolloverQuote = 0`. -/
theorem startEpochTail_terminal_dust_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 400 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 400 (keyPtr epochAcc) 32)
    (hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hDust : s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled <
      s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ∨
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled = 1)
    (hEpNW : (s0.readU64 (dataPtr cfg + RewOff.activeEpochId)).toNat + 1 < 2 ^ 64)
    (hSlotNW : s0.slot.toNat + (s0.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64) :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 := by
  let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
  let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
  let resRate := s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)
  let epSlots := s0.readU64 (dataPtr cfg + RewOff.epochSlots)
  let curEpId := s0.readU64 (dataPtr cfg + RewOff.activeEpochId)
  obtain ⟨maxPot, sMax, hMaxOk, hMaxMem, hMaxSlot, hMaxSpEq, hMaxSp⟩ :=
    maxEpochPotU64_succeeds resRate s0 (hSp.mono (by omega))
  have hSp1 := hSp.1
  have hStackMax : StackRoom sMax 41 := ⟨by omega, hMaxSp.2⟩
  have hAlignMax : sMax.stackSp.toNat % 8 = 0 := by
    rcases hMaxSpEq with hs | hs
    · rw [hs]
      exact hAlign
    · rw [hs]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h8Le : (8 : UInt64).toNat ≤ s0.stackSp.toNat := by
        rw [h8]
        exact Nat.le_trans (by decide) hSp1
      rw [u64_sub_toNat_noWrap h8Le, h8]
      omega
  obtain ⟨sSlot, hSlotOk, hSlotMem⟩ := getSlot_succeeds sMax hStackMax hAlignMax
  have hBound : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMaxEqC : ∀ off : UInt64, off.toNat + 8 ≤ 400 →
      sMax.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := fun off ho =>
    readU64_eq_of_mem_agree (by
      have := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
      omega) fun x hx => hMaxMem x (by
        have hx0 := hx.1
        have := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
        omega)
  have hSlotEqC : ∀ off : UInt64, off.toNat + 8 ≤ 400 →
      sSlot.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := fun off ho =>
    (readU64_eq_of_mem_agree (by
      have := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
      omega) fun x hx => hSlotMem x (by
        have hx0 := hx.1
        have := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
        omega)).trans (hMaxEqC off ho)
  have hDustBool : (true && (decide (totalPot < minBatch) || (totalPot == 1))) = true := by
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact hDust
  have hGateBool : (decide (totalPot ≥ minBatch) || (true && decide (totalPot > 0))) = true := by
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hPos
  obtain ⟨_, sZ, hZOk, _⟩ := ExecAuto.exec_zeroWords (dataPtr epochAcc) 0 (EpochOff.size >>> 3) sSlot (by
    have hSz : ((EpochOff.size >>> 3).toNat * 8) = 112 := by decide
    rw [UInt64.toNat_zero, Nat.add_zero, hSz]
    exact hE)
  have subDisj {a b sz1 off : UInt64} (hA : a.toNat + sz1.toNat < 2 ^ 64)
      (hFit : off.toNat + 32 ≤ sz1.toNat) (hD : spansDisjoint a sz1 b 32) :
      (a + off).toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (a + off) 32 b 32 := by
    have hNw := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine ⟨by omega, ?_⟩
    unfold spansDisjoint at hD ⊢
    rw [h32] at hD ⊢
    rcases hD with hl | hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨hEOff8, hDisjEC⟩ := subDisj (sz1 := 112) (off := EpochOff.cfg) hE (by decide) hKDE
  obtain ⟨hCOff296, hDisjCE⟩ := subDisj (sz1 := 400) (off := RewOff.activeEpochAcc) hC (by decide) hKDC
  have hPk1 {st : SvmState} := (pubkeyCopy_ok_iff (dataPtr epochAcc + EpochOff.cfg) (keyPtr cfg) st _
    hDisjEC hEOff8 hKC).mpr rfl
  have hPk2 {st : SvmState} := (pubkeyCopy_ok_iff (dataPtr cfg + RewOff.activeEpochAcc) (keyPtr epochAcc) st _
    hDisjCE hCOff296 hKE).mpr rfl
  have hAddTot : checkedAdd64 (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) pulled s0 = .ok totalPot s0 :=
    checkedAdd64_succeeds _ _ _ hPotNW
  have hAddSlot : checkedAdd64 sMax.slot epSlots sSlot = .ok (sMax.slot + epSlots) sSlot :=
    checkedAdd64_succeeds _ _ _ (hMaxSlot ▸ hSlotNW)
  have hGateOk : SolanaM.require (totalPot >= minBatch || (true && totalPot > 0)) RErr.belowMinBatch s0 =
      .ok () s0 := (require_ok_iff ..).mpr ⟨hGateBool, rfl⟩
  have hNewIdOk : checkedAdd64 curEpId 1 sSlot = .ok (curEpId + 1) sSlot :=
    checkedAdd64_succeeds _ _ _ hEpNW
  have hLdEpSlots : loadU64 (dataPtr cfg) RewOff.epochSlots sMax = .ok epSlots sMax :=
    (loadU64_ok_iff ..).mpr ⟨by simp [epSlots, hMaxEqC RewOff.epochSlots (by decide)], rfl⟩
  have hLdEpId : loadU64 (dataPtr cfg) RewOff.activeEpochId sSlot = .ok curEpId sSlot :=
    (loadU64_ok_iff ..).mpr ⟨by simp [curEpId, hSlotEqC RewOff.activeEpochId (by decide)], rfl⟩
  have stepEx {α : Type} {f : SolanaM α} {g : α → SolanaM Unit} {a : α} {s1 s2 : SvmState}
      (hf : f s1 = .ok a s2) (hg : ∃ s3, g a s2 = .ok () s3) : ∃ s3, (f >>= g) s1 = .ok () s3 :=
    let ⟨s3, h3⟩ := hg
    ⟨s3, (bind_ok_iff ..).mpr ⟨a, s2, hf, h3⟩⟩
  have hRun : ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' := by
    unfold startEpochTail
    refine stepEx rfl (stepEx hAddTot (stepEx rfl (stepEx rfl (stepEx hGateOk (stepEx hMaxOk ?_)))))
    dsimp only
    rw [hDustBool]
    simp only [Bool.true_or, ↓reduceIte, UInt64.sub_self]
    refine stepEx rfl (stepEx hLdEpSlots (stepEx hSlotOk (stepEx hAddSlot
      (stepEx hLdEpId (stepEx hNewIdOk (stepEx hZOk (stepEx rfl (stepEx rfl (stepEx hPk1 ?_)))))))))
    iterate 5 apply stepEx rfl
    apply stepEx hPk2
    iterate 3 apply stepEx rfl
    exact ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := hRun
  obtain ⟨-, -, -, -, hFin⟩ := startEpoch_pot_tail cfg epochAcc true pulled s0 s' hSp hAccC hAccE hC hE hDisj hs'
  obtain ⟨-, hQ, hA, hR, hV, -⟩ := hFin ⟨rfl, hDust⟩
  exact ⟨s', hs', hV, hQ, hA, hR⟩

/-- Non-vacuous terminal-market `StartEpoch` soundness: every successful `handleStartEpoch` executes
    `startEpochTail` on `mktTerminal = (!mktIsLive || mktStatus == STATUS_RESOLVED)` and measured
    `pulled`, enforces `totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)` on the actual
    `RolloverQuote + pulled` and `MinBatchQuote` fields, conserves `activeQuote + rolloverQuote = totalPot`
    in post-state memory, and on terminal dust (`totalPot < minBatch ∨ totalPot = 1`) sets
    `virtBids = 0`, `quotePot = activeQuote = totalPot`, and `rolloverQuote = 0`. -/
theorem rewardModule_startEpoch_resolved_submin_clears (input : Ptr) (s s' : SvmState)
    (h : handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt →
        pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 →
        ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat →
        (dataPtr cfg).toNat + 400 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 →
        spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B →
            epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  let cfg := v.2.1
  let n := v.1
  let ix := v.2.2.1
  let progId := v.2.2.2
  have hparse' : parseIxOnly input s = .ok (n, cfg, ix, progId) s := hparse
  suffices hGoal : ∃ (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt →
        pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' by
    obtain ⟨stTail, pulled, hZ, hP, hT⟩ := hGoal
    exact ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg,
      ix, progId, stTail, pulled, hparse', hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, hZ, hP, hT, fun hr ha hb hc hd he =>
        startEpoch_pot_tail cfg epochAcc _ _ stTail s' hr ha hb hc hd he hT⟩
  have hCfgEq : v.2.1 = cfg := rfl
  rcases (do_ite_ok_iff ..).mp h with ⟨hc1, h1⟩ | ⟨hc1, h1⟩
  · svm_symexec h1
    rcases (do_ite_ok_iff ..).mp h1 with ⟨hc2, h2⟩ | ⟨hc2, h2⟩
    · svm_symexec h2
      have hLiveT : (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
          s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
          s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET) = true := by
        simp only [Bool.and_eq_true] at hc1 hc2 ⊢
        exact ⟨hc1, hc2⟩
      have hMagic : (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET) = true := hc2
      rcases (do_ite_ok_iff ..).mp h2 with ⟨hAv, h3⟩ | ⟨hAv, h3⟩
      · obtain ⟨preQ, sPreQ, hPre, h3⟩ := SymExec.step_bind h3
        rcases (loadU64_ok_iff ..).mp hPre with ⟨hPreQ, hPreSt⟩
        rw [hPreSt, hPreQ] at h3
        iterate 9 obtain ⟨_, _, _, h3⟩ := SymExec.step_bind h3
        obtain ⟨_, stCpi, _, h3⟩ := SymExec.step_bind h3
        obtain ⟨postQ, sPostQ, hPost, h3⟩ := SymExec.step_bind h3
        rcases (loadU64_ok_iff ..).mp hPost with ⟨hPostQ, hPostSt⟩
        rw [hPostSt, hPostQ] at h3
        obtain ⟨pulled, stTail, hSub, hTail⟩ := SymExec.step_bind h3
        rcases (checkedSub64_ok_iff ..).mp hSub with ⟨-, hPulled, -, hSubSt⟩
        rw [hSubSt, hPulled, hMagic] at hTail
        exact ⟨stCpi, stCpi.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64),
          fun hz => by
            simp only [hLiveT, ↓reduceIte] at hz
            rw [hz] at hAv
            exact absurd hAv (by decide),
          fun _ => rfl, by simpa only [hLiveT, ↓reduceIte, Bool.not_true, Bool.false_or] using (hCfgEq ▸ hTail)⟩
      · rw [hMagic] at h3
        have hAv0 : s.readU64 (dataPtr mkt + MktOff.rewardAccrued) = 0 :=
          UInt64.toNat_inj.mp (by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            have := mt UInt64.lt_iff_toNat_lt.mpr hAv
            omega)
        exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by
            simp only [hLiveT, ↓reduceIte, hAv0]
            decide),
          by simpa only [hLiveT, ↓reduceIte, Bool.not_true, Bool.false_or] using (hCfgEq ▸ h3)⟩
    · svm_symexec h2
      have hMagicF : (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET) = false :=
        Bool.eq_false_iff.mpr hc2
      rw [hMagicF] at h2
      have hLiveF : (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
          s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
          s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET) = false := by
        rw [hMagicF, Bool.and_false]
      exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by
          simp only [hLiveF, Bool.false_eq_true, ↓reduceIte]
          decide),
        by simpa only [hLiveF, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or] using (hCfgEq ▸ h2)⟩
  · svm_symexec h1
    have hLiveF : (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET) = false := by
      rw [Bool.eq_false_iff.mpr hc1, Bool.false_and]
    exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by
        simp only [hLiveF, Bool.false_eq_true, ↓reduceIte]
        decide),
      by simpa only [hLiveF, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or] using (hCfgEq ▸ h1)⟩

end Percolator.Verify.TypedRewardModuleSpecs
