import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.ExecAuto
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
  exact fun x hx => (writeBytes_stack_preserves_acc_mem _ _ _ _ (by
    simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
    omega) hx).trans (hmem x fun h => h.elim (fun _ => by omega) False.elim)
/-- Shared, signed account prefix of a bid and a claim. Both checks start at the actual transaction input. -/
def BidInput (input : Ptr) (s : SvmState) (cfg epoch receipt bidder : AccountView) (prog : Ptr) : Prop :=
  (∃ n ix, parseIxOnly input s = .ok (n, cfg, ix, prog) s) ∧ nextCursor cfg s = .ok epoch s ∧
  nextCursor epoch s = .ok receipt s ∧ nextCursor receipt s = .ok bidder s ∧
  s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) = readPubkey s prog ∧
  s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ readPubkey s (ownerPtr epoch) = readPubkey s prog ∧
  s.readU32 (dataPtr epoch + EpochOff.magic) = MAGIC_EPOCH ∧
  readPubkey s (dataPtr epoch + EpochOff.cfg) = readPubkey s (keyPtr cfg)

theorem rewardModule_deposit_claim_conserved (input : Ptr) (s sBid sClaim sDisp : SvmState) :
    (handleSubmitBid input s = .ok () sBid → ∃ bidder cfg epochAcc bidReceipt prog,
      BidInput input s cfg epochAcc bidReceipt bidder prog ∧ 0 < s.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
      s.readU8 (dataPtr epochAcc + EpochOff.settled) = 0 ∧
      readPubkey s (keyPtr epochAcc) = readPubkey s (dataPtr cfg + RewOff.activeEpochAcc)) ∧
    (handleClaimQuote input s = .ok () sClaim → ∃ bidder cfg epochAcc bidReceipt prog auth quoteVault,
      BidInput input s cfg epochAcc bidReceipt bidder prog ∧ nextCursor bidder s = .ok auth s ∧
      nextCursor auth s = .ok quoteVault s ∧ s.readU8 (dataPtr epochAcc + EpochOff.settled) = 1 ∧
      readPubkey s (ownerPtr bidReceipt) = readPubkey s prog ∧
      s.readU32 (dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
      readPubkey s (dataPtr bidReceipt + BidOff.cfg) = readPubkey s (keyPtr cfg) ∧
      readPubkey s (dataPtr bidReceipt + BidOff.epochAcc) = readPubkey s (keyPtr epochAcc) ∧
      readPubkey s (dataPtr bidReceipt + BidOff.bidder) = readPubkey s (keyPtr bidder) ∧
      s.readU64 (dataPtr bidReceipt + BidOff.epochId) = s.readU64 (dataPtr epochAcc + EpochOff.epochId) ∧
      readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)) ∧
    (dispatch input s = .ok () sDisp → ∃ n cfg ix prog,
      parseIxOnly input s = .ok (n, cfg, ix, prog) s ∧
      (s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨ s.readU8 ix.ptr = 3 ∨ s.readU8 ix.ptr = 4)) ∧
    (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧ epochQuotePaidNat Q B Bv + epochRolloverNat
    Q B Bv = Q) ∧ (∀ Q Bv (bids : List Nat), (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
    epochQuotePaidNat Q bids.sum Bv ∧ epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧ (spansDisjoint RewOff.percProg 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.market 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧ spansDisjoint RewOff.dex 32
    RewOff.rolloverQuote 8 ∧ spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧ spansDisjoint RewOff.market
    32 RewOff.totalTargetBurned 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, epochQuotePaid_le_pot, batch_solvency_all_bidders_claimable, ?_⟩
  case refine_4 =>
    unfold spansDisjoint
    decide
  all_goals intro h
  case refine_3 =>
    unfold dispatch at h
    svm_symexec h
    svm_peel_branches h
    all_goals exact ⟨_, _, ix, _, hparse, by simp_all only [beq_iff_eq, UInt64.add_zero, true_or, or_true]⟩
  all_goals
    first
    | unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
    | unfold handleClaimQuote checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    first | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, v.2.2.2, rewAuthPda, quoteVault, ?_, ?_⟩
          | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, v.2.2.2, ?_, ?_⟩
    all_goals
      try refine ⟨⟨_, _, hparse⟩, ?_⟩
      repeat' first | assumption | apply And.intro
private abbrev Stamp (c progKey dexKey marketKey : Ptr) (bump : UInt8) (mktId : UInt64) (s s' : SvmState) : Prop :=
  s'.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ s'.readU8 (c + RewOff.pdaBump) = bump ∧
  readPubkey s' (c + RewOff.percProg) = readPubkey s progKey ∧ readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧
  readPubkey s' (c + RewOff.market) = readPubkey s marketKey ∧ s'.readU64 (c + RewOff.activeEpochId) = 0 ∧
  s'.readU64 (c + RewOff.activeQuote) = 0 ∧ s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧ s'.readU64 (c +
  RewOff.pendingClaims) = 0 ∧ s'.readU64 (c + RewOff.totalQuoteSpent) = 0 ∧ s'.readU64 (c + RewOff.totalTargetBurned)
  = 0 ∧ s'.readU64 (c + RewOff.marketId) = mktId
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (ix : LeanSVM.ByteSlice)
    : Prop := readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧ s.readU64 (dex + ABI.accDataLenOffset) =
    DexOff.size ∧ s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧ readPubkey s (ownerPtr mkt) = readPubkey s
    (keyPtr percProg) ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (dataPtr mkt +
    MktOff.magic) = MAGIC_MARKET ∧ readPubkey s (keyPtr dex) = readPubkey s (dataPtr mkt + MktOff.dex) ∧ readPubkey
    s (keyPtr quoteMint) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧ readPubkey s (keyPtr rewAuthPda) =
    readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ∧ ((dataPtr cfg).toNat + 408 < 2 ^ 64 → spansDisjoint
    (dataPtr cfg) 408 (keyPtr percProg) 32 → spansDisjoint (dataPtr cfg) 408 (keyPtr dex) 32 → spansDisjoint
    (dataPtr cfg) 408 (keyPtr mkt) 32 → ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat → ACC_MEM_LO.toNat ≤ (keyPtr
    dex).toNat → ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat → (keyPtr percProg).toNat + 32 ≤ 2 ^ 64 → (keyPtr
    dex).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr
    mkt.keyPtr (s.readU8 (ix.ptr + 1)) (s.readU64 (dataPtr mkt + MktOff.marketId)) s s')
private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {bump mode qDec tDec : UInt8} {mktId : UInt64}
    {tail : SolanaM Unit} {pre s t : SvmState} (room : c.toNat + 408 < 2 ^ 64) (dp : spansDisjoint c 408 progKey 32)
    (dd : spansDisjoint c 408 dexKey 32) (dm : spansDisjoint c 408 marketKey 32) (ap : ACC_MEM_LO.toNat ≤ progKey.toNat)
    (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat) (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64)
    (nd : dexKey.toNat + 32 ≤ 2 ^ 64) (nm : marketKey.toNat + 32 ≤ 2 ^ 64)
    (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : (do
      zeroWords c 0 (RewOff.size >>> 3)
      storeU32 c RewOff.magic MAGIC_REWARD
      storeU8 c RewOff.pdaBump bump
      storeU8 c RewOff.burnMode mode
      storeU8 c RewOff.quoteDecimals qDec
      storeU8 c RewOff.targetDecimals tDec
      pubkeyCopy (c + RewOff.percProg) progKey
      pubkeyCopy (c + RewOff.dex) dexKey
      pubkeyCopy (c + RewOff.market) marketKey
      storeU64 c RewOff.marketId mktId
      tail) s = .ok () t)
    (keeps : ∀ u, tail u = .ok () t → memEqOutside t.mem u.mem
      (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352)) :
    Stamp c progKey dexKey marketKey bump mktId pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  svm_symexec h
  have frame := keeps _ h
  have zeroed := (zeroWords_exact c 0 51 _ _ (show c.toNat + 0 + 51 * 8 < 2^64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    rw [show t.readU64 (c + off) = s₁.readU64 (c + off) by svm_frame_close]
    exact readU64_of_mem_zero _ _ (by omega) fun x hx hy =>
      zeroed x (show c.toNat + 0 ≤ x.toNat by omega) (show x.toNat < c.toNat + 0 + 51 * 8 by omega)
  repeat' first | apply And.intro | exact zero _ (by decide) (by decide) | svm_pres_close
private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t := (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right
theorem rewardModule_init_pins_authorities (input : Ptr) (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitReward input s = .ok () s') : ∃ (n : UInt64) (cfg dex mkt
    percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice), Input.parseIxOnly input s =
    .ok (n, cfg, ix, progId) s ∧ s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) =
    readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + 0) = 0 ∧
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  svm_symexec h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_⟩
  repeat' first | with_reducible assumption | apply And.intro
  intro room dp dd dm ap ad am np nd nm
  refine stamp_ok room dp dd dm ap ad am np nd nm (verify_acc_mem _ _ _ _ s sV hSp hHi verified) h fun u run => ?_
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
  dsimp only
  split
  split
  rotate_left
  · rename_i hq
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div, Nat.not_le, Nat.div_lt_iff_lt_mul hQ] at hq
    obtain ⟨cr, s', hcr, -⟩ := LeanSVM.Math.mulDiv64_succeeds B POS_SCALE Q s (by grind)
      (Nat.div_lt_of_lt_mul (show B.toNat * 1000000 < Q.toNat * 2 ^ 64 by grind)) hSp
    exact ⟨_, s', (bind_ok_iff ..).mpr ⟨cr, s', hcr, rfl⟩, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩
  repeat' split
  all_goals exact ⟨_, s, rfl, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩
open LeanSVM.Verify.CheckedDispatch (bind_ok)
private theorem zeroWords_cpiTrace (base off count : UInt64) : PreservesCpiTrace (zeroWords base off count) := by
  suffices ∀ (n : Nat) (o c : UInt64), c.toNat = n → PreservesCpiTrace (zeroWords base o c) from this _ off count rfl
  intro n
  induction n with
  | zero =>
    intro o c hc s _ s' h
    rw [zeroWords.eq_def, dite_eq_left (beq_iff_eq.mpr (UInt64.toNat_inj.mp hc))] at h
    cases h
    rfl
  | succ k ih =>
    intro o c hc
    have hne : (c == 0) = false := beq_false_of_ne fun he => by
      have : c.toNat = 0 := congrArg UInt64.toNat he
      omega
    rw [zeroWords.eq_def, dite_eq_right (by simp [hne])]
    exact PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 base o 0) fun _ => ih (o + 8) (c - 1) (by
      rw [u64_sub_toNat_noWrap (hc ▸ Nat.le_add_left 1 k), show (1 : UInt64).toNat = 1 from rfl, hc]
      exact Nat.add_sub_cancel k 1)
private theorem mulDiv64Ceil_cpiTrace (a b d : UInt64) : PreservesCpiTrace (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil
  refine PreservesCpiTrace.bind (PreservesCpiTrace.require _ _) fun _ => PreservesCpiTrace.ite _
    (fun _ => PreservesCpiTrace.pure _) fun _ => PreservesCpiTrace.bind (fun _ _ _ h =>
      (MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h).elim (· ▸ rfl) (· ▸ rfl)) fun _ => ?_
  repeat' first | exact PreservesCpiTrace.pure _ | exact PreservesCpiTrace.of_pureM (PureM.checkedAdd64 _ _) |
    refine PreservesCpiTrace.ite _ (fun _ => ?_) (fun _ => ?_)
private abbrev MdBase (s s' : SvmState) : Prop :=
  (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ s'.slot = s.slot ∧ s'.cpiTrace = s.cpiTrace
private abbrev MdFrame (s s' : SvmState) : Prop :=
  MdBase s s' ∧ (s'.stackSp.toNat = s.stackSp.toNat ∨ s'.stackSp.toNat = s.stackSp.toNat - 8)
private theorem mdFrame_sp {s s' : SvmState} {n : Nat} (hf : MdFrame s s') (hr : StackRoom s (n + 8))
    (ha : s.stackSp.toNat % 8 = 0) : StackRoom s' n ∧ s'.stackSp.toNat % 8 = 0 := by
  have ⟨h1, h2⟩ := hr
  rcases hf.2 with h | h
  all_goals exact ⟨⟨by omega, by omega⟩, by omega⟩
private theorem maxEpochPotU64_succeeds (r : UInt64) (s : SvmState) (hSp : StackRoom s 8) :
    ∃ mp s1, maxEpochPotU64 r s = .ok mp s1 ∧ MdFrame s s1 ∧
      (1 ≤ r.toNat → r ≤ MAX_RATE_E6 → 0 < mp ∧ mp.toNat * r.toNat ≤ MAX_VIRT_BIDS.toNat * 1_000_000 ∧
        (POS_SCALE < r → mp.toNat / 1_000_000 ≤ MAX_VIRT_BIDS.toNat / r.toNat)) := by
  unfold maxEpochPotU64
  have hV : MAX_VIRT_BIDS.toNat = 4_611_686_018_427_387_903 := by decide
  have hPos : POS_SCALE.toNat = 1_000_000 := rfl
  have hMaxU : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  split
  · rename_i hz
    exact ⟨_, s, rfl, ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Or.inl rfl⟩, fun hr _ => absurd (beq_iff_eq.mp hz ▸ hr) (by decide)⟩
  dsimp only
  split
  · rename_i hz hq
    refine ⟨_, s, rfl, ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Or.inl rfl⟩, fun _ _ => ?_⟩
    have hrLe : r.toNat ≤ 249_999 := Nat.le_of_not_lt fun h => by
      have : MAX_VIRT_BIDS.toNat / r.toNat ≤ MAX_VIRT_BIDS.toNat / 250_000 := Nat.div_le_div_left (by omega) (by decide)
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_div, hV, hPos,
        show (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 from hMaxU] at hq
      rw [hV] at this
      omega
    exact ⟨by decide, by
      rw [hV, hMaxU]
      omega, fun hgt => absurd (UInt64.lt_iff_toNat_lt.mp hgt) (by omega)⟩
  rename_i hz hq
  have hr : r ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
  have hrPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr (UInt64.toNat_inj.mp h)
  have hQ : MAX_VIRT_BIDS.toNat / r.toNat ≤ 18_446_744_073_709 :=
    UInt64.toNat_div .. ▸ Nat.le_of_not_lt fun h => hq (UInt64.lt_iff_toNat_lt.mpr h)
  have hr250 : 250_000 ≤ r.toNat := Nat.le_of_not_lt fun _ => by
    have : MAX_VIRT_BIDS.toNat / 249_999 ≤ MAX_VIRT_BIDS.toNat / r.toNat := Nat.div_le_div_left (by omega) hrPos
    rw [hV] at this hQ
    omega
  have hfl : (MAX_VIRT_BIDS % r).toNat * POS_SCALE.toNat / r.toNat < 1_000_000 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (UInt64.toNat_mod .. ▸ Nat.mod_lt _ hrPos) (by decide))
  obtain ⟨frac, s1, hmd, hEqF, _, -, hMem, hSlot⟩ := mulDiv64_succeeds_full (MAX_VIRT_BIDS % r) POS_SCALE r s hr
    (Nat.lt_trans (by
      unfold floorMulDiv
      exact hfl) (by decide)) hSp
  have hFracLt : frac.toNat < 1_000_000 := by
    unfold floorMulDiv at hEqF
    exact hEqF ▸ hfl
  have hProd : (MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 + frac.toNat) * r.toNat ≤
      MAX_VIRT_BIDS.toNat * 1_000_000 := by
    rw [Nat.add_mul, Nat.mul_right_comm]
    have hD1 := Nat.add_le_add_left (show frac.toNat * r.toNat ≤ (MAX_VIRT_BIDS.toNat % r.toNat) * 1_000_000 by
      rw [hEqF, floorMulDiv, hPos, UInt64.toNat_mod]
      exact Nat.div_mul_le_self _ _) (MAX_VIRT_BIDS.toNat / r.toNat * r.toNat * 1_000_000)
    rwa [← Nat.add_mul, show MAX_VIRT_BIDS.toNat / r.toNat * r.toNat + MAX_VIRT_BIDS.toNat % r.toNat =
      MAX_VIRT_BIDS.toNat from (Nat.mul_comm .. ▸ Nat.div_add_mod _ _)] at hD1
  have hM : MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ) (by decide)
  have hFit : ((MAX_VIRT_BIDS / r) * POS_SCALE).toNat + frac.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, hPos, Nat.mod_eq_of_lt hM]
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ hr250) hProd)
      (by decide : MAX_VIRT_BIDS.toNat * 1_000_000 < 2 ^ 64 * 250_000))
  refine ⟨_, s1, (bind_ok_iff ..).mpr ⟨frac, s1, hmd, checkedAdd64_succeeds _ _ _ hFit⟩,
    ⟨⟨fun x hx => hMem x (Nat.not_lt.mpr hx), hSlot, (MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmd).elim
      (· ▸ rfl) (· ▸ rfl)⟩, (Math.mulDiv64_ok_spec _ _ _ _ _ _ hSp.1 hmd).2.2.1.imp (congrArg _)
        fun h => (congrArg _ h).trans (u64_sub_toNat_noWrap (b := 8) hSp.1)⟩, fun _ hMax => ?_⟩
  have hMp : ((MAX_VIRT_BIDS / r) * POS_SCALE + frac).toNat =
      MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 + frac.toNat := by
    rw [u64_add_toNat_noWrap hFit, UInt64.toNat_mul, UInt64.toNat_div, hPos, Nat.mod_eq_of_lt hM]
  have hQPos : 1 ≤ MAX_VIRT_BIDS.toNat / r.toNat :=
    Nat.div_pos (hV.symm ▸ Nat.le_trans (UInt64.le_iff_toNat_le.mp hMax) (by decide)) hrPos
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (hMp.symm ▸ (by omega : 0 < _)), hMp ▸ hProd, fun _ => ?_⟩
  rw [hMp, Nat.mul_comm _ 1_000_000, Nat.mul_add_div (by decide : 0 < 1_000_000),
    Nat.div_eq_of_lt hFracLt, Nat.add_zero]
  exact Nat.le_refl _
private theorem computeVirtBidsU64_succeeds (pot r : UInt64) (s : SvmState) (hSp : StackRoom s 8) (hPos : 0 < pot.toNat)
    (hr : 1 ≤ r.toNat) (hNoOv : pot.toNat * r.toNat ≤ MAX_VIRT_BIDS.toNat * 1_000_000)
    (hDiv : POS_SCALE < r → pot.toNat / 1_000_000 ≤ MAX_VIRT_BIDS.toNat / r.toNat) :
    ∃ v s', computeVirtBidsU64 pot r s = .ok v s' ∧ 1 ≤ v.toNat ∧ v ≤ MAX_VIRT_BIDS ∧ MdFrame s s' := by
  have hCeilLe : ceilMulDiv pot.toNat r.toNat 1_000_000 ≤ MAX_VIRT_BIDS.toNat := by
    unfold ceilMulDiv
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))
  obtain ⟨v, s', hOk, hEq, _, _, hMem, hSlot⟩ := mulDiv64Ceil_succeeds_full pot r POS_SCALE s (by decide)
    (Nat.lt_of_le_of_lt hCeilLe (by decide : MAX_VIRT_BIDS.toNat < 2 ^ 64)) hSp
  have hGe1 : 1 ≤ v.toNat := by
    rw [hEq, ceilMulDiv]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.add_le_add_right (Nat.mul_le_mul hPos hr) 999999)
  have hLeM : v ≤ MAX_VIRT_BIDS := UInt64.le_iff_toNat_le.mpr (hEq.symm ▸ hCeilLe)
  have hTail : (do
      let v ← Math.mulDiv64Ceil pot r POS_SCALE
      SolanaM.require (v ≤ MAX_VIRT_BIDS) PErr.invalidParams
      pure v) s = .ok v s' :=
    (bind_ok_iff ..).mpr ⟨v, s', hOk, bind_ok (require_succeeds _ _ _ (decide_eq_true hLeM))⟩
  refine ⟨v, s', ?_, hGe1, hLeM, ⟨⟨fun x hx => hMem x (Nat.not_lt.mpr hx), hSlot, mulDiv64Ceil_cpiTrace pot r POS_SCALE
    s v s' hOk⟩, (Math.mulDiv64Ceil_ok_spec pot r POS_SCALE v s s' hSp.1 hOk).2.2.1.imp (congrArg _) fun h =>
      (congrArg _ h).trans (u64_sub_toNat_noWrap (b := 8) hSp.1)⟩⟩
  unfold computeVirtBidsU64
  split
  · exact (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr
      (by simpa [UInt64.toNat_div, show POS_SCALE.toNat = 1_000_000 from rfl] using hDiv (by assumption)))), hTail⟩
  · exact hTail
private abbrev startEpochWriteBody (cfg epochAcc : AccountView) (curSlot endSlot newId epochPot excessRoll
    virtBids : UInt64) : SolanaM Unit := do
  zeroWords (dataPtr epochAcc) 0 (EpochOff.size >>> 3)
  storeU32 (dataPtr epochAcc) EpochOff.magic MAGIC_EPOCH
  storeU8 (dataPtr epochAcc) EpochOff.settled 0
  pubkeyCopy (dataPtr epochAcc + EpochOff.cfg) (keyPtr cfg)
  storeU64 (dataPtr epochAcc) EpochOff.epochId newId
  storeU64 (dataPtr epochAcc) EpochOff.quotePot epochPot
  storeU64 (dataPtr epochAcc) EpochOff.virtBids virtBids
  storeU64 (dataPtr epochAcc) EpochOff.startSlot curSlot
  storeU64 (dataPtr epochAcc) EpochOff.endSlot endSlot
  pubkeyCopy (dataPtr cfg + RewOff.activeEpochAcc) (keyPtr epochAcc)
  storeU64 (dataPtr cfg) RewOff.activeEpochId newId
  storeU64 (dataPtr cfg) RewOff.activeQuote epochPot
  storeU64 (dataPtr cfg) RewOff.rolloverQuote excessRoll
  log64 EVT_EPOCH_START newId epochPot virtBids endSlot
private theorem startEpoch_tail_writes (cfg epochAcc : AccountView) (curSlot endSlot newId epochPot excessRoll
    virtBids : UInt64) (s s' : SvmState) (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64) (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (h : startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s = .ok () s') :
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) =
    virtBids ∧ s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧ s'.readU64 (dataPtr cfg +
    RewOff.rolloverQuote) = excessRoll ∧ s'.cpiTrace = s.cpiTrace := by
  unfold startEpochWriteBody at h
  have hc : s'.cpiTrace = s.cpiTrace := by
    obtain ⟨⟨⟩, s1, hz, hrest⟩ := (bind_ok_iff ..).mp h
    simp only [Bind.bind, SolanaM.bind, storeU32, storeU8, storeU64, rawStoreU32, rawStoreU8, rawStoreU64, pubkeyCopy,
      rawLoadU64, log64] at hrest
    obtain ⟨-, rfl⟩ := hrest
    exact zeroWords_cpiTrace (dataPtr epochAcc) 0 (EpochOff.size >>> 3) s () s1 hz
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  all_goals svm_frame_close
private theorem startEpoch_write_tail_succeeds (cfg epochAcc : AccountView) (curSlot endSlot newId epochPot excessRoll
    virtBids : UInt64) (s : SvmState) (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 <
    2 ^ 64) (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64) (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112) (hKDC : spansDisjoint (dataPtr cfg) 408
    (keyPtr epochAcc) 32) (hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32) :
    ∃ s', startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s = .ok () s' ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.virtBids)
      = virtBids ∧ s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧ s'.readU64 (dataPtr cfg +
      RewOff.rolloverQuote) = excessRoll ∧ s'.cpiTrace = s.cpiTrace := by
  obtain ⟨_, sZ, hZOk, _⟩ := ExecAuto.exec_zeroWords (dataPtr epochAcc) 0 (EpochOff.size >>> 3) s hE
  have pk {a b sz : UInt64} (off : UInt64) (st : SvmState) (hD : spansDisjoint a sz b 32) (hA : a.toNat + sz.toNat <
      2 ^ 64) (hFit : off.toNat + 32 ≤ sz.toNat) (hK : b.toNat + 32 ≤ 2 ^ 64) : pubkeyCopy (a + off) b st = .ok ()
      (writePubkey st (a + off) (readPubkey st b)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by grind [spansDisjoint]) (by grind) hK).mpr rfl
  obtain ⟨_, s', hTail, -⟩ := (by
    unfold startEpochWriteBody
    apply ExecAuto.ExecOk.bind_of_eq hZOk
    svm_exec
    apply ExecAuto.ExecOk.bind_of_eq (pk EpochOff.cfg _ hKDE hE (by decide) hKC)
    svm_exec
    apply ExecAuto.ExecOk.bind_of_eq (pk RewOff.activeEpochAcc _ hKDC hC (by decide) hKE)
    svm_exec
    exact ExecAuto.ExecOk.of_eq rfl trivial : ExecAuto.ExecOk (startEpochWriteBody cfg epochAcc curSlot endSlot newId
      epochPot excessRoll virtBids) s (fun _ _ => True))
  exact ⟨s', hTail, startEpoch_tail_writes cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s s'
    hC hE hDisj hTail⟩
private theorem startEpoch_pot_tail (cfg epochAcc : AccountView) (mktTerminal : Bool) (pulled : UInt64) (s0 s' :
    SvmState) (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112) (h : startEpochTail cfg epochAcc mktTerminal
      pulled s0 = .ok () s') :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧ (totalPot < minBatch → mktTerminal = true ∧ 0 <
    totalPot) ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
    (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) → 0 < totalPot ∧ s'.readU64 (dataPtr epochAcc +
      EpochOff.quotePot) = totalPot ∧ s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧ s'.readU64 (dataPtr cfg
      + RewOff.rolloverQuote) = 0 ∧ s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧ ∀ B : Nat, 0 < B →
      epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧ epochRolloverNat totalPot.toNat B 0 = 0) := by
  intro totalPot minBatch
  unfold startEpochTail at h
  svm_symexec h
  obtain ⟨maxPot, sMax, _, h⟩ := SymExec.step_bind h
  let epochPot := if (mktTerminal && (decide (totalPot < minBatch) || totalPot == 1) ||
    decide (totalPot ≤ maxPot)) = true then totalPot else maxPot
  rcases (do_ite_ok_iff ..).mp h with ⟨hcD, hv⟩ | ⟨hcD, hv⟩
  all_goals
    obtain ⟨vb, _, hv1, hv⟩ := SymExec.step_bind hv
    iterate 5 obtain ⟨_, _, _, hv⟩ := SymExec.step_bind hv
    obtain ⟨p1, p2, p3, p4, -⟩ := startEpoch_tail_writes cfg epochAcc _ _ _ epochPot _ vb _ s' hC hE hDisj hv
    refine ⟨hreq, fun hlt => hreq.resolve_left (UInt64.not_le.mpr hlt), p1.trans p3.symm, ?_, ?_⟩
    · rw [p3, p4, UInt64.add_comm, UInt64.sub_add_cancel]
    · rintro ⟨rfl, hcase⟩
      have hEp : epochPot = totalPot := ite_eq_left (by simpa using Or.inl hcase)
      refine ⟨hcase.elim (fun hlt => (hreq.resolve_left (UInt64.not_le.mpr hlt)).2) (· ▸ by decide), p1.trans hEp,
        p3.trans hEp, p4.trans ((congrArg _ hEp).trans (UInt64.sub_self _)), p2.trans ?_, fun B hB => ?_⟩
      · first | exact ((pure_ok_iff ..).mp hv1).1 | exact absurd (by simpa using hcase) hcD
      · unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
        rw [ite_eq_right (fun hz => absurd hz (by omega)), Nat.add_zero, Nat.mul_div_cancel _ hB]
        exact ⟨rfl, Nat.sub_self _⟩
local macro "dead_market " s:ident hc:ident hX:ident : tactic => `(tactic| (
  simp only [Bool.eq_false_iff.mpr $hc, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_or] at $hX:ident ⊢
  exact ⟨$s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by decide), $hX⟩))

/-- Framing and no-overflow preconditions for `startEpochTail` (`#224`). -/
structure StartEpochFrame (cfg epochAcc : AccountView) (s : SvmState) : Prop where
  hSp : StackRoom s 57
  hAlign : s.stackSp.toNat % 8 = 0
  hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat
  hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat
  hC : (dataPtr cfg).toNat + 408 < 2 ^ 64
  hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64
  hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64
  hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64
  hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112
  hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32
  hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32
  hEpNW : (s.readU64 (dataPtr cfg + RewOff.activeEpochId)).toNat + 1 < 2 ^ 64
  hSlotNW : s.slot.toNat + (s.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64

/-- Constructive terminal liveness for `startEpochTail` (`mktTerminal = true`, `0 < totalPot`):
    covers BOTH terminal dust (`totalPot < minBatch ∨ totalPot = 1`, with `virtBids = 0`, full clear) AND
    normal epochs (`minBatch ≤ totalPot ∧ totalPot ≠ 1`, with capped `epochPot > 0`, remaining rollover
    `< totalPot` and strictly below original rollover when `pulled = 0`, valid `computeVirtBidsU64`), always
    with zero CPIs (`s'.cpiTrace = s0.cpiTrace`). -/
theorem startEpochTail_terminal_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hF : StartEpochFrame cfg epochAcc s0)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hRate : let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot ∧ totalPot ≠ 1) →
        1 ≤ (s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)).toNat ∧
        s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    let resRate := s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)
    ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' ∧ s'.cpiTrace = s0.cpiTrace ∧
      (totalPot < minBatch ∨ totalPot = 1 → s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0) ∧
      (minBatch ≤ totalPot ∧ totalPot ≠ 1 → ∃ maxPot sMax sVB, maxEpochPotU64 resRate s0 = .ok maxPot sMax ∧
        let epochPot := if totalPot ≤ maxPot then totalPot else maxPot
        let vb := s'.readU64 (dataPtr epochAcc + EpochOff.virtBids)
        0 < epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot - epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) < totalPot ∧
        computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS) := by
  intro totalPot minBatch resRate
  obtain ⟨maxPot, sMax, hMaxOk, hMaxF, hMaxRate⟩ := maxEpochPotU64_succeeds resRate s0 (hF.hSp.mono (by decide))
  have ⟨hSmaxSp, hSmaxAl⟩ := mdFrame_sp hMaxF hF.hSp hF.hAlign
  let isDust : Bool := true && (decide (totalPot < minBatch) || (totalPot == 1))
  let epochPot := if isDust || decide (totalPot ≤ maxPot) then totalPot else maxPot
  obtain ⟨vb, sVB, hVBOk, ⟨hVBMem, hVBSlot, hVBCpi⟩, hVBSp, hVBD, hVBND⟩ : ∃ vb sVB,
      (if isDust then pure 0 else computeVirtBidsU64 epochPot resRate) sMax = .ok vb sVB ∧ MdBase s0 sVB ∧
      (StackRoom sVB 41 ∧ sVB.stackSp.toNat % 8 = 0) ∧
      (totalPot < minBatch ∨ totalPot = 1 → vb = 0 ∧ epochPot = totalPot) ∧
      (minBatch ≤ totalPot ∧ totalPot ≠ 1 → 0 < epochPot ∧ epochPot ≤ totalPot ∧
        epochPot = (if totalPot ≤ maxPot then totalPot else maxPot) ∧
        computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS) := by
    by_cases hDust : totalPot < minBatch ∨ totalPot = 1
    · have hD : isDust = true := by simpa [isDust] using hDust
      exact ⟨0, sMax, by simp [hD], hMaxF.1, ⟨hSmaxSp.mono (by decide), hSmaxAl⟩,
        fun _ => ⟨rfl, by simp [epochPot, hD]⟩,
        fun h => absurd h (hDust.elim (fun h1 h2 => UInt64.not_lt.mpr h2.1 h1) fun h1 h2 => h2.2 h1)⟩
    · have hND : minBatch ≤ totalPot ∧ totalPot ≠ 1 := ⟨UInt64.le_iff_toNat_le.mpr
          (Nat.le_of_not_lt fun h => hDust (Or.inl (UInt64.lt_iff_toNat_lt.mpr h))), hDust ∘ Or.inr⟩
      have hD : isDust = false := by simp [isDust, decide_eq_false (fun h => hDust (Or.inl h)), beq_false_of_ne hND.2]
      have hEpEq : epochPot = (if totalPot ≤ maxPot then totalPot else maxPot) := by simp [epochPot, hD]
      obtain ⟨hr1, hrM⟩ := hRate hND
      obtain ⟨hMpPos, hMpMul, hMpDiv⟩ := hMaxRate hr1 hrM
      have hEpB : 0 < epochPot ∧ epochPot ≤ totalPot ∧ epochPot ≤ maxPot := by
        rw [hEpEq]
        by_cases htm : totalPot ≤ maxPot
        · exact ⟨ite_eq_left htm ▸ hPos, ite_eq_left htm ▸ UInt64.le_refl _, ite_eq_left htm ▸ htm⟩
        · exact ⟨ite_eq_right htm ▸ hMpPos, ite_eq_right htm ▸ UInt64.le_iff_toNat_le.mpr
            (Nat.le_of_not_lt fun h => htm (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))),
            ite_eq_right htm ▸ UInt64.le_refl _⟩
      have hEpLeN := UInt64.le_iff_toNat_le.mp hEpB.2.2
      obtain ⟨vb, sVB, hvbOk, hGe1, hLeM, hvbF⟩ := computeVirtBidsU64_succeeds epochPot resRate sMax
        (hSmaxSp.mono (by decide)) hEpB.1 hr1 (Nat.le_trans (Nat.mul_le_mul_right _ hEpLeN) hMpMul)
        fun hgt => Nat.le_trans (Nat.div_le_div_right hEpLeN) (hMpDiv hgt)
      refine ⟨vb, sVB, by simpa [hD] using hvbOk, ⟨fun x hx => (hvbF.1.1 x hx).trans (hMaxF.1.1 x hx),
        hvbF.1.2.1.trans hMaxF.1.2.1, hvbF.1.2.2.trans hMaxF.1.2.2⟩, mdFrame_sp hvbF hSmaxSp hSmaxAl,
        fun h => absurd h hDust, fun _ => ⟨hEpB.1, hEpB.2.1, hEpEq, hvbOk, hGe1, hLeM⟩⟩
  obtain ⟨sSlot, hSlotOk, hSlotF, -⟩ := SlotFrameAuto.getClockSlot_succeeds sVB hVBSp.1 hVBSp.2
  replace hSlotOk : getSlot sVB = .ok s0.slot sSlot := by simpa only [getSlot, getClockSlot, getClock, loadU64,
    UInt64.add_zero, bind_ok_iff, require_ok_iff, hVBSlot] using hSlotOk
  have rd (st : SvmState) (hm : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s0.mem x) (off : UInt64)
      (ho : off.toNat + 8 ≤ 408) : st.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := by
    have hC' := hF.hC
    have hAccC' := hF.hAccC
    have hNw := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
    exact readU64_eq_of_mem_agree (by omega)
      fun x hx => hm x (Nat.le_trans (by decide) (Nat.le_trans hAccC' (Nat.le_trans (by omega) hx.1)))
  obtain ⟨s', hBody, hwQ, hwV, hwA, hwR, hwC⟩ := startEpoch_write_tail_succeeds cfg epochAcc s0.slot (s0.slot +
    s0.readU64 (dataPtr cfg + RewOff.epochSlots)) (s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1) epochPot
    (totalPot - epochPot) vb sSlot hF.hC hF.hE hF.hKC hF.hKE hF.hDisj hF.hKDC hF.hKDE
  have hTail : startEpochTail cfg epochAcc true pulled s0 = .ok () s' := by
    have hite : ∀ {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β),
        (if c then t >>= f else e >>= f) = ((if c then t else e) >>= f) :=
      fun c _ _ _ _ => if h : c then by simp [h] else by simp [h]
    have u64 (st : SvmState) (o : UInt64) : loadU64 (dataPtr cfg) o st = .ok (st.readU64 (dataPtr cfg + o)) st := rfl
    have hVBOk' : (if true && (decide (totalPot < minBatch) || (totalPot == 1)) then pure 0 else
      computeVirtBidsU64 epochPot resRate) sMax = .ok vb sVB := hVBOk
    dsimp only [totalPot, minBatch, resRate, isDust, epochPot] at hVBOk'
    unfold startEpochTail
    rw [bind_ok (u64 _ _), bind_ok (checkedAdd64_succeeds _ _ _ hPotNW), bind_ok (u64 _ _), bind_ok (u64 _ _),
      bind_ok (require_succeeds _ _ _ (by simpa using Or.inr hPos)), bind_ok hMaxOk, hite, bind_ok hVBOk']
    dsimp only
    rw [bind_ok (u64 _ _), rd _ hVBMem _ (by decide), bind_ok hSlotOk, bind_ok (checkedAdd64_succeeds _ _ _ hF.hSlotNW),
      bind_ok (u64 _ _), rd _ (fun x hx => (hSlotF.memEq x hx id).trans (hVBMem x hx)) _ (by decide),
      bind_ok (checkedAdd64_succeeds _ _ _ hF.hEpNW)]
    exact hBody
  refine ⟨s', hTail, hwC.trans (hSlotF.cpiTraceEq.trans hVBCpi), fun hD => ?_, fun hND => ?_⟩
  · obtain ⟨rfl, hEp⟩ := hVBD hD
    exact ⟨hwV, hwQ.trans hEp, hwA.trans hEp, hwR.trans ((congrArg _ hEp).trans (UInt64.sub_self _))⟩
  · obtain ⟨hEpPos, hEpLeTot, hEpEq, hvbOk, hGe1, hLeM⟩ := hVBND hND
    have hEpPosN := UInt64.lt_iff_toNat_lt.mp hEpPos
    have hEpLeN' := UInt64.le_iff_toNat_le.mp hEpLeTot
    refine ⟨maxPot, sMax, sVB, hMaxOk, hEpEq ▸ hEpPos, hEpEq ▸ hwQ, hEpEq ▸ hwA, hEpEq ▸ hwR, hwR.symm ▸
      UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le totalPot epochPot hEpLeTot ▸ (by omega)), ?_,
      hwV ▸ hGe1, hwV ▸ hLeM⟩
    simpa only [hwV, hEpEq] using hvbOk

/-- Constructive terminal-dust liveness for `startEpochTail`: whenever `mktTerminal = true`,
    `0 < totalPot`, and `totalPot < minBatch ∨ totalPot = 1`, `startEpochTail` succeeds and clears 100%. -/
theorem startEpochTail_terminal_dust_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat) (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64) (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32)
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
  obtain ⟨s', hOk, -, hD, -⟩ := startEpochTail_terminal_succeeds cfg epochAcc pulled s0
    ⟨hSp, hAlign, hAccC, hAccE, hC, hE, hKC, hKE, hDisj, hKDC, hKDE, hEpNW, hSlotNW⟩ hPotNW hPos
    fun h => absurd h (hDust.elim (fun h1 h2 => UInt64.not_lt.mpr h2.1 h1) fun h1 h2 => h2.2 h1)
  exact ⟨s', hOk, hD hDust⟩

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
      let mktIsLive := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
          s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
        (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
          s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
          decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda)))
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok epochAcc s ∧
      nextCursor epochAcc s = .ok dex s ∧ nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧ (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt → pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 → ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat → (dataPtr cfg).toNat + 408 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 → spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B → epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  unfold handleStartEpoch checkRewardCfg startEpochPullAndTail at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨n, cfg, ix, progId⟩ := v
  obtain ⟨stTail, pulled, hZ, hP, hT⟩ : ∃ (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) && s.readU64 (mkt +
        ABI.accDataLenOffset) == MktOff.size) && (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) && s.readU64 (dataPtr mkt +
        MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) && decide (readPubkey s (dataPtr mkt +
        MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda)))
      let mktTerminal := !mktIsLive || (if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0) ==
        STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧ (0 < availMkt → pulled = stTail.readU64 (dataPtr quoteVault + 64) -
      s.readU64 (dataPtr quoteVault + 64)) ∧ startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' := by
    rcases (do_ite_ok_iff ..).mp h with ⟨hc1, h1⟩ | ⟨hc1, h1⟩
    · svm_symexec h1
      rcases (do_ite_ok_iff ..).mp h1 with ⟨hc2, h2⟩ | ⟨hc2, h2⟩
      · svm_symexec h2
        rcases (do_ite_ok_iff ..).mp h2 with ⟨hAv, h3⟩ | ⟨hAv, h3⟩
        all_goals simp only [hc1, hc2, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or] at h3 ⊢
        · obtain ⟨_, _, hPre, h3⟩ := SymExec.step_bind h3
          cases hPre
          iterate 10 obtain ⟨_, _, _, h3⟩ := SymExec.step_bind h3
          obtain ⟨_, _, hPost, h3⟩ := SymExec.step_bind h3
          cases hPost
          obtain ⟨_, _, hSub, hTail⟩ := SymExec.step_bind h3
          obtain ⟨-, rfl, -, rfl⟩ := (checkedSub64_ok_iff ..).mp hSub
          exact ⟨_, _, fun hz => absurd (hz ▸ hAv) (by decide), fun _ => rfl, hTail⟩
        · exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp hAv, h3⟩
      · svm_symexec h2
        dead_market s hc2 h2
    · svm_symexec h1
      dead_market s hc1 h1
  exact ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg, ix, progId,
    stTail, pulled, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7,
    hcursor_8, hZ, hP, hT, fun _ _ _ hd he hf => startEpoch_pot_tail cfg epochAcc _ _ stTail s' hd he hf hT⟩

/-- Non-dup, cursor, writable, owner/size/magic, and token-program setup checked by `handleStartEpoch`. -/
abbrev StartEpochAccounts (input : Ptr) (s : SvmState) (n : UInt64)
    (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop :=
  parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 10 ≤ n.toNat ∧
  nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
  nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
  nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
  nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
  nextCursor quoteTokProg s = .ok percProg s ∧ s.readU8 cfg = ABI.nonDupMarker ∧
  s.readU8 epochAcc = ABI.nonDupMarker ∧ s.readU8 dex = ABI.nonDupMarker ∧ s.readU8 mkt = ABI.nonDupMarker ∧
  s.readU8 rewAuthPda = ABI.nonDupMarker ∧ s.readU8 quoteMint = ABI.nonDupMarker ∧
  s.readU8 dexVault = ABI.nonDupMarker ∧ s.readU8 quoteVault = ABI.nonDupMarker ∧
  s.readU8 quoteTokProg = ABI.nonDupMarker ∧ s.readU8 percProg = ABI.nonDupMarker ∧
  s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ s.readU8 (epochAcc + ABI.accIsWritableOffset) ≠ 0 ∧
  readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
  s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
  readPubkey s (ownerPtr epochAcc) = readPubkey s progId ∧
  s.readU64 (epochAcc + ABI.accDataLenOffset) = EpochOff.size ∧ s.readU32 (dataPtr epochAcc + 0) = 0 ∧
  s.readU64 (dataPtr cfg + RewOff.activeQuote) = 0 ∧
  (accKey s quoteTokProg = splTokenProgId ∨ accKey s quoteTokProg = splToken2022ProgId) ∧
  readPubkey s (ownerPtr quoteMint) = readPubkey s (keyPtr quoteTokProg) ∧
  readPubkey s (ownerPtr quoteVault) = readPubkey s (keyPtr quoteTokProg)

/-- Pubkey bindings checked against `RewardCfg` in `handleStartEpoch`. -/
abbrev StartEpochBinds (cfg percProg dex mkt quoteMint quoteVault : AccountView) (s : SvmState) : Prop :=
  readPubkey s (keyPtr percProg) = readPubkey s (dataPtr cfg + RewOff.percProg) ∧
  readPubkey s (keyPtr dex) = readPubkey s (dataPtr cfg + RewOff.dex) ∧
  readPubkey s (keyPtr mkt) = readPubkey s (dataPtr cfg + RewOff.market) ∧
  readPubkey s (keyPtr quoteMint) = readPubkey s (dataPtr cfg + RewOff.quoteMint) ∧
  readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)

private theorem startEpoch_prefix_of_accounts {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} (hAcc : StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda
      quoteMint dexVault quoteVault quoteTokProg percProg ix progId)
    (hBind : StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s)
    (hLen : 165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset))
    (hOwner : readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda)) : handleStartEpoch input s =
      startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg s := by
  obtain ⟨hParse, hn, hRest⟩ := hAcc
  repeat' (first | obtain ⟨_, hRest⟩ := hRest | obtain ⟨_, hBind⟩ := hBind)
  have nc {a b : AccountView} (h : nextCursor a s = .ok b s) (f : AccountView → SolanaM Unit) :
      (nextCursor a >>= f) s = f b s := bind_ok h
  have nd {a : AccountView} (h : s.readU8 a = ABI.nonDupMarker) (f : Unit → SolanaM Unit) :
      (RewardModule.requireNonDup a >>= f) s = f () s :=
    bind_ok ((require_ok_iff ..).mpr ⟨decide_eq_true (by simpa [rawLoadU8] using h), rfl⟩)
  have wr {a : AccountView} (h : s.readU8 (a + ABI.accIsWritableOffset) ≠ 0) (f : Bool → SolanaM Unit) :
      (AccountView.isWritable a >>= f) s = f true s :=
    bind_ok (congrArg (SvmStep.ok · s) (decide_eq_true (bne_iff_ne.mpr h)))
  have pk {p1 p2 : Ptr} (h : readPubkey s p1 = readPubkey s p2) (f : Bool → SolanaM Unit) :
      (pubkeyEq p1 p2 >>= f) s = f true s :=
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h).symm, rfl⟩)
  have rq {p1 p2 : Ptr} {e : UInt64} (h : readPubkey s p1 = readPubkey s p2) (f : Unit → SolanaM Unit) :
      (requireKeyEq p1 p2 e >>= f) s = f () s :=
    bind_ok ((bind_ok_iff ..).mpr ⟨true, s, (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h).symm, rfl⟩, rfl⟩)
  have q32 {a b : UInt32} {e : UInt64} (h : a = b) (f : Unit → SolanaM Unit) :
      (SolanaM.require (a == b) e >>= f) s = f () s := bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h))
  have q64 {a b e : UInt64} (h : a = b) (f : Unit → SolanaM Unit) :
      (SolanaM.require (a == b) e >>= f) s = f () s := bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h))
  have dl (a : AccountView) (f : UInt64 → SolanaM Unit) :
      (AccountView.dataLen a >>= f) s = f (s.readU64 (a + ABI.accDataLenOffset)) s := rfl
  have u32 (p o : UInt64) (f : UInt32 → SolanaM Unit) : (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
  have u64 (p o : UInt64) (f : UInt64 → SolanaM Unit) : (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
  have rt (e : UInt64) (f : Unit → SolanaM Unit) : (SolanaM.require true e >>= f) s = f () s := rfl
  have ql (a : UInt64) (h : 165 ≤ a) (e : UInt64) (f : Unit → SolanaM Unit) :
      (SolanaM.require (decide (a ≥ 165)) e >>= f) s = f () s :=
    bind_ok (require_succeeds _ _ _ (decide_eq_true h))
  have tp (a : AccountView) (e : UInt64)
      (h : accKey s a = splTokenProgId ∨ accKey s a = splToken2022ProgId) (f : Unit → SolanaM Unit) :
      (Token2022.checkTokenOr2022ProgWithErr a e >>= f) s = f () s :=
    bind_ok ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, h⟩)
  unfold handleStartEpoch checkRewardCfg
  rw [bind_ok hParse]
  dsimp only
  simp only [bind_assoc]
  rw [bind_ok (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by simpa using hn))))]
  repeat' (
    first
      | rw [dl]
      | rw [u32]
      | rw [u64]
      | rw [rt]
      | rw [ql _ hLen]
      | (rw [nc]
         case h => with_reducible assumption)
      | (rw [nd]
         case h => with_reducible assumption)
      | (rw [wr]
         case h => with_reducible assumption)
      | (rw [pk]
         case h => with_reducible assumption)
      | (rw [rq]
         case h => with_reducible assumption)
      | (rw [q32]
         case h => with_reducible assumption)
      | (rw [q64]
         case h => with_reducible assumption)
      | (rw [tp]
         case h => with_reducible assumption)
    try dsimp only)

/-- Backward anti-spoof authorization theorem for `StartEpoch` (`#224`): every succeeding
    `handleStartEpoch` (and `RewardModule.entrypoint` at opcode `1`) verifies that `quoteVault`
    has SPL/Token-2022 size (`≥ 165`), its owner field `[quoteVault.data + 32..64)` equals
    `rewAuthPda.key`, and all 5 account pubkeys match `RewardCfg`. -/
theorem rewardModule_startEpoch_requires_vault_owner (input : Ptr) (s s' : SvmState)
    (h : handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg ix progId ∧ StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s ∧
      165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset) ∧
      readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda) := by
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨n, cfg, ix, progId⟩ := v
  have nd {a : AccountView} (hn : RewardModule.requireNonDup a s = .ok () s) : s.readU8 a = ABI.nonDupMarker := by
    obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hn
    cases h1
    exact beq_iff_eq.mp ((require_ok_iff ..).mp h2).1
  refine ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg, ix, progId,
    ⟨hparse, UInt64.le_iff_toNat_le.mp (show (10 : UInt64) ≤ n from by simpa using hreq), hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd hrequireNonDup, nd hrequireNonDup_1,
    nd hrequireNonDup_2, nd hrequireNonDup_3, nd hrequireNonDup_4, nd hrequireNonDup_5, nd hrequireNonDup_6,
    nd hrequireNonDup_7, nd hrequireNonDup_8, nd hrequireNonDup_9, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6,
    hreq_7, hreq_8, hreq_9, ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp
    hcheckTokenOr2022ProgWithErr).2, hkey, hkey_1⟩, ⟨hreq_10, hreq_11, hreq_12, hreq_13, hreq_14⟩, hreq_15, hreq_16⟩

private theorem startEpochPullAndTail_mismatch (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault
    quoteTokProg percProg : AccountView) {s s' : SvmState} (hMismatch : s.readU64 (dataPtr mkt + MktOff.marketId) ≠
      s.readU64 (dataPtr cfg + RewOff.marketId) ∨ readPubkey s (dataPtr mkt + MktOff.dex) ≠ readPubkey s (keyPtr dex) ∨
      readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s (keyPtr rewAuthPda))
    (hTail : startEpochTail cfg epochAcc true 0 s = .ok () s') :
    startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg s =
      .ok () s' := by
  have hLive : (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
      decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) && s.readU64 (dataPtr mkt +
      MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) && decide (readPubkey s (dataPtr mkt +
      MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda))) = false := by
    rcases hMismatch with h | h | h
    all_goals simp [h]
  unfold startEpochPullAndTail
  rw [bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩), bind_ok (rfl : AccountView.dataLen mkt s = _)]
  split
  all_goals
    try
      rw [bind_ok (rfl : loadU32 _ _ s = _), bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩),
        bind_ok (rfl : loadU64 _ _ s = _), bind_ok (rfl : loadU64 _ _ s = _),
        bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩)]
      dsimp only
      rw [hLive]
    rw [bind_ok (rfl : (pure false : SolanaM Bool) s = .ok false s)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (rfl : (pure (0 : UInt64) : SolanaM UInt64) s = .ok 0 s),
      bind_ok (rfl : (pure (0 : UInt8) : SolanaM UInt8) s = .ok 0 s)]
    try dsimp only
    rw [Bool.not_false, Bool.true_or,
      ite_eq_right fun h : (0 : UInt64) > 0 => Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp h)]
    exact hTail

/-- Handler-level `StartEpoch` (`handleStartEpoch`, `RewardModule.dispatch`, `RewardModule.entrypoint`)
    re-created / mismatched-market drain (`#224`): for ANY `marketId`/`dex`/`rewardRecipient` mismatch
    with `rolloverQuote > 0`, `StartEpoch` succeeds with ZERO `ClaimReward` CPI (`s'.cpiTrace = s.cpiTrace`),
    clearing 100% in 1 epoch when `rolloverQuote < minBatchQuote ∨ rolloverQuote = 1` (`virtBids = 0`)
    and opening a valid, strictly decreasing live epoch (`rolloverQuote' = rolloverQuote - epochPot < rolloverQuote`)
    when `minBatchQuote ≤ rolloverQuote ∧ rolloverQuote ≠ 1`. -/
theorem rewardModule_startEpoch_recreated_clears (input : Ptr) (s : SvmState) (n : UInt64)
    (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hAcc : StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
      percProg ix progId) (hBind : StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s)
    (hLen : 165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset))
    (hOwner : readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda))
    (hMismatch : s.readU64 (dataPtr mkt + MktOff.marketId) ≠ s.readU64 (dataPtr cfg + RewOff.marketId) ∨
      readPubkey s (dataPtr mkt + MktOff.dex) ≠ readPubkey s (keyPtr dex) ∨
      readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s (keyPtr rewAuthPda))
    (hF : StartEpochFrame cfg epochAcc s) (hPos : 0 < s.readU64 (dataPtr cfg + RewOff.rolloverQuote))
    (hRate : (s.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ s.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧
        s.readU64 (dataPtr cfg + RewOff.rolloverQuote) ≠ 1) →
      1 ≤ (s.readU64 (dataPtr cfg + RewOff.reserveRateE6)).toNat ∧
      s.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    let roll := s.readU64 (dataPtr cfg + RewOff.rolloverQuote)
    let minBatch := s.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    let resRate := s.readU64 (dataPtr cfg + RewOff.reserveRateE6)
    ∃ s', handleStartEpoch input s = .ok () s' ∧
      (1 ≤ ix.len.toNat → s.readU8 ix.ptr = 1 →
        RewardModule.dispatch input s = .ok () s' ∧ RewardModule.entrypoint input s = (0, s')) ∧
      s'.cpiTrace = s.cpiTrace ∧
      (roll < minBatch ∨ roll = 1 → s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = roll ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = roll ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0) ∧
      (minBatch ≤ roll ∧ roll ≠ 1 → ∃ maxPot sMax sVB, maxEpochPotU64 resRate s = .ok maxPot sMax ∧
        let epochPot := if roll ≤ maxPot then roll else maxPot
        let vb := s'.readU64 (dataPtr epochAcc + EpochOff.virtBids)
        0 < epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = roll - epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) < roll ∧
        computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS) := by
  intro roll minBatch resRate
  obtain ⟨s', hTail, hCpi, hD, hND⟩ := startEpochTail_terminal_succeeds cfg epochAcc 0 s hF
    (by simpa using UInt64.toNat_lt_size _) (by simpa using hPos) (by simpa using hRate)
  have hRun := (startEpoch_prefix_of_accounts hAcc hBind hLen hOwner).trans
    (startEpochPullAndTail_mismatch cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
      percProg hMismatch hTail)
  refine ⟨s', hRun, fun hIx hOp => ?_, hCpi, by simpa using hD, by simpa using hND⟩
  have hDisp : RewardModule.dispatch input s = .ok () s' := by
    unfold RewardModule.dispatch
    rw [bind_ok hAcc.1]
    dsimp only
    rw [bind_ok (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr
        (by simpa using hIx : (1 : UInt64).toNat ≤ ix.len.toNat)))),
      bind_ok (show loadU8 ix.ptr 0 s = .ok 1 s by simp [loadU8, hOp])]
    exact hRun
  exact ⟨hDisp, by simp [RewardModule.entrypoint, SolanaM.runEntry, hDisp]⟩

/-- Re-created `Market` guard (`#223`): mismatched `marketId`/`dex`/`rewardRecipient` yields `mktIsLive = false`
    (zero `ClaimReward` CPI) and clears sub-minimum `rolloverQuote` (`virtBids = 0`, `rolloverQuote' = 0`). -/
theorem rewardModule_startEpoch_recreated_submin_clears (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault
    quoteTokProg percProg : AccountView) (s0 : SvmState) (hMismatch : s0.readU64 (dataPtr mkt + MktOff.marketId) ≠
      s0.readU64 (dataPtr cfg + RewOff.marketId) ∨ readPubkey s0 (dataPtr mkt + MktOff.dex) ≠ readPubkey s0
      (keyPtr dex) ∨ readPubkey s0 (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s0 (keyPtr rewAuthPda))
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0) (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat) (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64) (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64) (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32) (hKDE : spansDisjoint (dataPtr epochAcc) 112
      (keyPtr cfg) 32) (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) (hDust : s0.readU64 (dataPtr cfg +
      RewOff.rolloverQuote) < s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) (hEpNW : (s0.readU64 (dataPtr cfg +
      RewOff.activeEpochId)).toNat + 1 < 2 ^ 64) (hSlotNW : s0.slot.toNat +
      (s0.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64) :
    ∃ s', startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg
        s0 = .ok () s' ∧ s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧ s'.readU64 (dataPtr epochAcc +
      EpochOff.quotePot) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧ s'.readU64 (dataPtr cfg +
      RewOff.activeQuote) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧ s'.readU64 (dataPtr cfg +
      RewOff.rolloverQuote) = 0 := by
  obtain ⟨s', hTail, hV, hQ, hA, hR⟩ := startEpochTail_terminal_dust_succeeds cfg epochAcc 0 s0 hSp hAlign hAccC
    hAccE hC hE hKC hKE hDisj hKDC hKDE (by simpa using UInt64.toNat_lt_size _) (by simpa using hPos)
    (Or.inl (by simpa using hDust)) hEpNW hSlotNW
  exact ⟨s', startEpochPullAndTail_mismatch cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
    percProg hMismatch hTail, hV, by simpa using hQ, by simpa using hA, hR⟩
end Percolator.Verify.TypedRewardModuleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardModuleSpecs."
