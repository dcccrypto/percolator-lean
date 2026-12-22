import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardStart

/-!
# Percolator.Reward.Proofs.RewardLedgerStart

Ledger step extractor for Op 1 (`StartEpoch`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

private theorem slot_readU32_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

private theorem slot_readPubkey_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  rfl

private theorem pubkeyCopy_spec {dst src : Ptr} {s s' : SvmState}
    (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    readPubkey s' dst = readPubkey s src ∧
    ∀ x, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x := by
  have hW : s' = writePubkey s dst (readPubkey s src) := (pubkeyCopy_ok_iff dst src s s' hDisj hd hs).mp h
  subst hW
  refine ⟨readPubkey_writePubkey_same s dst (readPubkey s src) hd, fun x hNot => ?_⟩
  unfold writePubkey
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hd8 := u64_add_toNat_noWrap (a := dst) (b := 8) (by omega)
  have hd16 := u64_add_toNat_noWrap (a := dst) (b := 16) (by omega)
  have hd24 := u64_add_toNat_noWrap (a := dst) (b := 24) (by omega)
  have hOut (k : UInt64) (hk : k.toNat ≤ 24) (hA : (dst + k).toNat = dst.toNat + k.toNat) :
      ¬ inSpan (dst + k) 8 x := fun hi =>
    hNot (by
      unfold inSpan at hi
      unfold inSpanNat
      omega)
  rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hOut 24 (by decide) hd24),
    mem_writeU64_outside_span _ _ _ _ (by omega) (hOut 16 (by decide) hd16),
    mem_writeU64_outside_span _ _ _ _ (by omega) (hOut 8 (by decide) hd8),
    mem_writeU64_outside_span _ _ _ _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi
      unfold inSpanNat
      omega))]

private theorem list_ge10' {α : Type} {l : List α} (h : 10 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] =>
    simp at h

/-! ### 2. Op 1 (`StartEpoch`) Ledger Step Extractor -/

private theorem maxEpochPotU64_pos {r mv : UInt64} {s s' : SvmState}
    (hHi : r ≤ MAX_RATE_E6) (h : maxEpochPotU64 r s = .ok mv s') : 0 < mv := by
  unfold maxEpochPotU64 at h
  by_cases hr0 : r == 0
  · simp only [hr0, ↓reduceIte] at h
    cases h
    decide
  · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hq : (MAX_VIRT_BIDS / r) > (0xFFFFFFFFFFFFFFFF / POS_SCALE)
    · simp only [hq, ↓reduceIte] at h
      cases h
      decide
    · simp only [hq, ↓reduceIte] at h
      obtain ⟨frac, s1, _, hAdd⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hNw, hMvEq, _, _⟩ := (checkedAdd64_ok_iff ..).mp hAdd
      rw [hMvEq]
      have hrPos : 0 < r.toNat := by
        have hNe : r ≠ 0 := fun hz => hr0 (beq_iff_eq.mpr hz)
        have hN : r.toNat ≠ 0 := fun hz => hNe (UInt64.toNat_inj.mp hz)
        omega
      have hrLe : r.toNat ≤ MAX_RATE_E6.toNat := UInt64.le_iff_toNat_le.mp hHi
      have hMaxV : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
      have hMaxR : MAX_RATE_E6.toNat = 1000000000000 := rfl
      have hPs : POS_SCALE.toNat = 1000000 := rfl
      have hQNat : (MAX_VIRT_BIDS / r).toNat = MAX_VIRT_BIDS.toNat / r.toNat :=
        UInt64.toNat_div MAX_VIRT_BIDS r
      have hQPos : 1 ≤ (MAX_VIRT_BIDS / r).toNat := by
        rw [hQNat]
        exact (Nat.le_div_iff_mul_le hrPos).mpr (by omega)
      have hQLe : (MAX_VIRT_BIDS / r).toNat ≤ (0xFFFFFFFFFFFFFFFF / POS_SCALE : UInt64).toNat := by
        have hNot : ¬ (0xFFFFFFFFFFFFFFFF / POS_SCALE : UInt64).toNat < (MAX_VIRT_BIDS / r).toNat :=
          fun hlt => hq (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega
      have hDivCap : (0xFFFFFFFFFFFFFFFF / POS_SCALE : UInt64).toNat = 18446744073709 := by decide
      have hMulLt : (MAX_VIRT_BIDS / r).toNat * POS_SCALE.toNat < 2 ^ 64 := by
        rw [hPs]
        omega
      have hMulPos : 0 < ((MAX_VIRT_BIDS / r) * POS_SCALE).toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt, hPs]
        omega
      have hSumPos : 0 < ((MAX_VIRT_BIDS / r) * POS_SCALE + frac).toNat := by
        rw [u64_add_toNat_noWrap hNw]
        omega
      exact UInt64.lt_iff_toNat_lt.mpr hSumPos

theorem startEpochTail_ledger_writes (cfg ep : AccountView) (mktTerminal : Bool)
    (pulled : UInt64) {s0 s' : SvmState}
    (hSp : StackRoom s0 64)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (_hAccE : ACC_MEM_LO.toNat ≤ (dataPtr ep).toNat)
    (hAccKC : ACC_MEM_LO.toNat ≤ (keyPtr cfg).toNat ∧ (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hAccKE : ACC_MEM_LO.toNat ≤ (keyPtr ep).toNat ∧ (keyPtr ep).toNat + 32 ≤ 2 ^ 64)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112)
    (hDisjKC : spansDisjoint (keyPtr cfg) 32 (dataPtr ep) 112)
    (hDisjKE : spansDisjoint (keyPtr ep) 32 (dataPtr ep) 112)
    (hDisjCKE : spansDisjoint (dataPtr cfg) 408 (keyPtr ep) 32)
    (hMin1 : 1 ≤ s0.readU64 (dataPtr cfg + RewOff.minBatchQuote))
    (hRMax : s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6)
    (h : startEpochTail cfg ep mktTerminal pulled s0 = .ok () s') :
    0 < s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    readPubkey s' (dataPtr cfg + RewOff.activeEpochAcc) = readPubkey s0 (keyPtr ep) ∧
    (∀ x, inSpan (dataPtr cfg) 408 x →
      ¬ inSpan (dataPtr cfg + RewOff.activeEpochAcc) 32 x →
      ¬ inSpan (dataPtr cfg + RewOff.activeEpochId) 24 x →
      s'.mem x = s0.mem x) ∧
    s'.readU32 (dataPtr ep + EpochOff.magic) = MAGIC_EPOCH ∧
    s'.readU8 (dataPtr ep + EpochOff.settled) = 0 ∧
    readPubkey s' (dataPtr ep + EpochOff.cfg) = readPubkey s0 (keyPtr cfg) ∧
    s'.readU64 (dataPtr ep + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s'.readU64 (dataPtr ep + EpochOff.totalBids) = 0 ∧
    s'.readU64 (dataPtr ep + EpochOff.claimedBids) = 0 ∧
    s'.readU64 (dataPtr ep + EpochOff.claimedQuote) = 0 := by
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h408 : (408 : UInt64).toNat = 408 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  let roll := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)
  let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
  unfold startEpochTail at h
  rcases (bind_ok_iff ..).mp h with ⟨roll', s1, hLd1, h⟩
  cases hLd1
  rcases (bind_ok_iff ..).mp h with ⟨totalPot, s2, hAddP, h⟩
  obtain ⟨_, hTpEq, _, hS2⟩ := (checkedAdd64_ok_iff ..).mp hAddP
  rw [hTpEq, hS2] at h
  rcases (bind_ok_iff ..).mp h with ⟨minBatch', s3, hLd3, h⟩
  cases hLd3
  rcases (bind_ok_iff ..).mp h with ⟨resRate, s4, hLd4, h⟩
  cases hLd4
  rcases (bind_ok_iff ..).mp h with ⟨_, s5, hReqF, h⟩
  obtain ⟨hFundB, hS5⟩ := (require_ok_iff ..).mp hReqF
  rw [hS5] at h
  rcases (bind_ok_iff ..).mp h with ⟨maxPot, sMax, hMp, h⟩
  have hMpPos : 0 < maxPot := maxEpochPotU64_pos hRMax hMp
  have hTotPos : 0 < roll + pulled := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hFundB
    rcases hFundB with hGe | ⟨_, hGt⟩
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        have h1 := UInt64.le_iff_toNat_le.mp hMin1
        have h2 := UInt64.le_iff_toNat_le.mp hGe
        have h0V : (0 : UInt64).toNat = 0 := rfl
        have h1V : (1 : UInt64).toNat = 1 := rfl
        dsimp only [roll]
        omega)
    · exact hGt
  have ⟨hMaxMem, hSpMax⟩ : MemStackOr s0 sMax (fun _ => False) ∧ StackRoom sMax 56 := by
    unfold maxEpochPotU64 at hMp
    split at hMp
    · cases hMp
      exact ⟨MemStackOr.refl _ _, hSp.mono (by decide)⟩
    · dsimp only at hMp
      split at hMp
      · cases hMp
        exact ⟨MemStackOr.refl _ _, hSp.mono (by decide)⟩
      · obtain ⟨f, sA, hmd, hadd⟩ := (bind_ok_iff ..).mp hMp
        obtain ⟨-, -, -, hSAdd⟩ := (checkedAdd64_ok_iff ..).mp hadd
        rw [hSAdd]
        exact mulDiv64_memStackOr (k := 56) hSp hmd
  let isTermDust := mktTerminal && (decide (roll + pulled < minBatch) || (roll + pulled == 1))
  let epochPot : UInt64 := if isTermDust || decide (roll + pulled ≤ maxPot) then roll + pulled else maxPot
  have hEpPotPos : 0 < epochPot := by
    dsimp only [epochPot]
    split
    · exact hTotPos
    · exact hMpPos
  have ⟨vb, sVb, hVbMem, hSpVb, h⟩ :
      ∃ vb sVb, MemStackOr sMax sVb (fun _ => False) ∧ StackRoom sVb 40 ∧
        (do
          let epSlots ← loadU64 (dataPtr cfg) RewOff.epochSlots
          let curSlot ← getSlot
          let endSlot ← checkedAdd64 curSlot epSlots
          let newId ← checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.activeEpochId) 1
          CPI.zeroWords (dataPtr ep) 0 (EpochOff.size >>> 3)
          storeU32 (dataPtr ep) EpochOff.magic MAGIC_EPOCH
          storeU8 (dataPtr ep) EpochOff.settled 0
          pubkeyCopy (dataPtr ep + EpochOff.cfg) (keyPtr cfg)
          storeU64 (dataPtr ep) EpochOff.epochId newId
          storeU64 (dataPtr ep) EpochOff.quotePot epochPot
          storeU64 (dataPtr ep) EpochOff.virtBids vb
          storeU64 (dataPtr ep) EpochOff.startSlot curSlot
          storeU64 (dataPtr ep) EpochOff.endSlot endSlot
          pubkeyCopy (dataPtr cfg + RewOff.activeEpochAcc) (keyPtr ep)
          storeU64 (dataPtr cfg) RewOff.activeEpochId newId
          storeU64 (dataPtr cfg) RewOff.activeQuote epochPot
          storeU64 (dataPtr cfg) RewOff.rolloverQuote (roll + pulled - epochPot)
          log64 EVT_EPOCH_START newId epochPot vb endSlot) sVb = .ok () s' := by
    split at h
    · rcases (bind_ok_iff ..).mp h with ⟨vb, sVb, hVb, hRest⟩
      obtain ⟨_, hSVb⟩ := (pure_ok_iff ..).mp hVb
      rw [hSVb] at hRest
      exact ⟨vb, sMax, MemStackOr.refl _ _, hSpMax.mono (by decide), hRest⟩
    · rcases (bind_ok_iff ..).mp h with ⟨vb, sVb, hVb, hRest⟩
      have hM : MemStackOr sMax sVb (fun _ => False) ∧ StackRoom sVb 40 := by
        unfold computeVirtBidsU64 at hVb
        split at hVb
        · obtain ⟨_, s1, hreq, hv1⟩ := (bind_ok_iff ..).mp hVb
          obtain ⟨-, hS1⟩ := (require_ok_iff ..).mp hreq
          rw [hS1] at hv1
          obtain ⟨v0, s2, hmd, hrest⟩ := (bind_ok_iff ..).mp hv1
          obtain ⟨_, s3, hreq2, hpure⟩ := (bind_ok_iff ..).mp hrest
          obtain ⟨-, hS3⟩ := (require_ok_iff ..).mp hreq2
          rw [hS3] at hpure
          obtain ⟨-, hS4⟩ := (pure_ok_iff ..).mp hpure
          rw [hS4]
          exact mulDiv64Ceil_memStackOr (k := 40) hSpMax hmd
        · obtain ⟨v0, s2, hmd, hrest⟩ := (bind_ok_iff ..).mp hVb
          obtain ⟨_, s3, hreq2, hpure⟩ := (bind_ok_iff ..).mp hrest
          obtain ⟨-, hS3⟩ := (require_ok_iff ..).mp hreq2
          rw [hS3] at hpure
          obtain ⟨-, hS4⟩ := (pure_ok_iff ..).mp hpure
          rw [hS4]
          exact mulDiv64Ceil_memStackOr (k := 40) hSpMax hmd
      exact ⟨vb, sVb, hM.1, hM.2, hRest⟩
  rcases (bind_ok_iff ..).mp h with ⟨epSlots, _, hLdS, h1⟩
  cases hLdS
  rcases (bind_ok_iff ..).mp h1 with ⟨curSlot, sSl, hSl, h2⟩
  have hSlMem := getSlot_memStackOr hSpVb hSl
  rcases (bind_ok_iff ..).mp h2 with ⟨endSlot, sE, hAddE, h3⟩
  obtain ⟨_, _, _, hSE⟩ := (checkedAdd64_ok_iff ..).mp hAddE
  rw [hSE] at h3
  rcases (bind_ok_iff ..).mp h3 with ⟨_, _, hLdI, h4⟩
  cases hLdI
  rcases (bind_ok_iff ..).mp h4 with ⟨newId, sId, hAddI, h5⟩
  obtain ⟨_, _, _, hSId⟩ := (checkedAdd64_ok_iff ..).mp hAddI
  rw [hSId] at h5
  have hPreMem : MemStackOr s0 sSl (fun _ => False) :=
    (hMaxMem.trans_same hVbMem).trans_same hSlMem
  rcases (bind_ok_iff ..).mp h5 with ⟨_, sZ, hZw, h6⟩
  have hZwSpec := CPI.zeroWords_exact (dataPtr ep) 0 (EpochOff.size >>> 3) sSl sZ
    (show (dataPtr ep).toNat + (0 : UInt64).toNat + (EpochOff.size >>> 3).toNat * 8 < 2 ^ 64 by
      change (dataPtr ep).toNat + 0 + 14 * 8 < 2 ^ 64
      omega) hZw
  rcases (bind_ok_iff ..).mp h6 with ⟨_, sE1, hE1, h7⟩
  cases hE1
  rcases (bind_ok_iff ..).mp h7 with ⟨_, sE2, hE2, h8⟩
  cases hE2
  rcases (bind_ok_iff ..).mp h8 with ⟨_, sE3, hE3, h9⟩
  have hPkE := pubkeyCopy_spec (by
    have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    unfold spansDisjoint at hDisjKC ⊢
    have : EpochOff.cfg.toNat = 8 := rfl
    omega) (by
    have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    have : EpochOff.cfg.toNat = 8 := rfl
    omega) hAccKC.2 hE3
  rcases (bind_ok_iff ..).mp h9 with ⟨_, sE4, hE4, h10⟩
  cases hE4
  rcases (bind_ok_iff ..).mp h10 with ⟨_, sE5, hE5, h11⟩
  cases hE5
  rcases (bind_ok_iff ..).mp h11 with ⟨_, sE6, hE6, h12⟩
  cases hE6
  rcases (bind_ok_iff ..).mp h12 with ⟨_, sE7, hE7, h13⟩
  cases hE7
  rcases (bind_ok_iff ..).mp h13 with ⟨_, sE8, hE8, h14⟩
  cases hE8
  rcases (bind_ok_iff ..).mp h14 with ⟨_, sC1, hC1, h15⟩
  have hPkC := pubkeyCopy_spec (by
    have hOA := u64_add_toNat_noWrap (a := dataPtr cfg) (b := RewOff.activeEpochAcc) (by
      have : RewOff.activeEpochAcc.toNat = 296 := rfl
      omega)
    unfold spansDisjoint at hDisjCKE ⊢
    have : RewOff.activeEpochAcc.toNat = 296 := rfl
    omega) (by
    have hOA := u64_add_toNat_noWrap (a := dataPtr cfg) (b := RewOff.activeEpochAcc) (by
      have : RewOff.activeEpochAcc.toNat = 296 := rfl
      omega)
    have : RewOff.activeEpochAcc.toNat = 296 := rfl
    omega) hAccKE.2 hC1
  rcases (bind_ok_iff ..).mp h15 with ⟨_, sC2, hC2, h16⟩
  cases hC2
  rcases (bind_ok_iff ..).mp h16 with ⟨_, sC3, hC3, h17⟩
  cases hC3
  rcases (bind_ok_iff ..).mp h17 with ⟨_, sC4, hC4, hLog⟩
  cases hC4
  let sE8 := (((sE3.writeU64 (dataPtr ep + EpochOff.epochId) newId
    |>.writeU64 (dataPtr ep + EpochOff.quotePot) epochPot)
    |>.writeU64 (dataPtr ep + EpochOff.virtBids) vb)
    |>.writeU64 (dataPtr ep + EpochOff.startSlot) curSlot)
    |>.writeU64 (dataPtr ep + EpochOff.endSlot) endSlot
  let sLast := sC1.writeU64 (dataPtr cfg + RewOff.activeEpochId) newId
    |>.writeU64 (dataPtr cfg + RewOff.activeQuote) epochPot
    |>.writeU64 (dataPtr cfg + RewOff.rolloverQuote) (roll + pulled - epochPot)
  have hLogMem : s'.mem = sLast.mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  have hOffC : ∀ (o : UInt64), o.toNat + 8 ≤ 408 →
      (dataPtr cfg + o).toNat = (dataPtr cfg).toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hOffE : ∀ (o : UInt64), o.toNat + 8 ≤ 112 →
      (dataPtr ep + o).toNat = (dataPtr ep).toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hPostRd64 : ∀ p, s'.readU64 p = sLast.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32
    simp only [hLogMem]
  have h296 : RewOff.activeEpochAcc.toNat = 296 := rfl
  have h352 : RewOff.activeEpochId.toNat = 352 := rfl
  have h360 : RewOff.activeQuote.toNat = 360 := rfl
  have h368 : RewOff.rolloverQuote.toNat = 368 := rfl
  have hOAcc := u64_add_toNat_noWrap (a := dataPtr cfg) (b := RewOff.activeEpochAcc) (by omega)
  have hOId := hOffC RewOff.activeEpochId (by decide)
  have hOAq := hOffC RewOff.activeQuote (by decide)
  have hORq := hOffC RewOff.rolloverQuote (by decide)
  have hOEnd : (dataPtr ep + EpochOff.endSlot).toNat = (dataPtr ep).toNat + 88 := hOffE EpochOff.endSlot (by decide)
  have hOSt : (dataPtr ep + EpochOff.startSlot).toNat = (dataPtr ep).toNat + 80 := hOffE EpochOff.startSlot (by decide)
  have hOVb : (dataPtr ep + EpochOff.virtBids).toNat = (dataPtr ep).toNat + 56 := hOffE EpochOff.virtBids (by decide)
  have hOQp : (dataPtr ep + EpochOff.quotePot).toNat = (dataPtr ep).toNat + 48 := hOffE EpochOff.quotePot (by decide)
  have hOEid : (dataPtr ep + EpochOff.epochId).toNat = (dataPtr ep).toNat + 40 := hOffE EpochOff.epochId (by decide)
  have hNot8 (p x : Ptr) (hp : p.toNat + 8 ≤ 2 ^ 64) (hSep : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
      ¬ inSpan p 8 x := fun hi => by
    unfold inSpan at hi
    omega
  have hSE8Out (x : Ptr)
      (hOut : (x.toNat < (dataPtr ep).toNat + 40 ∨ (dataPtr ep).toNat + 64 ≤ x.toNat) ∧
        (x.toNat < (dataPtr ep).toNat + 80 ∨ (dataPtr ep).toNat + 96 ≤ x.toNat)) :
      sE8.mem x = sE3.mem x := by
    dsimp only [sE8]
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega))]
  -- Helper: any byte `x` outside `dataPtr ep` is unchanged from `sSl` to `sE8`
  have hNotEpUnch : ∀ x, ¬ inSpan (dataPtr ep) 112 x → sE8.mem x = sSl.mem x := fun x hNotEp => by
    rw [hSE8Out x (by
      unfold inSpan at hNotEp
      omega)]
    have hEqE3 : sE3.mem x = ((sZ.writeU32 (dataPtr ep + EpochOff.magic) MAGIC_EPOCH).writeU8
        (dataPtr ep + EpochOff.settled) 0).mem x := hPkE.2 x (fun hIn => hNotEp (by
      have hO := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
        have : EpochOff.cfg.toNat = 8 := rfl
        omega)
      unfold inSpanNat at hIn
      unfold inSpan
      have : EpochOff.cfg.toNat = 8 := rfl
      omega))
    rw [hEqE3,
      mem_writeU8_ne _ _ _ _ (fun hEq => hNotEp (by
        have hO := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.settled) (by
          have : EpochOff.settled.toNat = 4 := rfl
          omega)
        unfold inSpan
        rw [hEq, hO]
        have : EpochOff.settled.toNat = 4 := rfl
        omega)),
      mem_writeU32_outside_span _ _ _ _ (by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
        omega) (fun hIn => hNotEp (by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hIn
        unfold inSpan at hIn ⊢
        omega))]
    exact hZwSpec.2.2 x (by
      unfold inSpan at hNotEp
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h14 : (EpochOff.size >>> 3).toNat = 14 := rfl
      by_cases hLt : x.toNat < (dataPtr ep).toNat
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
  -- Any byte `x` in `dataPtr ep` is unchanged from `sE8` to `s'`
  have hEpPostEq : ∀ x, inSpan (dataPtr ep) 112 x → s'.mem x = sE8.mem x := fun x hx => by
    have hNotC : ∀ (p w : UInt64),
        (dataPtr cfg).toNat ≤ p.toNat → p.toNat + w.toNat ≤ (dataPtr cfg).toNat + 408 →
        ¬ inSpan p w x := fun p w hLo hHi hIn => by
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hIn
      omega
    rw [hLogMem]
    change (sC1.writeU64 (dataPtr cfg + RewOff.activeEpochId) newId
      |>.writeU64 (dataPtr cfg + RewOff.activeQuote) epochPot
      |>.writeU64 (dataPtr cfg + RewOff.rolloverQuote) (roll + pulled - epochPot)).mem x = sE8.mem x
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 8 (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 8 (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC _ 8 (by omega) (by omega))]
    exact hPkC.2 x (fun hIn => hNotC (dataPtr cfg + RewOff.activeEpochAcc) 32 (by omega) (by omega)
      (by
        unfold inSpanNat at hIn
        unfold inSpan
        omega))
  have hActPost : s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot := by
    rw [hPostRd64]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
      unfold spansDisjoint
      omega)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hAccPost : readPubkey s' (dataPtr cfg + RewOff.activeEpochAcc) = readPubkey s0 (keyPtr ep) := by
    have h1 : readPubkey s' (dataPtr cfg + RewOff.activeEpochAcc) =
        readPubkey sC1 (dataPtr cfg + RewOff.activeEpochAcc) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        rw [hLogMem]
        change (sC1.writeU64 (dataPtr cfg + RewOff.activeEpochId) newId
          |>.writeU64 (dataPtr cfg + RewOff.activeQuote) epochPot
          |>.writeU64 (dataPtr cfg + RewOff.rolloverQuote) (roll + pulled - epochPot)).mem x = sC1.mem x
        unfold inSpan at hx
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
          mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
          mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega))]
    have h2 : readPubkey sC1 (dataPtr cfg + RewOff.activeEpochAcc) = readPubkey sE8 (keyPtr ep) := hPkC.1
    have h3 : readPubkey sE8 (keyPtr ep) = readPubkey s0 (keyPtr ep) :=
      readPubkey_eq_of_memEqRange hAccKE.2 fun x hx => by
        have hNotE : ¬ inSpan (dataPtr ep) 112 x := fun hi => by
          unfold spansDisjoint at hDisjKE
          unfold inSpan at hx hi
          omega
        rw [hNotEpUnch x hNotE]
        exact hPreMem x (fun hB => hB.elim (by
          unfold inSpan at hx
          omega) False.elim)
    exact h1.trans (h2.trans h3)
  have hCfgRest : ∀ x, inSpan (dataPtr cfg) 408 x →
      ¬ inSpan (dataPtr cfg + RewOff.activeEpochAcc) 32 x →
      ¬ inSpan (dataPtr cfg + RewOff.activeEpochId) 24 x →
      s'.mem x = s0.mem x := fun x hx hNotAcc hNotId => by
    rw [hLogMem]
    change (sC1.writeU64 (dataPtr cfg + RewOff.activeEpochId) newId
      |>.writeU64 (dataPtr cfg + RewOff.activeQuote) epochPot
      |>.writeU64 (dataPtr cfg + RewOff.rolloverQuote) (roll + pulled - epochPot)).mem x = s0.mem x
    have hOutId : x.toNat < (dataPtr cfg + RewOff.activeEpochId).toNat ∨
        (dataPtr cfg + RewOff.activeEpochId).toNat + 24 ≤ x.toNat :=
      Classical.byContradiction fun hIn => hNotId (by
        unfold inSpan
        omega)
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      hPkC.2 x (fun hIn => hNotAcc (by
        unfold inSpanNat at hIn
        unfold inSpan
        omega))]
    have hNotEp : ¬ inSpan (dataPtr ep) 112 x := fun hEp => by
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hEp
      omega
    rw [hNotEpUnch x hNotEp]
    exact hPreMem x (fun hB => hB.elim (by
      unfold inSpan at hx
      omega) False.elim)
  -- Ep field reads on `s'` via `hEpPostEq`
  have hEpRd64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      s'.readU64 (dataPtr ep + o) = sE8.readU64 (dataPtr ep + o) := by
    have hO := hOffE o ho
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEpPostEq x (by
        unfold inSpan at hx ⊢
        omega)
  have hEpZero64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) (hLo : 96 ≤ o.toNat ∨ (64 ≤ o.toNat ∧ o.toNat + 8 ≤ 72)) :
      s'.readU64 (dataPtr ep + o) = 0 := by
    have hO := hOffE o ho
    rw [hEpRd64 o ho]
    have hEqE3 : sE8.readU64 (dataPtr ep + o) = sE3.readU64 (dataPtr ep + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hSE8Out x (by
          unfold inSpan at hx
          omega)
    rw [hEqE3]
    have hEqZ : sE3.readU64 (dataPtr ep + o) = sZ.readU64 (dataPtr ep + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hNotCfg : ¬ inSpanNat (dataPtr ep + EpochOff.cfg) 32 x := fun hIn => by
          have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
            have : EpochOff.cfg.toNat = 8 := rfl
            omega)
          unfold inSpanNat at hIn
          have : EpochOff.cfg.toNat = 8 := rfl
          omega
        rw [hPkE.2 x hNotCfg,
          mem_writeU8_ne _ _ _ _ (fun hEq => by
            have hOS := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.settled) (by
              have : EpochOff.settled.toNat = 4 := rfl
              omega)
            have := congrArg UInt64.toNat hEq
            have : EpochOff.settled.toNat = 4 := rfl
            omega),
          mem_writeU32_outside_span _ _ _ _ (by
            rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
            omega) (fun hIn => by
            rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hIn
            unfold inSpan at hIn
            omega)]
    rw [hEqZ]
    have hAllZero : ∀ j : Nat, j < 8 → sZ.mem (dataPtr ep + o + UInt64.ofNat j) = 0 := fun j hj => by
      have hB := u64_add_ofNat_toNat_noWrap (a := dataPtr ep + o) (k := j) (by omega)
      exact hZwSpec.2.1 (dataPtr ep + o + UInt64.ofNat j) (by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h14 : (EpochOff.size >>> 3).toNat = 14 := rfl
        omega) (by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h14 : (EpochOff.size >>> 3).toNat = 14 := rfl
        omega)
    unfold SvmState.readU64 SvmState.readU32
    have h0' : dataPtr ep + o = dataPtr ep + o + UInt64.ofNat 0 := by simp
    have h4' : dataPtr ep + o + 4 = dataPtr ep + o + UInt64.ofNat 4 := rfl
    have h5' : dataPtr ep + o + 4 + 1 = dataPtr ep + o + UInt64.ofNat 5 := by
      rw [UInt64.add_assoc]
      rfl
    have h6' : dataPtr ep + o + 4 + 2 = dataPtr ep + o + UInt64.ofNat 6 := by
      rw [UInt64.add_assoc]
      rfl
    have h7' : dataPtr ep + o + 4 + 3 = dataPtr ep + o + UInt64.ofNat 7 := by
      rw [UInt64.add_assoc]
      rfl
    rw [h0', hAllZero 0 (by decide), ← h0',
      show dataPtr ep + o + 1 = dataPtr ep + o + UInt64.ofNat 1 from rfl, hAllZero 1 (by decide),
      show dataPtr ep + o + 2 = dataPtr ep + o + UInt64.ofNat 2 from rfl, hAllZero 2 (by decide),
      show dataPtr ep + o + 3 = dataPtr ep + o + UInt64.ofNat 3 from rfl, hAllZero 3 (by decide),
      h4', hAllZero 4 (by decide), ← h4',
      h5', hAllZero 5 (by decide), h6', hAllZero 6 (by decide), h7', hAllZero 7 (by decide)]
    decide
  refine ⟨hActPost.symm ▸ hEpPotPos, hAccPost, hCfgRest, ?_, ?_, ?_, ?_,
    hEpZero64 EpochOff.totalBids (by decide) (Or.inr (by decide)),
    hEpZero64 EpochOff.claimedBids (by decide) (Or.inl (by decide)),
    hEpZero64 EpochOff.claimedQuote (by decide) (Or.inl (by decide))⟩
  · have hEq : s'.readU32 (dataPtr ep + EpochOff.magic) =
        ((sZ.writeU32 (dataPtr ep + EpochOff.magic) MAGIC_EPOCH).readU32 (dataPtr ep + EpochOff.magic)) :=
      readU32_eq_of_memEqRange (by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        rw [hEpPostEq x (by
          unfold inSpan
          omega),
          hSE8Out x (by omega),
          hPkE.2 x (fun hi => by
            have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
              have : EpochOff.cfg.toNat = 8 := rfl
              omega)
            unfold inSpanNat at hi
            have : EpochOff.cfg.toNat = 8 := rfl
            omega),
          mem_writeU8_ne _ _ _ _ (fun hEq => by
            have hOS := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.settled) (by
              have : EpochOff.settled.toNat = 4 := rfl
              omega)
            have := congrArg UInt64.toNat hEq
            have : EpochOff.settled.toNat = 4 := rfl
            omega)]
    rw [hEq, readU32_writeU32_same]
  · change s'.mem (dataPtr ep + EpochOff.settled) = 0
    have hOS := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.settled) (by
      have : EpochOff.settled.toNat = 4 := rfl
      omega)
    have h4s : EpochOff.settled.toNat = 4 := rfl
    rw [hEpPostEq _ (by
      unfold inSpan
      omega),
      hSE8Out _ (by omega),
      hPkE.2 _ (fun hi => by
        have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
          have : EpochOff.cfg.toNat = 8 := rfl
          omega)
        unfold inSpanNat at hi
        have : EpochOff.cfg.toNat = 8 := rfl
        omega)]
    simp [SvmState.writeU8]
  · have hOC := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.cfg) (by
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    have h8c : EpochOff.cfg.toNat = 8 := rfl
    have h1 : readPubkey s' (dataPtr ep + EpochOff.cfg) = readPubkey sE3 (dataPtr ep + EpochOff.cfg) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        rw [hEpPostEq x (by
          unfold inSpan
          omega),
          hSE8Out x (by omega)]
    have h2 : readPubkey sE3 (dataPtr ep + EpochOff.cfg) =
        readPubkey ((sZ.writeU32 (dataPtr ep + EpochOff.magic) MAGIC_EPOCH).writeU8
          (dataPtr ep + EpochOff.settled) 0) (keyPtr cfg) := hPkE.1
    have h3 : readPubkey ((sZ.writeU32 (dataPtr ep + EpochOff.magic) MAGIC_EPOCH).writeU8
          (dataPtr ep + EpochOff.settled) 0) (keyPtr cfg) = readPubkey s0 (keyPtr cfg) :=
      readPubkey_eq_of_memEqRange hAccKC.2 fun x hx => by
        have hNotEp : ¬ inSpan (dataPtr ep) 112 x := fun hi => by
          unfold spansDisjoint at hDisjKC
          unfold inSpan at hx hi
          omega
        rw [mem_writeU8_ne _ _ _ _ (fun hEq => hNotEp (by
          have hOS := u64_add_toNat_noWrap (a := dataPtr ep) (b := EpochOff.settled) (by
            have : EpochOff.settled.toNat = 4 := rfl
            omega)
          unfold inSpan
          rw [hEq, hOS]
          have : EpochOff.settled.toNat = 4 := rfl
          omega)),
          mem_writeU32_outside_span _ _ _ _ (by
            rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
            omega) (fun hi => hNotEp (by
            rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hi
            unfold inSpan at hi ⊢
            omega)),
          hZwSpec.2.2 x (by
            unfold inSpan at hNotEp
            have h0 : (0 : UInt64).toNat = 0 := rfl
            have h14 : (EpochOff.size >>> 3).toNat = 14 := rfl
            by_cases hLt : x.toNat < (dataPtr ep).toNat
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))]
        exact hPreMem x (fun hB => hB.elim (by
          unfold inSpan at hx
          omega) False.elim)
    exact h1.trans (h2.trans h3)
  · rw [hActPost, hEpRd64 EpochOff.quotePot (by decide)]
    have hEqQ : sE8.readU64 (dataPtr ep + EpochOff.quotePot) =
        ((sE3.writeU64 (dataPtr ep + EpochOff.epochId) newId).writeU64
          (dataPtr ep + EpochOff.quotePot) epochPot).readU64 (dataPtr ep + EpochOff.quotePot) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        dsimp only [sE8]
        unfold inSpan at hx
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
          mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
          mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega))]
    rw [hEqQ]
    exact SvmState.readU64_writeU64_same _ _ _

/-- Passing Op 1 (`StartEpoch`) preserves all `RewardCfg` immutable/pending fields, sets
    `activeEpochAcc = epKey` and `0 < activeQuote'`, conserves `active' + rollover' = rollover0`,
    initializes fresh `ep'` with `settled = 0`, `totalBids = claimedBids = claimedQuote = 0`,
    and strictly frames all accounts outside `{cfgKey, epKey}`. -/
theorem startEpoch_ledger_step {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cfg0 : ChainAcct}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardLive c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hOk : rewardOk c pid ms sg ix = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data) (hRMax : rewReserveRate cfg0.data ≤ MAX_RATE_E6) :
    ∃ epKey cfg' ep',
      cfgKey ≠ epKey ∧ epKey ≠ rewQuoteVault cfg0.data ∧
      epMagic (c.acctOrEmpty epKey).data = 0 ∧
      rewActiveQuote cfg0.data = 0 ∧
      (runReward c pid ms sg ix).accts cfgKey = some cfg' ∧
      (runReward c pid ms sg ix).accts epKey = some ep' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewPendingClaims cfg'.data = rewPendingClaims cfg0.data ∧
      rewActiveEpochAcc cfg'.data = epKey ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat ∧
      ep'.owner = pid ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epCfg ep'.data = cfgKey ∧
      epSettled ep'.data = 0 ∧ epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
      (∀ k, k ≠ cfgKey → k ≠ epKey → (runReward c pid ms sg ix).accts k = c.accts k) := by
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hRun : handleStartEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
    rw [hD] at hDisp
    exact hDisp
  obtain ⟨hLenMs, hWr0A, hWr1A, hLen0A, _, hLen1A, hMag1A, hAct0A,
    hBind, _, _, _, hTailRun, _⟩ := startEpoch_extract_slots S hRun
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := list_ge10' hLenMs
  have hCfgKeyEq : m0.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgKeyEq
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f7 := S.facts 7 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK7 : S.slots.key ⟨7, by omega⟩ = m7.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp [TxSlotBundle.acct, hK0, Chain.acctOrEmpty, hCfg0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by simp [TxSlotBundle.acct, hK1]
  have hLt64 : ∀ j : Fin ms.length, (S.slots.acct j).data.size < 2 ^ 64 := fun j =>
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem j.isLt))
  have hSz1 : (c.acctOrEmpty m1.key).data.size = 112 := by
    have hN := congrArg UInt64.toNat (f1.dataLen.symm.trans hLen1A)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨1, by omega⟩), hAc1] at hN
    exact hN
  have hEpOwnPre : (c.acctOrEmpty m1.key).owner = pid := by
    obtain ⟨n, cfgV, epV, _, _, _, _, _, _, _, _, _, progId, hAcc, _, _, _⟩ :=
      rewardModule_startEpoch_requires_vault_owner ACC_MEM_LO S.slots.sPre sPost hRun
    have hParseS := (TxForward.fwd_parseIxOnly S.slots).run
    cases hAcc.1.symm.trans hParseS
    have hE1 : epV = S.slots.slotPtr 1 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.1
    subst hE1
    have hOwnEq := hAcc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPid := serializeTx_progId_eq c ms sg ix pid S.bounds
    have hO1 : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 1)) = (c.acctOrEmpty m1.key).owner := by
      have h := f1.owner
      rw [hAc1] at h
      exact h
    exact hO1.symm.trans (hOwnEq.trans hPid)
  have hNe01 : m0.key ≠ m1.key := by
    rw [← hK0, ← hK1]
    exact S.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
  have hQVKey : m7.key = rewQuoteVault cfg0.data := by
    have hPk := f0.readPubkey RewOff.quoteVault (by
      rw [hAc0, hCfgSz]
      decide)
    rw [hAc0] at hPk
    exact hK7.symm.trans (f7.key.symm.trans (hBind.2.2.2.2.trans hPk))
  have hNe1QV : m1.key ≠ rewQuoteVault cfg0.data := by
    rw [← hQVKey, ← hK1, ← hK7]
    exact S.key_ne (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 7))
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  dsimp only at hI0 hI1
  have hRewSzV : RewOff.size.toNat = 408 := rfl
  rw [hAc0, hCfgSz] at hI0
  rw [hAc1, hSz1] at hI1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hKey0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hKey1N : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hSpC := f0.spanValid (w := 408) (by
    rw [hAc0, hCfgSz]
    decide)
  have hSpE := f1.spanValid (w := 112) (by
    rw [hAc1, hSz1]
    decide)
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hd := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (oi := 0) (wi := 408) (oj := 0) (wj := 112)
      (by
        rw [hAc0, hCfgSz]
        decide)
      (by
        rw [hAc1, hSz1]
        decide)
    simpa only [UInt64.add_zero] using hd
  have hDisjKC : spansDisjoint (keyPtr (S.slots.slotPtr 0)) 32 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hSlotD := slotDisjoint (b := S.slots) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
    unfold SlotDisjoint at hSlotD
    dsimp only at hSlotD
    rw [hAc0, hCfgSz, hAc1, hSz1] at hSlotD
    unfold spansDisjoint
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have hRew : RewOff.size.toNat = 408 := rfl
    omega
  have hDisjKE : spansDisjoint (keyPtr (S.slots.slotPtr 1)) 32 (dataPtr (S.slots.slotPtr 1)) 112 := by
    unfold spansDisjoint
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  have hDisjCKE : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (keyPtr (S.slots.slotPtr 1)) 32 := by
    have hSlotD := slotDisjoint (b := S.slots) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
    unfold SlotDisjoint at hSlotD
    dsimp only at hSlotD
    rw [hAc0, hCfgSz, hAc1, hSz1] at hSlotD
    unfold spansDisjoint
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h408 : (408 : UInt64).toNat = 408 := rfl
    omega
  have hMinPre : 1 ≤ S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.minBatchQuote) := by
    rw [f0.readU64 RewOff.minBatchQuote (by
      rw [hAc0, hCfgSz]
      decide), hAc0]
    exact hMin1
  have hRMaxPre : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6) ≤ MAX_RATE_E6 := by
    rw [f0.readU64 RewOff.reserveRateE6 (by
      rw [hAc0, hCfgSz]
      decide), hAc0]
    exact hRMax
  obtain ⟨hActPosP, hAccEqP, hCfgRestP, hEpMagP, hEpSetP, hEpCfgP, hEpQpP, hEpTbP, hEpCbP, hEpCqP⟩ :=
    startEpochTail_ledger_writes (S.slots.slotPtr 0) (S.slots.slotPtr 1) _ 0
      (S.room (by decide)) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      hSpC.2 hSpE.2 hDisj01 hDisjKC hDisjKE hDisjCKE hMinPre hRMaxPre hTailRun
  have hFr := startEpochTail_memStackOr _ _ _ 0 (S.room (by decide)) hSpC.2 hSpE.2 hTailRun
  have hNatSum := startEpochTail_nat_sum _ _ _ 0 hSpC.2 hTailRun
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := f0.writable.mp hWr0A
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := f1.writable.mp hWr1A
  have hHdr0 := slot_hdr_unchanged_of_two_data S (i := ⟨0, by omega⟩) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    hFr (by
      rw [hAc0, hCfgSz]
      decide) (by
      rw [hAc1, hSz1]
      decide)
  have hHdr1 := slot_hdr_unchanged_of_two_data S (i := ⟨1, by omega⟩) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    hFr (by
      rw [hAc0, hCfgSz]
      decide) (by
      rw [hAc1, hSz1]
      decide)
  have rb0 := (readback_of_header (b := S.slots) (i := ⟨0, by omega⟩) ⟨S.nonDup ⟨0, by omega⟩, hWr0⟩
    (live_of_size_ne_zero hLive hWr0 (by
      rw [hK0]
      change (c.acctOrEmpty m0.key).data.size ≠ 0
      rw [Chain.acctOrEmpty, hCfg0, hCfgSz]
      decide)) hHdr0).1
  have rb1 := (readback_of_header (b := S.slots) (i := ⟨1, by omega⟩) ⟨S.nonDup ⟨1, by omega⟩, hWr1⟩
    (live_of_size_ne_zero hLive hWr1 (by
      rw [hK1]
      omega)) hHdr1).1
  have hCommitEq := runReward_of_ok hDisp
  let cfg' := (commitTx c ms sg sPost).acctOrEmpty m0.key
  let ep' := (commitTx c ms sg sPost).acctOrEmpty m1.key
  have hFitC (off w : UInt64) (ho : off.toNat + w.toNat ≤ 408) :
      off.toNat + w.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    rw [hAc0, hCfgSz]
    have : RewOff.size.toNat = 408 := rfl
    omega
  have hFitE (off w : UInt64) (ho : off.toNat + w.toNat ≤ 112) :
      off.toNat + w.toNat ≤ (S.slots.acct ⟨1, by omega⟩).data.size := by
    rw [hAc1, hSz1]
    omega
  have hCfgKeepByte (off : Nat) (hLt : off < 408) (hNotA : off < 296 ∨ 328 ≤ off)
      (hNotI : off < 352 ∨ 376 ≤ off) :
      sPost.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (k := off) (by omega)
    have hOA := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochAcc) (by
      have : RewOff.activeEpochAcc.toNat = 296 := rfl
      omega)
    have hOI := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochId) (by
      have : RewOff.activeEpochId.toNat = 352 := rfl
      omega)
    exact hCfgRestP _ (by
      unfold inSpan
      have : (408 : UInt64).toNat = 408 := rfl
      omega) (fun hi => by
      unfold inSpan at hi
      have : (32 : UInt64).toNat = 32 := rfl
      have : RewOff.activeEpochAcc.toNat = 296 := rfl
      omega) (fun hi => by
      unfold inSpan at hi
      have : (24 : UInt64).toNat = 24 := rfl
      have : RewOff.activeEpochId.toNat = 352 := rfl
      omega)
  have hCfgKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 408)
      (hNotA : o.toNat + 8 ≤ 296 ∨ 328 ≤ o.toNat) (hNotI : o.toNat + 8 ≤ 352 ∨ 376 ≤ o.toNat) :
      byteArrayReadU64 cfg'.data o.toNat = byteArrayReadU64 cfg0.data o.toNat := by
    have hRb : byteArrayReadU64 cfg'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) := by
      dsimp only [cfg']
      rw [← hK0]
      exact slot_readU64_of_readback rb0 (hFitC o 8 ho)
    have hPre : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat := by
      have h := f0.readU64 o (hFitC o 8 ho)
      rw [hAc0] at h
      exact h
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 296) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hRb : byteArrayReadPubkey cfg'.data o.toNat = readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) := by
      dsimp only [cfg']
      rw [← hK0]
      exact slot_readPubkey_of_readback rb0 (hFitC o 32 (by omega))
    have hPre : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + o) =
        byteArrayReadPubkey cfg0.data o.toNat := by
      have h := f0.readPubkey o (hFitC o 32 (by omega))
      rw [hAc0] at h
      exact h
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + o) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  have hFrame : ∀ k, k ≠ m0.key → k ≠ m1.key → (commitTx c ms sg sPost).accts k = c.accts k := by
    intro k hk0 hk1
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1]) :=
      hFr.weaken fun x hx => by
        rcases hx with h0 | h1
        · exact ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            unfold inSpan at h0
            rw [hAc0, hCfgSz]
            have : (408 : UInt64).toNat = 408 := rfl
            have : RewOff.size.toNat = 408 := rfl
            omega⟩
        · exact ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            unfold inSpan at h1
            rw [hAc1, hSz1]
            have : (112 : UInt64).toNat = 112 := rfl
            omega⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact fun hEq => hk0 (hEq.symm.trans hK0)
      · exact fun hEq => hk1 (hEq.symm.trans hK1)
  have hMag1C : epMagic (c.acctOrEmpty m1.key).data = 0 := by
    have h := (f1.readU32 0 (by
      rw [hAc1, hSz1]
      decide)).symm.trans hMag1A
    rw [hAc1] at h
    exact h
  have hAct0C : rewActiveQuote cfg0.data = 0 := by
    have h := (f0.readU64 RewOff.activeQuote (hFitC RewOff.activeQuote 8 (by decide))).symm.trans hAct0A
    rw [hAc0] at h
    exact h
  have hRbAq : rewActiveQuote cfg'.data = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) := by
    dsimp only [cfg']
    rw [← hK0]
    exact slot_readU64_of_readback rb0 (hFitC RewOff.activeQuote 8 (by decide))
  have hRbRq : rewRolloverQuote cfg'.data = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) := by
    dsimp only [cfg']
    rw [← hK0]
    exact slot_readU64_of_readback rb0 (hFitC RewOff.rolloverQuote 8 (by decide))
  have hRbE64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      byteArrayReadU64 ep'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) := by
    dsimp only [ep']
    rw [← hK1]
    exact slot_readU64_of_readback rb1 (hFitE o 8 ho)
  rw [hCommitEq]
  refine ⟨m1.key, cfg', ep', hNe01, hNe1QV, hMag1C, hAct0C,
    by
      dsimp only [cfg']
      rw [← hK0]
      exact rb0.lookup,
    by
      dsimp only [ep']
      rw [← hK1]
      exact rb1.lookup,
    by
      have h := rb0.owner_eq
      rw [hK0, hAc0, hCfgOwn] at h
      exact h,
    by
      have h := rb0.data_size_eq
      rw [hK0, hAc0, hCfgSz] at h
      exact h,
    ?_, ?_,
    hCfgKeepU64 RewOff.minBatchQuote (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hCfgKeepU64 RewOff.reserveRateE6 (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hCfgKeepPk RewOff.quoteVault (by decide),
    hCfgKeepPk RewOff.targetEscrow (by decide),
    hCfgKeepU64 RewOff.pendingClaims (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    ?_, hRbAq.symm ▸ hActPosP, ?_,
    by
      have h := rb1.owner_eq
      rw [hK1, hAc1, hEpOwnPre] at h
      exact h,
    by
      have h := rb1.data_size_eq
      rw [hK1, hAc1, hSz1] at h
      exact h,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFrame⟩
  · have hRb : rewMagic cfg'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) := by
      dsimp only [cfg']
      rw [← hK0]
      exact slot_readU32_of_readback rb0 (hFitC RewOff.magic 4 (by decide))
    have hPre : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = rewMagic cfg0.data := by
      have h := f0.readU32 RewOff.magic (hFitC RewOff.magic 4 (by decide))
      rw [hAc0] at h
      exact h
    have hEq : sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) =
        S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) :=
      readU32_eq_of_memEqRange (by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : rewBurnMode cfg'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) := by
      dsimp only [cfg']
      rw [← hK0]
      exact slot_readU8_of_readback rb0 (hFitC RewOff.burnMode 1 (by decide))
    have hPre : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) = rewBurnMode cfg0.data := by
      have h := f0.readU8 RewOff.burnMode (hFitC RewOff.burnMode 1 (by decide))
      rw [hAc0] at h
      exact h
    have hEq : sPost.mem (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) :=
      hCfgKeepByte 5 (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    exact hRb.trans (hEq.trans hPre)
  · have hRb : rewActiveEpochAcc cfg'.data =
        readPubkey sPost (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) := by
      dsimp only [cfg']
      rw [← hK0]
      exact slot_readPubkey_of_readback rb0 (hFitC RewOff.activeEpochAcc 32 (by decide))
    exact hRb.trans (hAccEqP.trans (f1.key.trans hK1))
  · rw [hRbAq, hRbRq, hNatSum, UInt64.add_zero]
    rw [f0.readU64 RewOff.rolloverQuote (hFitC RewOff.rolloverQuote 8 (by decide)), hAc0]
  · have hRb : epMagic ep'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) := by
      dsimp only [ep']
      rw [← hK1]
      exact slot_readU32_of_readback rb1 (hFitE EpochOff.magic 4 (by decide))
    exact hRb.trans hEpMagP
  · have hRb : epCfg ep'.data = readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) := by
      dsimp only [ep']
      rw [← hK1]
      exact slot_readPubkey_of_readback rb1 (hFitE EpochOff.cfg 32 (by decide))
    exact hRb.trans (hEpCfgP.trans (f0.key.trans hK0))
  · have hRb : epSettled ep'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) := by
      dsimp only [ep']
      rw [← hK1]
      exact slot_readU8_of_readback rb1 (hFitE EpochOff.settled 1 (by decide))
    exact hRb.trans hEpSetP
  · exact (hRbE64 EpochOff.quotePot (by decide)).trans (hEpQpP.trans hRbAq.symm)
  · exact (hRbE64 EpochOff.totalBids (by decide)).trans hEpTbP
  · exact (hRbE64 EpochOff.claimedBids (by decide)).trans hEpCbP
  · exact (hRbE64 EpochOff.claimedQuote (by decide)).trans hEpCqP

end Percolator.Reward.Proofs
