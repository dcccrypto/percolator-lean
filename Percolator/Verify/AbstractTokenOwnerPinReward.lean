import Percolator.Verify.AbstractTokenOwnerPinCore
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.Hygiene

/-!
Issue #126 (Part 2 — RewardModule Init/Start/Claim/Settle & Burn): SPL/Token-2022 owner pins for
RewardModule `InitReward`, `StartEpoch`, `ClaimQuote`, `SettleEpoch` (including burn and zero-bid
initialized-provenance paths).
-/

namespace Percolator.Verify.AbstractTokenOwnerPinReward

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.DoStep
open Percolator.Core Percolator.Verify.AbstractTokenOwnerPinCore

/-- The burn alternative in RewardModule settlement also pins escrow and mint owners. -/
theorem reward_settleEpoch_burn_ownerPin
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {src mint : CpiAccountInfo}
    (canonical : isSplTokenV1Inv mem inv ∨ isToken2022Inv mem inv)
    (len : inv.dataLen ≥ 9) (opcode : mem inv.dataPtr = 8)
    (resolved : isSplTokenV1Inv mem inv → ∃ auth', resolveDefaultCpiInfos mem inv = some [src, mint, auth'])
    (run : token2022CpiHandler mem inv = (0, mem')) :
    InvocationOwnerPin mem inv mint src := by
  rcases canonical with classic | token2022
  · obtain ⟨auth', hRes⟩ := resolved classic
    rw [token2022CpiHandler_agree_default mem inv (fun h => (Token2022Cpi.distinctPrograms h).1 classic)] at run
    rcases classic with ⟨w0, w1, w2, w3⟩
    have len1 : ¬ inv.dataLen < 1 := by
      have hlen := UInt64.le_iff_toNat_le.mp len
      intro h
      have := UInt64.lt_iff_toNat_lt.mp h
      change 9 ≤ inv.dataLen.toNat at hlen
      change inv.dataLen.toNat < 1 at this
      omega
    unfold defaultCpiHandler at run
    simp only [hRes, w0, w1, w2, w3, len1, UInt64.not_lt.mpr len, opcode, Bool.false_eq_true, ↓reduceIte,
      show ((8 : UInt8) == 3) = false from rfl, show ((8 : UInt8) == 12) = false from rfl,
      show ((8 : UInt8) == 7) = false from rfl, beq_self_eq_true] at run
    rw [show ((0x93a165d7e1f6dd06 ||| 0xac79ebce46e1cbd9 ||| 0x91375b5fed85b41c ||| 0xa900ff7e85f58c3a : UInt64) == 0)
      = false from rfl, show (true && true && true && true) = true from rfl] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    split at run
    next => cases run
    next good =>
      have c := Bool.eq_false_iff.mpr good
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', and_assoc] at c
      obtain ⟨_, _, _, hs, hm, _⟩ := c
      have hs' := (memEq32_iff_readPubkey { mem := mem } _ _).mp hs
      have hm' := (memEq32_iff_readPubkey { mem := mem } _ _).mp hm
      exact ⟨hm'.symm, hm'.trans hs'.symm⟩
  · simp only [token2022CpiHandler, (isToken2022InvB_iff ..).mpr token2022, ↓reduceIte,
      Token2022Cpi.execToken2022, opcode, show ((8 : UInt8) == 18) = false from rfl,
      show ((8 : UInt8) == 12) = false from rfl, Bool.false_eq_true] at run
    cases run

/-- ClaimQuote checks both quote owners even when the payout is zero. -/
theorem reward_claimQuote_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleClaimQuote input s = .ok () t) :
    ∃ (n : UInt64) (cfg ep rc bd au vault dst mint tok : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧ AccountView.nextCursor cfg s = .ok ep s ∧
      AccountView.nextCursor ep s = .ok rc s ∧ AccountView.nextCursor rc s = .ok bd s ∧
      AccountView.nextCursor bd s = .ok au s ∧ AccountView.nextCursor au s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok dst s ∧ AccountView.nextCursor dst s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok tok s ∧ OwnerPin s mint vault tok := by
  unfold RewardModule.handleClaimQuote RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  exact ⟨v.1, v.2.1, epochAcc, bidReceipt, bidder, rewAuthPda, quoteVault, bidderQuoteTok, quoteMint, quoteTokProg,
    v.2.2.1, v.2.2.2, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7,
    hkey.symm, hkey.trans hkey_1.symm⟩

/-- StartEpoch checks both quote owners even when no Core reward CPI is needed. -/
theorem reward_startEpoch_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleStartEpoch input s = .ok () t) :
    ∃ (n : UInt64) (cfg ep dex mkt au mint dexVault vault tok prog : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧ AccountView.nextCursor cfg s = .ok ep s ∧
      AccountView.nextCursor ep s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok au s ∧ AccountView.nextCursor au s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok dexVault s ∧ AccountView.nextCursor dexVault s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok tok s ∧ AccountView.nextCursor tok s = .ok prog s ∧
      OwnerPin s mint vault tok := by
  unfold RewardModule.handleStartEpoch RewardModule.checkRewardCfg at run
  simp only [bind_assoc] at run
  svm_symexec run
  exact ⟨v.1, v.2.1, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg,
    v.2.2.1, v.2.2.2, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
    hcursor_7, hcursor_8, hkey.symm, hkey.trans hkey_1.symm⟩

private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right

private theorem initTokOwner {vault tok mint auth : AccountView} {s t : SvmState}
    (run : RewardModule.checkInitializedTokAcc vault tok mint auth s = .ok () t) :
    accOwner s vault = accKey s tok := by
  unfold RewardModule.checkInitializedTokAcc at run
  svm_symexec run
  exact hreq

/-- Initialization pins quote custody and the effective target accounts, including ABI duplicates. -/
theorem reward_init_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleInitReward input s = .ok () t) :
    ∃ (n : UInt64) (cfg admin prog dex mkt auth qm qv qt tm tv tt : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, pid) s ∧ AccountView.nextCursor cfg s = .ok admin s ∧
      AccountView.nextCursor admin s = .ok prog s ∧ AccountView.nextCursor prog s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok auth s ∧
      AccountView.nextCursor auth s = .ok qm s ∧ AccountView.nextCursor qm s = .ok qv s ∧
      AccountView.nextCursor qv s = .ok qt s ∧ AccountView.nextCursor qt s = .ok tm s ∧
      AccountView.nextCursor tm s = .ok tv s ∧ AccountView.nextCursor tv s = .ok tt s ∧
      OwnerPin s qm qv qt ∧ OwnerPin s (if s.readU8 tm = ABI.nonDupMarker then tm else qm) tv
        (if s.readU8 tt = ABI.nonDupMarker then tt else qt) := by
  unfold RewardModule.handleInitReward at run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  replace run := skipChecks run
  svm_symexec run
  have qvO := initTokOwner hcheckInitializedTokAcc
  have tvO := initTokOwner hcheckInitializedTokAcc_1
  exact ⟨n, cfg, mktAdmin, percProg, dex, mkt, rewAuthPda, quoteMint, quoteVault, quoteTokProg,
    targetMint, targetEscrow, targetTokProg, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hcursor_9, hcursor_10,
    ⟨hreq_9.symm, hreq_9.trans qvO.symm⟩, hreq_11.symm, hreq_11.trans tvO.symm⟩

def rewardInitTargets (input : Ptr) : SolanaM (AccountView × AccountView × AccountView) := do
  let (_, cfg, _, _) ← parseIxOnly input
  let a1 ← AccountView.nextCursor cfg
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  let a5 ← AccountView.nextCursor a4
  let qm ← AccountView.nextCursor a5
  let qv ← AccountView.nextCursor qm
  let qt ← AccountView.nextCursor qv
  let tm ← AccountView.nextCursor qt
  let tv ← AccountView.nextCursor tm
  let tt ← AccountView.nextCursor tv
  let tmND ← rawLoadU8 tm
  let ttND ← rawLoadU8 tt
  pure (if tmND == ABI.nonDupMarker then tm else qm, tv, if ttND == ABI.nonDupMarker then tt else qt)

theorem reward_init_targets_ownerPin {input : Ptr} {s t : SvmState}
    (run : RewardModule.handleInitReward input s = .ok () t) :
    ∃ mint vault tok, rewardInitTargets input s = .ok (mint, vault, tok) s ∧ OwnerPin s mint vault tok := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, pin⟩ :=
    reward_init_ownerPin run
  refine ⟨_, _, _, ?_, pin⟩
  simp only [rewardInitTargets, bind_ok_iff, beq_iff_eq]
  exact ⟨_, _, hp, _, _, h0, _, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5,
    _, _, h6, _, _, h7, _, _, h8, _, _, h9, _, _, h10, s.readU8 _, s, rfl, s.readU8 _, s, rfl, rfl⟩

def rewardSettleTargets (cfg : AccountView) : SolanaM (AccountView × AccountView × AccountView) := do
  let ep ← AccountView.nextCursor cfg
  let au ← AccountView.nextCursor ep
  let tv ← AccountView.nextCursor au
  let tm ← AccountView.nextCursor tv
  let tt ← AccountView.nextCursor tm
  pure (tm, tv, tt)

/-- Provenance for settlement's no-CPI paths from a real initialization. -/
structure RewardTargetInitialization (cfg : AccountView) (entry s : SvmState) where
  input : Ptr
  before : SvmState
  after : SvmState
  mint : AccountView
  escrow : AccountView
  token : AccountView
  suppliedMint : AccountView
  suppliedEscrow : AccountView
  suppliedToken : AccountView
  initialized : RewardModule.handleInitReward input before = .ok () after
  parsed : rewardInitTargets input before = .ok (mint, escrow, token) before
  supplied : rewardSettleTargets cfg entry = .ok (suppliedMint, suppliedEscrow, suppliedToken) entry
  mintKey : accKey s suppliedMint = accKey before mint
  escrowKey : accKey s suppliedEscrow = accKey before escrow
  tokenKey : accKey s suppliedToken = accKey before token
  mintHeader : accOwner s suppliedMint = accOwner before mint
  escrowHeader : accOwner s suppliedEscrow = accOwner before escrow

/-- Settlement uses the initialized target owners (essential for zero-bid paths without token CPI). -/
theorem reward_settleEpoch_ownerPin {input : Ptr} {s t : SvmState} {n : UInt64}
    {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (run : RewardModule.handleSettleEpoch input s = .ok () t)
    (initialized : ∀ slot z, RewardModule.getSlot s = .ok slot z → RewardTargetInitialization cfg s z) :
    ∃ (ep auth vault mint tok : AccountView) (slot : UInt64) (z : SvmState),
      AccountView.nextCursor cfg s = .ok ep s ∧ AccountView.nextCursor ep s = .ok auth s ∧
      AccountView.nextCursor auth s = .ok vault s ∧ AccountView.nextCursor vault s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok tok s ∧ RewardModule.getSlot s = .ok slot z ∧
      accKey z mint = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetMint) ∧
      accKey z vault = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetEscrow) ∧
      accKey z tok = readPubkey z (cfg.dataPtr + RewardModule.RewOff.targetTokProg) ∧
      OwnerPin z mint vault tok := by
  unfold RewardModule.handleSettleEpoch RewardModule.checkRewardCfg RewardModule.checkEpochAcc at run
  simp only [bind_assoc] at run
  svm_symexec run
  cases parse.symm.trans hparse
  obtain ⟨slot, z, clock, run⟩ := (bind_ok_iff ..).mp run
  svm_symexec run
  refine ⟨epochAcc, rewAuthPda, targetEscrow, targetMint, targetTokProg, slot, z,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, clock, hreq_15, hreq_14, hreq_16, ?_⟩
  have h := initialized slot z clock
  obtain ⟨_, _, _, hp, pin⟩ := reward_init_targets_ownerPin h.initialized
  cases h.parsed.symm.trans hp
  have sup : rewardSettleTargets cfg s = .ok (targetMint, targetEscrow, targetTokProg) s := by
    simp only [rewardSettleTargets, bind_ok_iff]
    exact ⟨_, _, hcursor, _, _, hcursor_1, _, _, hcursor_2, _, _, hcursor_3, _, _, hcursor_4, rfl⟩
  cases h.supplied.symm.trans sup
  exact ⟨h.tokenKey.trans (pin.1.trans h.mintHeader.symm), h.mintHeader.trans (pin.2.trans h.escrowHeader.symm)⟩

end Percolator.Verify.AbstractTokenOwnerPinReward

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTokenOwnerPinReward."
