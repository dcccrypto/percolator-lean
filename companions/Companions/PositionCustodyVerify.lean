/-
  Companions.PositionCustodyVerify: handler-level N1 for PositionCustody v2 (council lean-custody-r1 finding 5).
  Over the compiled `SolanaM` handlers (the code that is lowered to the certified ELF), in the style of Toly's
  `Percolator/Verify/TypedCompanionSuite.lean:56-67` (`limitMatcher_place_requires_owner_signer`).
  Not part of the ELF (the entrypoint is `Companions.PositionCustody.entrypoint`).
-/
import Companions.PositionCustody
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto

namespace Companions.PositionCustody.Verify

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Companions.PositionCustody
open LeanSVM.Verify.DoStep LeanSVM.Verify.PeelFrameAuto

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (Companions.PositionCustody.requireNonDup a) := ⟨by unfold Companions.PositionCustody.requireNonDup; pure_auto⟩
instance (c : AccountView) (p : Ptr) : PureOp (checkRec c p) := ⟨by unfold checkRec; pure_auto⟩

/-- **Gate lemma (N1 at the gate)**: if `checkHolder` succeeds from state `s`, then IN `s`: the holder signed, the
    holder-token account's mint is `crec.nftMint`, its token owner is the holder's key, its amount is 1 and its state
    is Frozen (2), `percProg` is the record's Core, and `crec` passed `checkRec` (owned by this program, 144 B, magic). -/
theorem checkHolder_passes_gate {crec holder holderTok percProg custPda : AccountView} {progId : Ptr}
    {s t : SvmState}
    (h : checkHolder crec holder holderTok percProg custPda progId s = .ok () t) :
    s.readU8 (holder + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (AccountView.dataPtr holderTok) = readPubkey s (AccountView.dataPtr crec + RecOff.nftMint) ∧
    readPubkey s (AccountView.dataPtr holderTok + 32) = readPubkey s (AccountView.keyPtr holder) ∧
    s.readU64 (AccountView.dataPtr holderTok + 64) = 1 ∧
    s.readU8 (AccountView.dataPtr holderTok + 108) = TOK_FROZEN ∧
    (((s.readU64 (AccountView.ownerPtr holderTok + 0) = CPI.TOKEN_PROG_W0 ∧ s.readU64 (AccountView.ownerPtr holderTok + 8) = CPI.TOKEN_PROG_W1) ∧
      s.readU64 (AccountView.ownerPtr holderTok + 16) = CPI.TOKEN_PROG_W2) ∧ s.readU64 (AccountView.ownerPtr holderTok + 24) = CPI.TOKEN_PROG_W3) ∧
    s.readU64 (holderTok + ABI.accDataLenOffset) = 165 ∧
    readPubkey s (AccountView.keyPtr percProg) = readPubkey s (AccountView.dataPtr crec + RecOff.percProg) ∧
    checkRec crec progId s = .ok () s := by
  unfold checkHolder at h
  svm_peel_ext_all h
  rename_i _ _ _ _ _ w hrec hsig hspl hlen hgate hprog
  obtain ⟨hm, ho, ha, hs⟩ := (holderGate_iff _ _ _ _).mp hgate
  cases w
  exact ⟨hsig, of_decide_eq_true hm, of_decide_eq_true ho, ha, hs, hspl, hlen, hprog, hrec⟩

/-- The holder-authorisation facts N1 asks for, read in state `s`. -/
def HolderAuthorized (s : SvmState) (crec holder holderTok : AccountView) : Prop :=
  s.readU8 (holder + ABI.accIsSignerOffset) ≠ 0 ∧
  readPubkey s (AccountView.dataPtr holderTok) = readPubkey s (AccountView.dataPtr crec + RecOff.nftMint) ∧
  readPubkey s (AccountView.dataPtr holderTok + 32) = readPubkey s (AccountView.keyPtr holder) ∧
  s.readU64 (AccountView.dataPtr holderTok + 64) = 1 ∧
  s.readU8 (AccountView.dataPtr holderTok + 108) = TOK_FROZEN ∧
  -- v3 (council lean-custody-r2): the holder's token account is owned by the classic SPL Token program and is 165 B
  (((s.readU64 (AccountView.ownerPtr holderTok + 0) = CPI.TOKEN_PROG_W0 ∧ s.readU64 (AccountView.ownerPtr holderTok + 8) = CPI.TOKEN_PROG_W1) ∧
    s.readU64 (AccountView.ownerPtr holderTok + 16) = CPI.TOKEN_PROG_W2) ∧ s.readU64 (AccountView.ownerPtr holderTok + 24) = CPI.TOKEN_PROG_W3) ∧
  s.readU64 (holderTok + ABI.accDataLenOffset) = 165

/-- N1 for one handler: a successful run from `s` parsed the input as `(n, crec, ix, progId)`, accounts 1 and 2 are
    `holder` and `holderTok`, `crec` is a live record of this program, and `HolderAuthorized s crec holder holderTok`. -/
def N1 (handler : Ptr → SolanaM Unit) : Prop :=
  ∀ (input : Ptr) (s t : SvmState), handler input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ holder holderTok : AccountView,
      AccountView.nextCursor r.2.1 s = .ok holder s ∧ AccountView.nextCursor holder s = .ok holderTok s ∧
      HolderAuthorized s r.2.1 holder holderTok ∧ checkRec r.2.1 r.2.2.2 s = .ok () s

local macro "n1_proof" : tactic => `(tactic| (
  intro input s t h
  first | unfold handleWithdraw at h | unfold handleTrade at h | unfold handleTradeWithMatcher at h
        | unfold handleSetMatcher at h | unfold handleClose at h | unfold handleTransfer at h
  svm_peel_ext_all h
  obtain ⟨_, _, hch, _⟩ := (bind_ok_iff ..).mp h
  have g := checkHolder_passes_gate hch
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, _, g9⟩ := g
  refine ⟨_, ‹_›, _, _, ?_, ?_, ⟨g1, g2, g3, g4, g5, g6, g7⟩, g9⟩ <;> assumption))

/-- **THEOREM (handler-level N1)**: every successful Withdraw / Trade / TradeWithMatcher / SetMatcher / Close /
    Transfer was signed by the key that owns a FROZEN token account holding exactly 1 of the record's NFT mint. -/
theorem withdraw_requires_holder : N1 handleWithdraw := by n1_proof
theorem trade_requires_holder : N1 handleTrade := by n1_proof
theorem twm_requires_holder : N1 handleTradeWithMatcher := by n1_proof
theorem matcher_requires_holder : N1 handleSetMatcher := by n1_proof
theorem close_requires_holder : N1 handleClose := by n1_proof
theorem transfer_requires_holder : N1 handleTransfer := by n1_proof

instance (t : AccountView) : PureOp (CPI.checkTokenProg t) := ⟨by unfold CPI.checkTokenProg; pure_auto⟩
instance (a b c : AccountView) : PureOp (checkFreshNftTokAcct a b c) := ⟨by unfold checkFreshNftTokAcct; pure_auto⟩

instance (d : Ptr) (i : UInt64) : PureOp (legActive d i) := by unfold legActive; infer_instance
instance (d : Ptr) : PureOp (countActiveLegs d) := by unfold countActiveLegs; infer_instance
instance (a : AccountView) (ix : LeanSVM.ByteSlice) : PureOp (checkTransferGuard a ix) := by unfold checkTransferGuard; infer_instance

/-- **THEOREM (`transfer_clears_binding`, council lean-custody-r1 finding 1, strengthened for r2 finding 4)**:
    every successful Transfer (Op 7) ran, in this order and each from the state the previous one left,
    (1) the holder gate `checkHolder` on the record `crec` (so `percProg` is `crec.percProg` and `custPda` is
        `PDA["pcus", crec, crec.bump]`, both enforced inside `checkHolder`) and the checks that `pfl` is the record's portfolio,
        `nftMint` the record's mint, `destOwner` signed and is `destTok`'s token owner, and the buyer guard passed;
    (2) Core Op 22 CLEAR (`cpiClearMatcher`, no ctx account) on the record's own portfolio `pfl`, signed by `custPda` with the
        record's bump;
    (3) the thaw of the holder's NFT account;
    (4) the NFT move (`tokenTransferChecked`, holder signing) to `destTok`;
    (5) the freeze of `destTok`.
    The accounts are the instruction's accounts 1..9 in order (the `nextCursor` chain from the record). So the binding is
    cleared BEFORE the NFT moves, and no matcher binding made by a previous holder survives a change of holder. -/
theorem transfer_clears_binding : ∀ (input : Ptr) (s t : SvmState), handleTransfer input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ (holder holderTok percProg custPda pfl nftMint destTok tokProg destOwner : Ptr) (s1 s2 s3 s4 s5 : SvmState),
      AccountView.nextCursor r.2.1 s = .ok holder s ∧ AccountView.nextCursor holder s = .ok holderTok s ∧
      AccountView.nextCursor holderTok s = .ok percProg s ∧ AccountView.nextCursor percProg s = .ok custPda s ∧
      AccountView.nextCursor custPda s = .ok pfl s ∧ AccountView.nextCursor pfl s = .ok nftMint s ∧
      AccountView.nextCursor nftMint s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok destOwner s ∧
      checkHolder r.2.1 holder holderTok percProg custPda r.2.2.2 s = .ok () s1 ∧
      readPubkey s1 (AccountView.keyPtr pfl) = readPubkey s1 (AccountView.dataPtr r.2.1 + RecOff.portfolio) ∧
      readPubkey s1 (AccountView.keyPtr nftMint) = readPubkey s1 (AccountView.dataPtr r.2.1 + RecOff.nftMint) ∧
      s1.readU8 (destOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s1 (AccountView.dataPtr destTok + 32) = readPubkey s1 (AccountView.keyPtr destOwner) ∧
      checkTransferGuard pfl r.2.2.1 s1 = .ok () s1 ∧
      cpiClearMatcher percProg pfl custPda (AccountView.keyPtr r.2.1) (s1.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s1 = .ok () s2 ∧
      cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr r.2.1) (s1.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s2 = .ok () s3 ∧
      CPI.tokenTransferChecked tokProg holderTok nftMint destTok holder 1 0 s3 = .ok () s4 ∧
      cpiFreezeThaw tokProg destTok nftMint custPda 10 (AccountView.keyPtr r.2.1) (s1.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s4 = .ok () s5 := by
  intro input s t h
  unfold handleTransfer at h
  svm_peel_ext_all h
  rename_i rr holder r0 c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 c7 hc7 c8 hc8
  obtain ⟨_, s1, hch, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_ext_all h
  rename_i a4 a5 a6 a7 a8 kp km kt w1 hfresh hsig w0 hguard
  obtain ⟨_, s2, hclr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hthaw, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, hxfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, hfr, h⟩ := (bind_ok_iff ..).mp h
  exact ⟨rr, hp, holder, c1, c2, c3, c4, c5, c6, c7, c8, s1, s2, s3, s4, s5, r0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    hch, kp, km, hsig, ‹_›, hguard, hclr, hthaw, hxfer, hfr⟩

end Companions.PositionCustody.Verify
