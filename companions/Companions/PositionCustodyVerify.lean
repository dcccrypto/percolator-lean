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
    readPubkey s (AccountView.keyPtr percProg) = readPubkey s (AccountView.dataPtr crec + RecOff.percProg) ∧
    checkRec crec progId s = .ok () s := by
  unfold checkHolder at h
  svm_peel_ext_all h
  rename_i _ _ _ _ _ w hrec hsig _ _ hgate hprog
  obtain ⟨hm, ho, ha, hs⟩ := (holderGate_iff _ _ _ _).mp hgate
  cases w
  exact ⟨hsig, of_decide_eq_true hm, of_decide_eq_true ho, ha, hs, hprog, hrec⟩

/-- The holder-authorisation facts N1 asks for, read in state `s`. -/
def HolderAuthorized (s : SvmState) (crec holder holderTok : AccountView) : Prop :=
  s.readU8 (holder + ABI.accIsSignerOffset) ≠ 0 ∧
  readPubkey s (AccountView.dataPtr holderTok) = readPubkey s (AccountView.dataPtr crec + RecOff.nftMint) ∧
  readPubkey s (AccountView.dataPtr holderTok + 32) = readPubkey s (AccountView.keyPtr holder) ∧
  s.readU64 (AccountView.dataPtr holderTok + 64) = 1 ∧
  s.readU8 (AccountView.dataPtr holderTok + 108) = TOK_FROZEN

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
  refine ⟨_, ‹_›, _, _, ?_, ?_, ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩, g.2.2.2.2.2.2⟩ <;> assumption))

/-- **THEOREM (handler-level N1)**: every successful Withdraw / Trade / TradeWithMatcher / SetMatcher / Close /
    Transfer was signed by the key that owns a FROZEN token account holding exactly 1 of the record's NFT mint. -/
theorem withdraw_requires_holder : N1 handleWithdraw := by n1_proof
theorem trade_requires_holder : N1 handleTrade := by n1_proof
theorem twm_requires_holder : N1 handleTradeWithMatcher := by n1_proof
theorem setMatcher_requires_holder : N1 handleSetMatcher := by n1_proof
theorem close_requires_holder : N1 handleClose := by n1_proof
theorem transfer_requires_holder : N1 handleTransfer := by n1_proof

instance (t : AccountView) : PureOp (CPI.checkTokenProg t) := ⟨by unfold CPI.checkTokenProg; pure_auto⟩
instance (a b c : AccountView) : PureOp (checkFreshNftTokAcct a b c) := ⟨by unfold checkFreshNftTokAcct; pure_auto⟩

/-- **THEOREM (`transfer_clears_binding`, finding 1)**: every successful Transfer (Op 7) invoked Core Op 22 *clear*
    (`cpiClearMatcher`, no ctx account) on the record's own portfolio, before the NFT moved. So no matcher binding made
    by a previous holder survives a change of holder. -/
theorem transfer_clears_binding : ∀ (input : Ptr) (s t : SvmState), handleTransfer input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ (percProg pfl custPda : AccountView) (bump : UInt8) (s1 s2 : SvmState),
      readPubkey s1 (AccountView.keyPtr pfl) = readPubkey s1 (AccountView.dataPtr r.2.1 + RecOff.portfolio) ∧
      cpiClearMatcher percProg pfl custPda (AccountView.keyPtr r.2.1) bump s1 = .ok () s2 := by
  intro input s t h
  unfold handleTransfer at h
  svm_peel_ext_all h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_ext_all h
  obtain ⟨_, _, hclr, _⟩ := (bind_ok_iff ..).mp h
  exact ⟨_, ‹_›, _, _, _, _, _, _, ‹_›, hclr⟩

end Companions.PositionCustody.Verify
