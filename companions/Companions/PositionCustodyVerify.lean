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

instance (a : AccountView) : PureOp (requireLastInstruction a) := by unfold requireLastInstruction; infer_instance
instance (a : AccountView) : PureOp (requireMatcherCleared a) := by unfold requireMatcherCleared; infer_instance

/-- **Read-back lemma (v4, council lean-custody-r3 finding 4)**: if `requireMatcherCleared pfl` succeeds in state `s`, then in `s`
    the portfolio's 32-byte `matcherCtx` (Core `Percolator.PflOff.matcherCtx` = 112) reads as four zero words, and the state is unchanged. -/
theorem requireMatcherCleared_zero {pfl : AccountView} {s t : SvmState} (h : requireMatcherCleared pfl s = .ok () t) :
    s.readU64 (AccountView.dataPtr pfl + Percolator.PflOff.matcherCtx) = 0 ∧ s.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 8)) = 0 ∧
    s.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 16)) = 0 ∧ s.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 24)) = 0 ∧
    t = s := by
  unfold requireMatcherCleared at h
  obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨h0, h8⟩, h16⟩, h24⟩ := hc
  exact ⟨h0, h8, h16, h24, rfl⟩

/-- **THEOREM (`markWithin_iff`, council lean-custody-r6 #6)**: the v6/v7 mark bound is two-sided: `markWithin now committed bound`
    holds exactly when the mark moved by at most `bound` UP (`now <= committed + bound`) AND at most `bound` DOWN
    (`committed <= now + bound`), over `Nat` (no wrap-around). -/
theorem markWithin_iff (n c b : UInt64) :
    markWithin n c b = true ↔ (n.toNat ≤ c.toNat + b.toNat ∧ c.toNat ≤ n.toNat + b.toNat) := by
  unfold markWithin
  split
  · rename_i hge
    have hge' : c.toNat ≤ n.toNat := UInt64.le_iff_toNat_le.mp hge
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hge]
    omega
  · rename_i hge
    have hlt : n.toNat < c.toNat := Nat.lt_of_not_le (fun h' => hge (UInt64.le_iff_toNat_le.mpr h'))
    have hle : n ≤ c := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle]
    omega

/-- **THEOREM (`checkMarkBound_ok`)**: if the Op 7 per-leg mark check succeeds from `s`, then in `s` the market's markPrice is within
    the `maxMarkMove` word at `acc + 16` of the committed mark at `c + 9` (both directions by `markWithin_iff`), and it wrote nothing. -/
theorem checkMarkBound_ok {md c acc : Ptr} {s t : SvmState} (h : checkMarkBound md c acc s = .ok () t) :
    markWithin (s.readU64 (md + Percolator.MktOff.markPrice)) (s.readU64 (c + 9)) (s.readU64 (acc + 16)) = true ∧ t = s := by
  unfold checkMarkBound at h
  obtain ⟨a, s1, ha, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp ha
  obtain ⟨b, s2, hb, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hb
  obtain ⟨d, s3, hd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp hd
  exact (require_ok_iff ..).mp h

/-- **THEOREM (`checkMarkBound_refuses`)**: a mark outside the bound (either direction) never passes. -/
theorem checkMarkBound_refuses {md c acc : Ptr} {s : SvmState}
    (h : markWithin (s.readU64 (md + Percolator.MktOff.markPrice)) (s.readU64 (c + 9)) (s.readU64 (acc + 16)) = false) :
    ∀ t, checkMarkBound md c acc s ≠ .ok () t := by
  intro t ht
  have := (checkMarkBound_ok ht).1
  rw [h] at this; exact Bool.false_ne_true this

/-- **THEOREM (`checkLegValue_checks`, council lean-custody-r6 #6)**: every successful per-leg value check (`checkLegValue`, the
    body `checkSaleValue` runs per active leg: code read and rows find8:RS3-RS5, not a theorem here; it uses commitment `j = acc[0]`) ran from a
    state `s` in which: `j < n`, the market
    account is the leg's own market (key = `leg.market`) and is owned by `percProg`, its status equals the committed status byte,
    and its markPrice is within `maxMarkMove` (`acc + 16`) of the committed mark, in BOTH directions (`markWithin_iff`). -/
theorem checkLegValue_checks {lp cbase acc : Ptr} {percProg mkt : AccountView} {n : UInt64} {s t : SvmState}
    (h : checkLegValue lp percProg mkt cbase acc n s = .ok () t) :
    s.readU64 (acc + 0) < n ∧
    readPubkey s (AccountView.keyPtr mkt) = readPubkey s (lp + Percolator.LegOff.market) ∧
    readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr percProg) ∧
    s.readU8 (AccountView.dataPtr mkt + Percolator.MktOff.status) = s.readU8 (cbase + s.readU64 (acc + 0) * XFER_LEG_LEN + 8) ∧
    markWithin (s.readU64 (AccountView.dataPtr mkt + Percolator.MktOff.markPrice))
      (s.readU64 (cbase + s.readU64 (acc + 0) * XFER_LEG_LEN + 9)) (s.readU64 (acc + 16)) = true := by
  unfold checkLegValue at h
  svm_peel_ext_all h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption

/-- `isGift` reads the gift-mode fields of the Op 7 data and writes nothing. -/
theorem isGift_ok {ix : LeanSVM.ByteSlice} {s t : SvmState} {b : Bool} (h : isGift ix s = .ok b t) :
    b = giftMode ix.len (s.readU64 (ix.ptr + 1)) (s.readU64 (ix.ptr + 9)) (s.readU64 (ix.ptr + 17)) (s.readU64 (ix.ptr + 25))
        (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 49)) ∧ t = s := by
  unfold isGift at h
  obtain ⟨a1, s1, h1, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h1
  obtain ⟨a2, s2, h2, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h2
  obtain ⟨a3, s3, h3, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h3
  obtain ⟨a4, s4, h4, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h4
  obtain ⟨a5, s5, h5, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h5
  obtain ⟨a6, s6, h6, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff ..).mp h6
  obtain ⟨hb, ht⟩ := (pure_ok_iff ..).mp h
  exact ⟨hb, ht⟩

/-- **THEOREM (`checkSaleCommit_ok`, council lean-custody-r6 #4)**: every successful sale-commitment check was EITHER a gift
    (`giftMode`: 57 B data, zero snapshot, `maxValueDrop = maxMarkMove = 2^64-1`; nothing checked, nothing written) OR not a gift
    and passed the byte-exact snapshot (`checkSaleSnapshot`) and then the value commitment `checkSaleValue` from the state the
    snapshot check left. `checkSaleValue` is a black box here (council lean-custody-r7 #3): its per-leg body is proved by
    `checkLegValue_checks` / `checkMarkBound_ok`, for ONE leg. The loop over the legs and the summed K-drop cost bound are NOT a theorem;
    rows on a 2-leg position: find8:RS1-RS7, RS4d, RS6d (see the CLAIMS block in PositionCustody.lean). -/
theorem checkSaleCommit_ok {pfl percProg ixSysvar : AccountView} {ix : LeanSVM.ByteSlice} {n : UInt64} {s t : SvmState}
    (h : checkSaleCommit pfl percProg ixSysvar ix n s = .ok () t) :
    (giftMode ix.len (s.readU64 (ix.ptr + 1)) (s.readU64 (ix.ptr + 9)) (s.readU64 (ix.ptr + 17)) (s.readU64 (ix.ptr + 25))
        (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 49)) = true ∧ t = s) ∨
    (giftMode ix.len (s.readU64 (ix.ptr + 1)) (s.readU64 (ix.ptr + 9)) (s.readU64 (ix.ptr + 17)) (s.readU64 (ix.ptr + 25))
        (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 49)) = false ∧
     ∃ (s3 : SvmState) (firstMkt : AccountView), checkSaleSnapshot pfl (ix.ptr + 1) s = .ok () s3 ∧
      (n > 0 → AccountView.nextCursor ixSysvar s3 = .ok firstMkt s3) ∧
      checkSaleValue pfl percProg firstMkt ix n s3 = .ok () t) := by
  unfold checkSaleCommit at h
  obtain ⟨g, s1, hg, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hgv, hs1⟩ := isGift_ok hg
  rw [hs1, hgv] at h
  cases hgm : giftMode ix.len (s.readU64 (ix.ptr + 1)) (s.readU64 (ix.ptr + 9)) (s.readU64 (ix.ptr + 17)) (s.readU64 (ix.ptr + 25))
        (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 49))
  · rw [hgm] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s3, hsnap, h⟩ := (bind_ok_iff ..).mp h
    split at h
    · rename_i hpos
      obtain ⟨fm, s3x, hn, h⟩ := (bind_ok_iff ..).mp h
      have hs3x : s3x = s3 := ((nextCursor_ok_iff _ _ _ _).mp hn).1
      rw [hs3x] at h hn
      exact Or.inr ⟨rfl, s3, fm, hsnap, fun _ => hn, h⟩
    · rename_i hneg
      obtain ⟨fm, s3x, hpu, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hfm, hs3x⟩ := (pure_ok_iff _ _ _ _).mp hpu
      rw [hfm, hs3x] at h
      exact Or.inr ⟨rfl, s3, ixSysvar, hsnap, fun hp => absurd hp hneg, h⟩
  · rw [hgm] at h
    simp only [↓reduceIte] at h
    obtain ⟨hu, ht⟩ := (pure_ok_iff ..).mp h
    exact Or.inl ⟨rfl, ht⟩

set_option maxHeartbeats 2000000 in
/-- **THEOREM (`transfer_clears_binding`, council lean-custody-r1 finding 1; ordered for r2 finding 4; v4 for r3 findings 1, 2, 4;
    v5 for r4 findings 1, 2; v6 for r5: each leg's mark and `maxMarkMove`, inside `checkSaleValue`; v7 for r6: gift mode, `checkSaleCommit`)**: every successful Transfer (Op 7) ran, in this order and each from the state the previous one left,
    (1) the holder gate `checkHolder` on the record `crec` (so `percProg` is `crec.percProg` and `custPda` is
        `PDA["pcus", crec, crec.bump]`, both enforced inside `checkHolder`) and the checks that `pfl` is the record's portfolio,
        `nftMint` the record's mint, `destOwner` signed and is `destTok`'s token owner, the data length is a v5 commitment
        (`xferLenOk`: 57 + 17n, n <= 8), and Op 7 is the last top-level instruction (`requireLastInstruction` on account 10);
    (2) (v5) `requireTopLevelSelf`: the running top-level instruction is this program with exactly this instruction's data,
        i.e. Op 7 was not CPI'd by a wrapper;
    (3) the deadline check, then (4) the sale commitment `checkSaleCommit` over `n = (len - 57) / 17` leg commitments, which by
        `checkSaleCommit_ok` is EITHER a gift (v7: zero snapshot and both bounds 2^64-1, the receiver accepts any state) OR the
        byte-exact snapshot (`checkSaleSnapshot`: sha256 of the portfolio key and its 976 bytes equals the committed snapshot)
        followed by the value commitment `checkSaleValue` from account 11 (the one after the Instructions sysvar, when n > 0),
        which this theorem treats as a black box. Its mark bound is proved PER LEG only (`checkLegValue_checks`,
        `checkMarkBound_ok`, two-sided by `markWithin_iff`); the loop over the legs and the summed K-drop cost bound are
        shown by rows find8:RS1-RS7, RS4d, RS6d on a 2-leg position, not by a theorem (council lean-custody-r7 #3, r8 #1);
    (5) Core Op 22 CLEAR (`cpiClearMatcher`, no ctx account) on the record's own portfolio `pfl`, signed by `custPda` with the
        record's bump, and its EFFECT read back: in the state the CPI left, the portfolio's 32-byte `matcherCtx` is zero;
    (6) the thaw of the holder's NFT account; (7) the NFT move (`tokenTransferChecked`, holder signing) to `destTok`;
    (8) the freeze of `destTok`; and the handler's final state `t` is exactly the freeze's state plus the event log.
    The accounts are the instruction's accounts 1..10 in order (the `nextCursor` chain from the record). So every check runs
    BEFORE anything moves, the binding is cleared (and observed cleared) before the NFT moves, and no matcher binding made by a
    previous holder survives a change of holder. What this does NOT prove: Core's or SPL's internal behaviour (each CPI is the
    model's success of that call), the sha256 syscall's semantics (the model's success of the compare), and the Instructions
    sysvar contents (written by the runtime). -/
theorem transfer_clears_binding : ∀ (input : Ptr) (s t : SvmState), handleTransfer input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ (holder holderTok percProg custPda pfl nftMint destTok tokProg destOwner ixSysvar : Ptr)
      (s1 s1' s2 s3' s4 s5 s6 s7 : SvmState),
      AccountView.nextCursor r.2.1 s = .ok holder s ∧ AccountView.nextCursor holder s = .ok holderTok s ∧
      AccountView.nextCursor holderTok s = .ok percProg s ∧ AccountView.nextCursor percProg s = .ok custPda s ∧
      AccountView.nextCursor custPda s = .ok pfl s ∧ AccountView.nextCursor pfl s = .ok nftMint s ∧
      AccountView.nextCursor nftMint s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok destOwner s ∧ AccountView.nextCursor destOwner s = .ok ixSysvar s ∧
      checkHolder r.2.1 holder holderTok percProg custPda r.2.2.2 s = .ok () s1 ∧
      readPubkey s1 (AccountView.keyPtr pfl) = readPubkey s1 (AccountView.dataPtr r.2.1 + RecOff.portfolio) ∧
      readPubkey s1 (AccountView.keyPtr nftMint) = readPubkey s1 (AccountView.dataPtr r.2.1 + RecOff.nftMint) ∧
      s1.readU8 (destOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s1 (AccountView.dataPtr destTok + 32) = readPubkey s1 (AccountView.keyPtr destOwner) ∧
      xferLenOk r.2.2.1.len = true ∧
      requireLastInstruction ixSysvar s1 = .ok () s1 ∧
      requireTopLevelSelf ixSysvar r.2.2.2 r.2.2.1 s1 = .ok () s1' ∧
      requireBeforeDeadline r.2.2.1 s1' = .ok () s2 ∧
      checkSaleCommit pfl percProg ixSysvar r.2.2.1 ((r.2.2.1.len - XFER_BASE_LEN) / XFER_LEG_LEN) s2 = .ok () s3' ∧
      cpiClearMatcher percProg pfl custPda (AccountView.keyPtr r.2.1) (s3'.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s3' = .ok () s4 ∧
      s4.readU64 (AccountView.dataPtr pfl + Percolator.PflOff.matcherCtx) = 0 ∧
      s4.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 8)) = 0 ∧
      s4.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 16)) = 0 ∧
      s4.readU64 (AccountView.dataPtr pfl + (Percolator.PflOff.matcherCtx + 24)) = 0 ∧
      cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr r.2.1) (s3'.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s4 = .ok () s5 ∧
      CPI.tokenTransferChecked tokProg holderTok nftMint destTok holder 1 0 s5 = .ok () s6 ∧
      cpiFreezeThaw tokProg destTok nftMint custPda 10 (AccountView.keyPtr r.2.1) (s3'.readU8 (AccountView.dataPtr r.2.1 + RecOff.bump)) s6 = .ok () s7 ∧
      log64 EVT_TRANSFER 0 0 0 0 s7 = .ok () t := by
  intro input s t h
  unfold handleTransfer at h
  svm_peel_ext_all h
  rename_i rr holder r0 c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 c7 hc7 c8 hc8 c9 hc9
  obtain ⟨_, s1, hch, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_ext_all h
  rename_i n1 n2 n3 n4 n5 n6 kp km kt w1 hfresh hsig hown hlen w0 hlast
  obtain ⟨_, s1', htop, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hdl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3', hcom, h⟩ := (bind_ok_iff ..).mp h
  cases w0
  obtain ⟨bump, s3'', hb, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hbv, hs3⟩ := (loadU8_ok_iff _ _ _ _ _).mp hb
  rw [hs3, hbv] at h
  obtain ⟨_, s4, hclr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4', hmc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨z0, z8, z16, z24, hs4⟩ := requireMatcherCleared_zero hmc
  rw [hs4] at h
  obtain ⟨_, s5, hthaw, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s6, hxfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s7, hfr, h⟩ := (bind_ok_iff ..).mp h
  exact ⟨rr, hp, holder, c1, c2, c3, c4, c5, c6, c7, c8, c9, s1, s1', s2, s3', s4, s5, s6, s7, r0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
    hch, kp, km, hsig, hown, hlen, hlast, htop, hdl, hcom, hclr, z0, z8, z16, z24, hthaw, hxfer, hfr, h⟩

end Companions.PositionCustody.Verify
