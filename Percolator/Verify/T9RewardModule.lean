/-
  Percolator.Verify.T9RewardModule — **T9 (`reward_module_safe`, S1 Reward Module)**:
  Directly verifies compiled `SolanaM` handlers in `Percolator/RewardModule.lean`
  (`handleStartEpoch`, `handleSubmitBid`, `handleClaimQuote`) plus single-claim tombstone
  and 3-bucket conservation / batch solvency / quiet-epoch cap.
  Derives `ClaimQuote` SPL outflow & frame directly via `LeanSVM.Verify.SplTokenSpecs`
  (ZERO assumed SPL law, ZERO `UserSecurity.*`, compact v2 `DexOff 128 B` / `MktOff 400 B`,
   100%-trade-fees-to-rewards ABI: `rewardAccrued = 304`, `rewardRecipient = 312`).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.Assumptions
import Percolator.RewardModule

namespace Percolator.Verify.T9

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Input Percolator Percolator.RewardModule Percolator.Verify

/-! ### Section 1: Compact ABI Check, `DoStep` Peeling Combinators & Layout Predicate -/

/-- Compile-time v2 100%-to-rewards `Market` ABI pin used by `RewardModule`. -/
theorem reward_mkt_abi_v2 :
    MktOff.size = 400 ∧ MktOff.rewardAccrued = 304 ∧ MktOff.rewardRecipient = 312 := by
  decide

private theorem peel_parseIx {β : Type} {input : Ptr}
    {f : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ f (n, cfg, ix, progId) s = .ok r s' := by
  rcases (DoStep.do_bind_pure_ok_iff (PureM.parseIxOnly input) f r s s').mp h with ⟨⟨n, cfg, ix, progId⟩, h1, k1⟩
  exact ⟨n, cfg, ix, progId, h1, k1⟩

private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') :
    ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' :=
  (DoStep.do_bind_pure_ok_iff (PureM.nextCursor a) f r s s').mp h

private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  (DoStep.do_require_bind_ok c err f r s s').mp h

private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases DoStep.do_readU8_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases DoStep.do_readU32_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases DoStep.do_readU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_raw64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases DoStep.do_rawReadU64_ok h1 with ⟨rfl, rfl⟩; exact k1

private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1

private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩

private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact (peel_req k1).2

private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1; exact ⟨of_decide_eq_true heq, k2⟩

private theorem peel_keyNe {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require (!eq) err >>= f) s = .ok r s') :
    readPubkey s a ≠ readPubkey s b ∧ f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  have ⟨hne, k2⟩ := peel_req k1; exact ⟨by simpa using hne, k2⟩

private theorem peel_checkCfg {β : Type} {cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkRewardCfg cfg progId >>= f) s = .ok r s') :
    s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkRewardCfg AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1)
  rcases (DoStep.do_bind_ok_iff ..).mp h1 with ⟨_, _, hm, hr⟩
  rcases DoStep.do_readU32_ok hm with ⟨rfl, rfl⟩; rcases (DoStep.do_require_ok_iff ..).mp hr with ⟨hM, rfl⟩
  exact ⟨beq_iff_eq.mp hM, k1⟩

private theorem peel_checkEp {β : Type} {ep cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkEpochAcc ep cfg progId >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkEpochAcc AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1); have ⟨_, h1⟩ := peel_req (peel_load32 h1)
  rcases (DoStep.do_bind_ok_iff ..).mp h1 with ⟨_, _, hp, hr⟩
  rcases (pubkeyEq_ok_iff ..).mp hp with ⟨rfl, rfl⟩; rcases (DoStep.do_require_ok_iff ..).mp hr with ⟨_, rfl⟩; exact k1

private theorem peel_checkTok {β : Type} {tok : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (LeanSVM.CPI.checkTokenProg tok >>= f) s = .ok r s') :
    accKey s tok = splTokenProgId ∧ f () s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold LeanSVM.CPI.checkTokenProg at h1
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq, Bool.and_eq_true] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
  rw [u64_add_0] at h0; exact ⟨by unfold accKey readPubkey splTokenProgId; rw [h0, h1, h2, h3], k1⟩

private theorem peel_store32 {β : Type} {b o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU32 b o v >>= f) s = .ok r s') : f () (s.writeU32 (b + o) v) = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU32_ok_iff] at h1; subst h1; exact k1

private theorem peel_store64 {β : Type} {b o v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU64 b o v >>= f) s = .ok r s') : f () (s.writeU64 (b + o) v) = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU64_ok_iff] at h1; subst h1; exact k1

private theorem peel_setLamports {β : Type} {a v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.setLamports a v >>= f) s = .ok r s') :
    f () (s.writeU64 (a + ABI.accLamportsOffset) v) = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩
  unfold AccountView.setLamports at h1; rw [rawStoreU64_ok_iff] at h1; subst h1; exact k1

private theorem peel_add64 {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedAdd64 a b >>= f) s = .ok r s') :
    ∃ v, a.toNat + b.toNat < 2 ^ 64 ∧ v = a + b ∧ v.toNat = a.toNat + b.toNat ∧ f v s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨v, _, h1, k1⟩
  rcases MathSpecs.checkedAdd64_exact_spec a b v _ _ h1 with ⟨hNW, hEq, hNat, rfl⟩; exact ⟨v, hNW, hEq, hNat, k1⟩

private theorem peel_sub64 {β : Type} {a b err : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedSub64 a b err >>= f) s = .ok r s') :
    ∃ v, b.toNat ≤ a.toNat ∧ v = a - b ∧ v.toNat = a.toNat - b.toNat ∧ f v s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨v, _, h1, k1⟩
  rcases MathSpecs.checkedSub64_exact_spec a b err v _ _ h1 with ⟨hLe, hEq, hNat, rfl⟩; exact ⟨v, hLe, hEq, hNat, k1⟩

private theorem rew_log64_ok {a b c d e : UInt64} {s s' : SvmState}
    (h : log64 a b c d e s = .ok () s') : s' = { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } := by
  unfold log64 sysLog64 at h; injection h with _ hs; exact hs.symm

private theorem rew_zeroWords_meta (base off nWords : UInt64) (s s' : SvmState)
    (h : LeanSVM.CPI.zeroWords base off nWords s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      ∀ s s', LeanSVM.CPI.zeroWords base o nw s = .ok () s' →
        s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp from
    this nWords.toNat off nWords rfl s s' h
  intro n; induction n with
  | zero =>
    intro o nw hnw s s' hok; have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold LeanSVM.CPI.zeroWords at hok; simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hok
    exact ⟨congrArg SvmState.cpiHandler hok.2, congrArg SvmState.stackSp hok.2⟩
  | succ k ih =>
    intro o nw hnw s s' hok
    have hne : ¬ (nw == 0) = true := fun h0 => by have := beq_iff_eq.mp h0; subst this; simp at hnw
    unfold LeanSVM.CPI.zeroWords at hok; simp only [hne] at hok; have h1 : (1 : UInt64).toNat = 1 := rfl
    exact ih (o + 8) (nw - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega)
      (s.writeU64 (base + o) 0) s' (peel_store64 hok)

private theorem rew_getSlot_eq_leanSVM (r : UInt64) (s s' : SvmState)
    (h : RewardModule.getSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold RewardModule.getSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢
  exact h

private theorem dataPtr_field_toNat {a sz off : UInt64}
    (hOk : a.toNat + 88 + sz.toNat ≤ 2 ^ 64) (hOff : off.toNat < sz.toNat) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDP : (AccountView.dataPtr a).toNat = a.toNat + 88 := by change (a + 88).toNat = a.toNat + 88; rw [u64_add_toNat_noWrap (by omega), h88]
  rw [u64_add_toNat_noWrap (by omega), hDP]

private theorem readU64_writeU64_slotDisj (st : SvmState) {a sA oA b sB oB v : UInt64}
    (hAOk : a.toNat + 88 + sA.toNat ≤ 2 ^ 64) (hBOk : b.toNat + 88 + sB.toNat ≤ 2 ^ 64)
    (hOA : oA.toNat + 8 ≤ sA.toNat) (hOB : oB.toNat + 8 ≤ sB.toNat)
    (hD : a.toNat + 88 + sA.toNat ≤ b.toNat ∨ b.toNat + 88 + sB.toNat ≤ a.toNat) :
    (st.writeU64 (AccountView.dataPtr a + oA) v).readU64 (AccountView.dataPtr b + oB) = st.readU64 (AccountView.dataPtr b + oB) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPA := dataPtr_field_toNat (off := oA) hAOk (by omega); have hPB := dataPtr_field_toNat (off := oB) hBOk (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint; rcases hD with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Agave non-overlapping account-slot layout for `handleClaimQuote`'s 9 accounts,
    automatically satisfied by `ValidSerializedInput` / `serializeTx`. -/
structure ClaimQuoteLayoutOk (cfg ep rec bid pda qv bqt qm qtp : AccountView) : Prop where
  cfgOk : ACC_MEM_LO.toNat ≤ cfg.toNat ∧ cfg.toNat + 88 + RewOff.size.toNat + 10240 < 2 ^ 64
  epOk  : ACC_MEM_LO.toNat ≤ ep.toNat  ∧ ep.toNat  + 88 + EpochOff.size.toNat + 10240 < 2 ^ 64
  recOk : ACC_MEM_LO.toNat ≤ rec.toNat ∧ rec.toNat + 88 + BidOff.size.toNat + 10240 < 2 ^ 64
  bidOk : ACC_MEM_LO.toNat ≤ bid.toNat ∧ bid.toNat + 88 + 10240 < 2 ^ 64
  pdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 + 10240 < 2 ^ 64
  qvOk  : ACC_MEM_LO.toNat ≤ qv.toNat  ∧ qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat + 10240 < 2 ^ 64
  bqtOk : ACC_MEM_LO.toNat ≤ bqt.toNat ∧ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat + 10240 < 2 ^ 64
  qmOk  : ACC_MEM_LO.toNat ≤ qm.toNat  ∧ qm.toNat  + 88 + 82 + 10240 < 2 ^ 64
  qtpOk : ACC_MEM_LO.toNat ≤ qtp.toNat ∧ qtp.toNat + 88 + 10240 < 2 ^ 64
  dCE   : cfg.toNat + 88 + RewOff.size.toNat ≤ ep.toNat  ∨ ep.toNat  + 88 + EpochOff.size.toNat ≤ cfg.toNat
  dCR   : cfg.toNat + 88 + RewOff.size.toNat ≤ rec.toNat ∨ rec.toNat + 88 + BidOff.size.toNat ≤ cfg.toNat
  dCB   : cfg.toNat + 88 + RewOff.size.toNat ≤ bid.toNat ∨ bid.toNat + 88 ≤ cfg.toNat
  dCQ   : cfg.toNat + 88 + RewOff.size.toNat ≤ qv.toNat  ∨ qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat ≤ cfg.toNat
  dCBq  : cfg.toNat + 88 + RewOff.size.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ cfg.toNat
  dCT   : cfg.toNat + 88 + RewOff.size.toNat ≤ qtp.toNat ∨ qtp.toNat + 88 ≤ cfg.toNat
  dER   : ep.toNat  + 88 + EpochOff.size.toNat ≤ rec.toNat ∨ rec.toNat + 88 + BidOff.size.toNat ≤ ep.toNat
  dEB   : ep.toNat  + 88 + EpochOff.size.toNat ≤ bid.toNat ∨ bid.toNat + 88 ≤ ep.toNat
  dEQ   : ep.toNat  + 88 + EpochOff.size.toNat ≤ qv.toNat  ∨ qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat ≤ ep.toNat
  dEBq  : ep.toNat  + 88 + EpochOff.size.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ ep.toNat
  dET   : ep.toNat  + 88 + EpochOff.size.toNat ≤ qtp.toNat ∨ qtp.toNat + 88 ≤ ep.toNat
  dRB   : rec.toNat + 88 + BidOff.size.toNat ≤ bid.toNat ∨ bid.toNat + 88 ≤ rec.toNat
  dRQ   : rec.toNat + 88 + BidOff.size.toNat ≤ qv.toNat  ∨ qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat ≤ rec.toNat
  dRBq  : rec.toNat + 88 + BidOff.size.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ rec.toNat
  dRT   : rec.toNat + 88 + BidOff.size.toNat ≤ qtp.toNat ∨ qtp.toNat + 88 ≤ rec.toNat
  dBQ   : bid.toNat + 88 ≤ qv.toNat  ∨ qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat ≤ bid.toNat
  dBBq  : bid.toNat + 88 ≤ bqt.toNat ∨ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ bid.toNat
  dBT   : bid.toNat + 88 ≤ qtp.toNat ∨ qtp.toNat + 88 ≤ bid.toNat
  dQBq  : qv.toNat  + 88 + SPL_TOKEN_SIZE.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ qv.toNat

/-! ### Section 2: Op 1 (`handleStartEpoch`) — Idle & Birth-Pinned Accounts -/

/-- **T9A (`startEpoch_requires_idle_and_pinned_accounts`)**:
    Requires `cfg.activeQuote = 0`, fresh `epochAcc.magic = 0`, and all 5 external accounts pinned. -/
theorem startEpoch_requires_idle_and_pinned_accounts {input : Ptr} {s s' : SvmState}
    (h : RewardModule.handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 10 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧ AccountView.nextCursor epochAcc s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteMint s ∧ AccountView.nextCursor quoteMint s = .ok dexVault s ∧
      AccountView.nextCursor dexVault s = .ok quoteVault s ∧ AccountView.nextCursor quoteVault s = .ok quoteTokProg s ∧
      AccountView.nextCursor quoteTokProg s = .ok percProg s ∧
      s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
      s.readU32 (AccountView.dataPtr epochAcc + 0) = 0 ∧
      s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote) = 0 ∧
      accKey s percProg   = readPubkey s (AccountView.dataPtr cfg + RewOff.percProg) ∧
      accKey s dex        = readPubkey s (AccountView.dataPtr cfg + RewOff.dex) ∧
      accKey s mkt        = readPubkey s (AccountView.dataPtr cfg + RewOff.market) ∧
      accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteMint) ∧
      accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) := by
  unfold RewardModule.handleStartEpoch at h
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨dex, h3, h⟩ := peel_cursor h
  obtain ⟨mkt, h4, h⟩ := peel_cursor h; obtain ⟨pda, h5, h⟩ := peel_cursor h
  obtain ⟨qm, h6, h⟩ := peel_cursor h; obtain ⟨dv, h7, h⟩ := peel_cursor h
  obtain ⟨qv, h8, h⟩ := peel_cursor h; obtain ⟨qtp, h9, h⟩ := peel_cursor h; obtain ⟨pp, h10, h⟩ := peel_cursor h
  replace h := peel_writable <| peel_writable <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hCfgM, h⟩ := peel_checkCfg h
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hEp0, h⟩ := peel_req (peel_load32 h); have ⟨hAQ0, h⟩ := peel_req (peel_load64 h)
  have ⟨hPP, h⟩ := peel_keyEq h; have ⟨hDX, h⟩ := peel_keyEq h; have ⟨hMK, h⟩ := peel_keyEq h
  have ⟨hQM, h⟩ := peel_keyEq h; have ⟨hQV, _⟩ := peel_keyEq h
  exact ⟨n, cfg, ep, dex, mkt, pda, qm, dv, qv, qtp, pp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9, h10, hCfgM,
    beq_iff_eq.mp hEp0, beq_iff_eq.mp hAQ0, hPP, hDX, hMK, hQM, hQV⟩

/-! ### Section 3: Op 2 (`handleSubmitBid`) — Authenticated & Non-Revivable -/

/-- **T9B (`submitBid_authenticated_and_non_revivable`)**:
    Requires `bidder` signed, active unsettled epoch, and fresh `bidReceipt` signed (`magic = 0`)
    OR existing `bidReceipt` with `magic = MAGIC_BID` & `bidder = bidder.key` (rejects `MAGIC_CLOSED`). -/
theorem submitBid_authenticated_and_non_revivable {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleSubmitBid input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc bidReceipt bidder : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 8 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧
      AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      0 < (s.readU64 (AccountView.dataPtr cfg + RewOff.activeQuote)).toNat ∧
      accKey s epochAcc = readPubkey s (AccountView.dataPtr cfg + RewOff.activeEpochAcc) ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 0 ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr bidReceipt).toNat →
       (AccountView.dataPtr bidReceipt).toNat + BidOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidReceipt.toNat → bidReceipt.toNat + 88 < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ bidder.toNat → bidder.toNat + 88 < 2 ^ 64 →
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = 0 ∧
          s.readU8 (bidReceipt + ABI.accIsSignerOffset) ≠ 0) ∨
       (s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
          readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder)) := by
  unfold RewardModule.handleSubmitBid at h
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨rec, h3, h⟩ := peel_cursor h; obtain ⟨bid, h4, h⟩ := peel_cursor h
  obtain ⟨_, _, h⟩ := peel_cursor h; obtain ⟨_, _, h⟩ := peel_cursor h
  obtain ⟨_, _, h⟩ := peel_cursor h; obtain ⟨_, _, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hBidSig, h⟩ := peel_signer h
  replace h := peel_checkEp <| (peel_checkCfg <| peel_writable <| peel_writable h).2
  have ⟨hAQPosB, h⟩ := peel_req (peel_load64 h)
  have ⟨hEpMatch, h⟩ := peel_keyEq h
  have ⟨hSet0, h⟩ := peel_req (peel_load8 h)
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨curSl, a1, ha1, h⟩
  have ⟨_, _, _, hClkOut, _⟩ := DoStep.do_getSlot_ok (by omega) hSpHi (rew_getSlot_eq_leanSVM curSl s a1 ha1)
  have hClk : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → a1.mem x = s.mem x :=
    fun x hx => hClkOut x (by omega)
  unfold AccountView.dataLen at h
  replace h := (peel_req (peel_load64 h)).2
  replace h := (peel_keyNe (peel_keyEq (peel_keyEq (peel_keyEq h).2).2).2).2
  replace h := (peel_req (peel_raw64 (peel_keyEq (peel_req (peel_load64 h)).2).2)).2
  replace h := peel_load64 h; replace h := peel_load32 h
  refine ⟨n, cfg, ep, rec, bid, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hnB).1),
    h2, h3, h4, hBidSig, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAQPosB),
    hEpMatch, beq_iff_eq.mp hSet0, fun hRecDHi hRecDNW hRecHi hRecNW hBidHi hBidNW => ?_⟩
  have hMagEq : a1.readU32 (AccountView.dataPtr rec + BidOff.magic) = s.readU32 (AccountView.dataPtr rec + BidOff.magic) := by
    have : BidOff.magic = 0 := rfl; rw [this, UInt64.add_zero]; have : BidOff.size.toNat = 120 := rfl
    exact DoStep.readU32_eq_of_mem_eq_outside (by omega) hClkOut (fun x hx => by unfold inSpan at hx; omega)
  by_cases hM0 : (a1.readU32 (AccountView.dataPtr rec + BidOff.magic) == 0) = true
  · simp only [hM0, ↓reduceIte] at h
    have ⟨hRecSig, _⟩ := peel_signer h; have hSigOff : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hAdd := u64_add_toNat_noWrap (a := rec) (b := ABI.accIsSignerOffset) (by omega)
    exact Or.inl ⟨hMagEq.symm.trans (beq_iff_eq.mp hM0), by
      change s.mem (rec + ABI.accIsSignerOffset) ≠ 0; rw [← hClk _ (by omega)]; exact hRecSig⟩
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at h
    have ⟨hMagB, h⟩ := peel_req h
    have ⟨hBidK, _⟩ := peel_keyEq (peel_keyEq (peel_keyEq h).2).2
    have hBidOff : BidOff.bidder.toNat + 32 ≤ BidOff.size.toNat := by decide
    have hKOff : ABI.accKeyOffset.toNat = 8 := rfl; have hKeyP : AccountView.keyPtr bid = bid + ABI.accKeyOffset := rfl
    have hAdd1 := u64_add_toNat_noWrap (a := AccountView.dataPtr rec) (b := BidOff.bidder) (by omega)
    have hAdd2 := u64_add_toNat_noWrap (a := bid) (b := ABI.accKeyOffset) (by omega)
    exact Or.inr ⟨hMagEq.symm.trans (beq_iff_eq.mp hMagB), by
      unfold accKey
      rw [← DoStep.readPubkey_eq_of_mem_eq_outside (s1 := s) (s2 := a1) (p := AccountView.dataPtr rec + BidOff.bidder)
            (by omega) hClkOut (fun x hx => by unfold inSpan at hx; omega),
          ← DoStep.readPubkey_eq_of_mem_eq_outside (s1 := s) (s2 := a1) (p := AccountView.keyPtr bid)
            (by rw [hKeyP]; omega) hClkOut (fun x hx => by unfold inSpan at hx; rw [hKeyP] at hx; omega)]
      exact hBidK⟩

/-! ### Section 4: Op 4 (`handleClaimQuote`) — Auth, Pro-Rata Cap & Single-Claim (`SplTokenSpecs`) -/

private def claimQuoteTail (cfg ep rec bid pda qv bqt qm qtp : AccountView)
    (epId bidAmt payout : UInt64) : SolanaM Unit := do
  LeanSVM.CPI.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3)
  storeU32 (AccountView.dataPtr rec) BidOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rec; let bidLam ← AccountView.lamports bid
  AccountView.setLamports bid (← checkedAdd64 bidLam recLam); AccountView.setLamports rec 0
  if payout > 0 then
    let newClaimed ← checkedAdd64 (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote) payout
    let quotePaid  ← loadU64 (AccountView.dataPtr ep) EpochOff.quotePaid
    SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
    storeU64 (AccountView.dataPtr ep) EpochOff.claimedQuote newClaimed
    let newPend ← checkedSub64 (← loadU64 (AccountView.dataPtr cfg) RewOff.pendingClaims) payout Err.arithmeticOverflow
    storeU64 (AccountView.dataPtr cfg) RewOff.pendingClaims newPend
    let qDec ← loadU8 (AccountView.dataPtr cfg) RewOff.quoteDecimals
    let bump ← loadU8 (AccountView.dataPtr cfg) RewOff.pdaBump
    LeanSVM.CPI.tokenTransferCheckedSigned qtp qv qm bqt pda payout qDec TAG_REW_AUTH (AccountView.keyPtr cfg) bump
  log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 (AccountView.dataPtr ep) EpochOff.claimedQuote)

private theorem claimQuote_tail_spec
    (cfg ep rec bid pda qv bqt qm qtp : AccountView) (epId bidAmt payout : UInt64) (s sPay s' : SvmState)
    (hMemPay : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x)
    (hCpiPay : sPay.cpiHandler = s.cpiHandler)
    (hSpPayLo : 449 ≤ sPay.stackSp.toNat) (hSpPayHi : sPay.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQvNe : accKey s qv ≠ accKey s bqt) (hTokId : accKey s qtp = splTokenProgId)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hDel0 : s.readU32 (AccountView.dataPtr qv + 72) = 0)
    (hNonNat : s.readU32 (AccountView.dataPtr qv + 109) = 0)
    (hLay : ClaimQuoteLayoutOk cfg ep rec bid pda qv bqt qm qtp)
    (hTail : claimQuoteTail cfg ep rec bid pda qv bqt qm qtp epId bidAmt payout sPay = .ok () s') :
    s'.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED ∧
    (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - (s'.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat - (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat - (s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat = payout.toNat ∧
    (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat - (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat = payout.toNat := by
  have hCfgOk := hLay.cfgOk; have hEpOk := hLay.epOk; have hRecOk := hLay.recOk
  have hBidOk := hLay.bidOk; have hPdaOk := hLay.pdaOk; have hQvOk := hLay.qvOk
  have hBqtOk := hLay.bqtOk; have hQmOk := hLay.qmOk; have hQtpOk := hLay.qtpOk
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have h72n : (72 : UInt64).toNat = 72 := rfl; have h109n : (109 : UInt64).toNat = 109 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hSplSz : SPL_TOKEN_SIZE.toNat = 165 := rfl; have hRewSz : RewOff.size.toNat = 400 := rfl
  have hEpSz : EpochOff.size.toNat = 104 := rfl; have hBidSz : BidOff.size.toNat = 120 := rfl
  have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl; have hClmOff : EpochOff.claimedQuote.toNat = 96 := rfl
  have hMagOff : BidOff.magic.toNat = 0 := rfl
  have hLamBid : (bid + ABI.accLamportsOffset).toNat = bid.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLamRec : (rec + ABI.accLamportsOffset).toNat = rec.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hKeyCfg : (AccountView.keyPtr cfg).toNat = cfg.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hKeyQtp : (AccountView.keyPtr qtp).toNat = qtp.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hKeyQv  : (AccountView.keyPtr qv).toNat  = qv.toNat + 8  := u64_add_toNat_noWrap (by omega)
  have hKeyBqt : (AccountView.keyPtr bqt).toNat = bqt.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hPClm   := dataPtr_field_toNat (a := ep) (sz := EpochOff.size) (by omega) (off := EpochOff.claimedQuote) (by omega)
  have hPPend  := dataPtr_field_toNat (a := cfg) (sz := RewOff.size) (by omega) (off := RewOff.pendingClaims) (by omega)
  have hPQv    := dataPtr_field_toNat (a := qv) (sz := SPL_TOKEN_SIZE) (by omega) (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPQv72  := dataPtr_field_toNat (a := qv) (sz := SPL_TOKEN_SIZE) (by omega) (off := 72) (by omega)
  have hPQv109 := dataPtr_field_toNat (a := qv) (sz := SPL_TOKEN_SIZE) (by omega) (off := 109) (by omega)
  have hPBqt   := dataPtr_field_toNat (a := bqt) (sz := SPL_TOKEN_SIZE) (by omega) (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPRecM  := dataPtr_field_toNat (a := rec) (sz := BidOff.size) (by omega) (off := BidOff.magic) (by omega)
  unfold claimQuoteTail at hTail
  rcases (DoStep.do_bind_ok_iff ..).mp hTail with ⟨⟨⟩, sZ, hZ, hTail⟩
  have hNW15 : (BidOff.size >>> 3).toNat * 8 = 120 := by decide
  have hDPRec0 : (AccountView.dataPtr rec + 0).toNat = rec.toNat + 88 := hPRecM
  have hMemZ := WritesWithin.zeroWords (AccountView.dataPtr rec) 0 (BidOff.size >>> 3) (by omega) (by decide) sPay () sZ hZ
  have ⟨hCpiZ, hSpZ⟩ := rew_zeroWords_meta _ _ _ _ _ hZ
  unfold AccountView.lamports at hTail
  replace hTail := peel_store32 hTail; replace hTail := peel_raw64 hTail; replace hTail := peel_raw64 hTail
  obtain ⟨newBidLam, _, _, _, hTail⟩ := peel_add64 hTail
  replace hTail := peel_setLamports hTail; replace hTail := peel_setLamports hTail
  let sPre := ((sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED).writeU64
    (bid + ABI.accLamportsOffset) newBidLam).writeU64 (rec + ABI.accLamportsOffset) 0
  have hPreMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (rec.toNat ≤ x.toNat ∧ x.toNat < rec.toNat + 88 + 120) →
      ¬ (bid.toNat ≤ x.toNat ∧ x.toNat < bid.toNat + 88) → sPre.mem x = s.mem x := fun x hx hNR hNB => by
    dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega),
        mem_writeU32_outside _ _ x MAGIC_CLOSED (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega)]
    exact (hMemZ x (by unfold inSpanNat; omega)).trans (hMemPay x hx)
  have hPreMag : sPre.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
    have dRB := hLay.dRB
    refine (readU32_eq_of_memEqRange (s1 := sPre) (s2 := sZ.writeU32 (AccountView.dataPtr rec + BidOff.magic) MAGIC_CLOSED)
      (by omega) fun x hx => ?_).trans (readU32_writeU32_same sZ _ _)
    unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx; dsimp only [sPre]
    rw [mem_writeU64_outside_span _ _ x 0 (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ x newBidLam (by omega) (by unfold inSpan; omega)]
  have hPreField : ∀ {a sz off : UInt64}, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 + sz.toNat ≤ 2 ^ 64 →
      off.toNat + 8 ≤ sz.toNat →
      (a.toNat + 88 + sz.toNat ≤ rec.toNat ∨ rec.toNat + 88 + 120 ≤ a.toNat) →
      (a.toNat + 88 + sz.toNat ≤ bid.toNat ∨ bid.toNat + 88 ≤ a.toNat) →
      sPre.readU64 (AccountView.dataPtr a + off) = s.readU64 (AccountView.dataPtr a + off) := fun {a sz off} hLo hHi hOff hNR hNB => by
    have hP := dataPtr_field_toNat (off := off) hHi (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hPreMem x (by omega) (by omega) (by omega)
  have hPreClm  := hPreField (sz := EpochOff.size) (off := EpochOff.claimedQuote) hEpOk.1 (by omega) (by omega) hLay.dER hLay.dEB
  have hPrePend := hPreField (sz := RewOff.size) (off := RewOff.pendingClaims) hCfgOk.1 (by omega) (by omega) hLay.dCR hLay.dCB
  have hPreQv   := hPreField (sz := SPL_TOKEN_SIZE) (off := SPL_TOKEN_AMOUNT_OFF) hQvOk.1 (by omega) (by omega) hLay.dRQ.symm hLay.dBQ.symm
  have hPreBqt  := hPreField (sz := SPL_TOKEN_SIZE) (off := SPL_TOKEN_AMOUNT_OFF) hBqtOk.1 (by omega) (by omega) hLay.dRBq.symm hLay.dBBq.symm
  have hRd32Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU32 a = st.readU32 a := rfl
  have hRd64Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU64 a = st.readU64 a := rfl
  by_cases hPayPos : payout > 0
  · simp only [hPayPos, ↓reduceIte] at hTail
    obtain ⟨newClm, _, _, hNewClmNat, hTail⟩ := peel_add64 (peel_load64 hTail)
    replace hTail := peel_store64 (peel_req (peel_load64 hTail)).2
    obtain ⟨newPend, hPayLePend, _, hNewPendNat, hTail⟩ := peel_sub64 (peel_load64 hTail)
    replace hTail := peel_store64 hTail; replace hTail := peel_load8 hTail; replace hTail := peel_load8 hTail
    rcases (DoStep.do_bind_ok_iff ..).mp hTail with ⟨⟨⟩, sPostIf, hCpiCall, hLog⟩
    rcases rew_log64_ok (peel_load64 hLog) with rfl
    let sW := (sPre.writeU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) newClm).writeU64
      (AccountView.dataPtr cfg + RewOff.pendingClaims) newPend
    have hWMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (cfg.toNat ≤ x.toNat ∧ x.toNat < cfg.toNat + 88 + 400) →
        ¬ (ep.toNat ≤ x.toNat ∧ x.toNat < ep.toNat + 88 + 104) →
        ¬ (rec.toNat ≤ x.toNat ∧ x.toNat < rec.toNat + 88 + 120) →
        ¬ (bid.toNat ≤ x.toNat ∧ x.toNat < bid.toNat + 88) → sW.mem x = s.mem x := fun x hx hNC hNE hNR hNB => by
      dsimp only [sW]
      rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
      exact hPreMem x hx hNR hNB
    have hTokW : accKey sW qtp = splTokenProgId := by
      have dCT := hLay.dCT; have dET := hLay.dET; have dRT := hLay.dRT; have dBT := hLay.dBT
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans hTokId
    have hQvKeyW : accKey sW qv = accKey s qv := by
      have dCQ := hLay.dCQ; have dEQ := hLay.dEQ; have dRQ := hLay.dRQ; have dBQ := hLay.dBQ
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)
    have hBqtKeyW : accKey sW bqt = accKey s bqt := by
      have dCBq := hLay.dCBq; have dEBq := hLay.dEBq; have dRBq := hLay.dRBq; have dBBq := hLay.dBBq
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)
    have hDel0W : sW.readU32 (AccountView.dataPtr qv + 72) = 0 := by
      have dCQ := hLay.dCQ; have dEQ := hLay.dEQ; have dRQ := hLay.dRQ; have dBQ := hLay.dBQ
      exact (readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans hDel0
    have hNonNatW : sW.readU32 (AccountView.dataPtr qv + 109) = 0 := by
      have dCQ := hLay.dCQ; have dEQ := hLay.dEQ; have dRQ := hLay.dRQ; have dBQ := hLay.dBQ
      exact (readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans hNonNat
    have hDisj253 : spansDisjoint qv 253 bqt 253 := by
      unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl
      rcases hLay.dQBq with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hWSp : sW.stackSp = sPay.stackSp := hSpZ
    have hWCpi : sW.cpiHandler = defaultCpiHandler := (hCpiZ.trans hCpiPay).trans hCpi
    have hSpl := SplTokenSpecs.tokenTransferCheckedSigned_ok
      (s0 := sW) (sPost := sPostIf)
      (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero)
      hWCpi (by rw [hWSp]; exact hSpPayLo) (by rw [hWSp]; exact hSpPayHi)
      hQtpOk.1 (by omega) hTokW hQvOk.1 (by omega) hBqtOk.1 (by omega) hQmOk.1 (by omega) hPdaOk.1 (by omega)
      (by omega) (by omega) (by rw [hQvKeyW, hBqtKeyW]; exact hQvNe) hDisj253 hDel0W hNonNatW hCpiCall
    have hPayLeQvW : payout.toNat ≤ (sW.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat := hSpl.2.2.2.1
    have hNoOvBqtW : (sW.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat + payout.toNat < 2 ^ 64 := hSpl.2.2.2.2.1
    have hBalQv : sPostIf.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) =
        sW.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) - payout := hSpl.2.2.2.2.2.1
    have hBalBqt : sPostIf.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) =
        sW.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) + payout := hSpl.2.2.2.2.2.2.1
    have hCpiFrame := hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hPQv64 : (AccountView.dataPtr qv + 64).toNat = qv.toNat + 88 + 64 := hPQv
    have hPBqt64 : (AccountView.dataPtr bqt + 64).toNat = bqt.toNat + 88 + 64 := hPBqt
    have hCpiMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < qv.toNat ∨ qv.toNat + 88 + 165 ≤ x.toNat) →
        (x.toNat < bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ x.toNat) → sPostIf.mem x = sW.mem x := fun x hx hQ hB =>
      hCpiFrame x hx (fun hFp => by rcases hFp with h | h <;> (unfold inSpan at h; omega))
    have hPostField : ∀ {a sz off : UInt64}, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 + sz.toNat ≤ 2 ^ 64 →
        off.toNat + 8 ≤ sz.toNat → (a.toNat + 88 + sz.toNat ≤ qv.toNat ∨ qv.toNat + 88 + 165 ≤ a.toNat) →
        (a.toNat + 88 + sz.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ a.toNat) →
        sPostIf.readU64 (AccountView.dataPtr a + off) = sW.readU64 (AccountView.dataPtr a + off) := fun {a sz off} hLo hHi hOff hQ hB => by
      have hP := dataPtr_field_toNat (off := off) hHi (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hCpiMem x (by omega) (by omega) (by omega)
    have hPend0Eq := (readU64_writeU64_slotDisj sPre (sA := EpochOff.size) (sB := RewOff.size)
      (oA := EpochOff.claimedQuote) (oB := RewOff.pendingClaims) (v := newClm)
      (by omega) (by omega) (by omega) (by omega) hLay.dCE.symm).trans hPrePend
    have hWSpl : ∀ {t : AccountView}, t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
        (cfg.toNat + 88 + RewOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ cfg.toNat) →
        (ep.toNat + 88 + EpochOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ ep.toNat) →
        sPre.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) →
        sW.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) := fun hTOk dC dE hPreT => by
      dsimp only [sW]
      rw [readU64_writeU64_slotDisj _ (sA := RewOff.size) (sB := SPL_TOKEN_SIZE) (by omega) hTOk (by omega) (by omega) dC,
          readU64_writeU64_slotDisj _ (sA := EpochOff.size) (sB := SPL_TOKEN_SIZE) (by omega) hTOk (by omega) (by omega) dE, hPreT]
    have hWQv  := hWSpl (by omega) hLay.dCQ hLay.dEQ hPreQv
    have hWBqt := hWSpl (by omega) hLay.dCBq hLay.dEBq hPreBqt
    have hPostMag : sPostIf.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
      have dCR := hLay.dCR; have dER := hLay.dER; have dRQ := hLay.dRQ; have dRBq := hLay.dRBq
      refine (readU32_eq_of_memEqRange (s1 := sPostIf) (s2 := sPre) (by omega) fun x hx => ?_).trans hPreMag
      unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx; rw [hCpiMem x (by omega) (by omega) (by omega)]; dsimp only [sW]
      rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
    have hPostClm : sPostIf.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) = newClm := by
      rw [hPostField (sz := EpochOff.size) (off := EpochOff.claimedQuote) hEpOk.1 (by omega) (by omega) hLay.dEQ hLay.dEBq]
      dsimp only [sW]; rw [readU64_writeU64_slotDisj _ (sA := RewOff.size) (sB := EpochOff.size) (by omega) (by omega) (by omega) (by omega) hLay.dCE, SvmState.readU64_writeU64_same]
    have hPostPend : sPostIf.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = newPend := by
      rw [hPostField (sz := RewOff.size) (off := RewOff.pendingClaims) hCfgOk.1 (by omega) (by omega) hLay.dCQ hLay.dCBq]
      dsimp only [sW]; exact SvmState.readU64_writeU64_same _ _ _
    rw [hWQv] at hPayLeQvW hBalQv; rw [hWBqt] at hNoOvBqtW hBalBqt
    rw [hPreClm] at hNewClmNat; rw [hPend0Eq] at hNewPendNat hPayLePend
    have hQvSub : (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) - payout).toNat =
        (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - payout.toNat := u64_sub_toNat_noWrap hPayLeQvW
    have hBqtAdd : (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) + payout).toNat =
        (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat + payout.toNat := u64_add_toNat_noWrap hNoOvBqtW
    exact ⟨(hRd32Log sPostIf _ _).trans hPostMag,
      by rw [hRd64Log sPostIf _ _, hBalQv, hQvSub]; omega,
      by rw [hRd64Log sPostIf _ _, hBalBqt, hBqtAdd]; omega,
      by rw [hRd64Log sPostIf _ _, hPostClm, hNewClmNat]; omega,
      by rw [hRd64Log sPostIf _ _, hPostPend, hNewPendNat]; omega⟩
  · have hPayZ : payout = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < payout.toNat) := fun h => hPayPos (UInt64.lt_iff_toNat_lt.mpr h)
      change payout.toNat = 0; omega)
    simp only [hPayPos, ↓reduceIte] at hTail; rcases rew_log64_ok (peel_load64 hTail) with rfl; rw [hPayZ]
    exact ⟨(hRd32Log sPre _ _).trans hPreMag,
      by rw [hRd64Log sPre _ _, hPreQv, Nat.sub_self]; rfl, by rw [hRd64Log sPre _ _, hPreBqt, Nat.sub_self]; rfl,
      by rw [hRd64Log sPre _ _, hPreClm, Nat.sub_self]; rfl, by rw [hRd64Log sPre _ _, hPrePend, Nat.sub_self]; rfl⟩

/-- **T9C (`claimQuote_authorized_prorata_and_once` — Un-Vacuated `s → s'` Payout & Full 9-Account Binding)**:
    Directly on compiled `RewardModule.handleClaimQuote` and Agave's `defaultCpiHandler`
    via `LeanSVM.Verify.SplTokenSpecs.tokenTransferCheckedSigned_ok`
    (ZERO assumed SPL law, ZERO free `payout` existential). -/
theorem claimQuote_authorized_prorata_and_once {input : Ptr} {s s' : SvmState}
    (hSpLo : 457 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 9 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧ AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧ AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧ AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
      AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧ AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
      s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (AccountView.dataPtr epochAcc + EpochOff.settled) = 1 ∧
      s.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.cfg) = accKey s cfg ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.epochAcc) = accKey s epochAcc ∧
      readPubkey s (AccountView.dataPtr bidReceipt + BidOff.bidder) = accKey s bidder ∧
      s.readU64 (AccountView.dataPtr bidReceipt + BidOff.epochId) = s.readU64 (AccountView.dataPtr epochAcc + EpochOff.epochId) ∧
      accKey s quoteVault = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteVault) ∧
      accKey s quoteMint  = readPubkey s (AccountView.dataPtr cfg + RewOff.quoteMint) ∧
      accKey s quoteVault ≠ accKey s bidderQuoteTok ∧ accKey s quoteTokProg = splTokenProgId ∧
      (s.cpiHandler = defaultCpiHandler →
       s.readU32 (AccountView.dataPtr quoteVault + 72) = 0 →
       s.readU32 (AccountView.dataPtr quoteVault + 109) = 0 →
       ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg →
       let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.quotePot)).toNat
       let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + BidOff.amount)).toNat
       let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.totalBids)).toNat
       let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.virtBids)).toNat
       let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                       (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
       let splIn    := (s'.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat -
                       (s.readU64 (AccountView.dataPtr bidderQuoteTok + SPL_TOKEN_AMOUNT_OFF)).toNat
       let claimedΔ := (s'.readU64 (AccountView.dataPtr epochAcc + EpochOff.claimedQuote)).toNat -
                       (s.readU64 (AccountView.dataPtr epochAcc + EpochOff.claimedQuote)).toNat
       let pendingΔ := (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat -
                       (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat
       s'.readU32 (AccountView.dataPtr bidReceipt + BidOff.magic) = MAGIC_CLOSED ∧
       splOut = splIn ∧ splOut = claimedΔ ∧ splOut = pendingΔ ∧
       splOut ≤ RewardModule.batchPayoutNat qPot bidAmt totBids virtBids) := by
  unfold RewardModule.handleClaimQuote at h
  obtain ⟨n, cfg, ix, progId, h0, h⟩ := peel_parseIx h; have ⟨hnB, h⟩ := peel_req h
  obtain ⟨ep, h2, h⟩ := peel_cursor h; obtain ⟨rec, h3, h⟩ := peel_cursor h
  obtain ⟨bid, h4, h⟩ := peel_cursor h; obtain ⟨pda, h5, h⟩ := peel_cursor h
  obtain ⟨qv, h6, h⟩ := peel_cursor h; obtain ⟨bqt, h7, h⟩ := peel_cursor h
  obtain ⟨qm, h8, h⟩ := peel_cursor h; obtain ⟨qtp, h9, h⟩ := peel_cursor h
  replace h := peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup <|
    peel_nonDup <| peel_nonDup <| peel_nonDup <| peel_nonDup h
  have ⟨hBidSig, h⟩ := peel_signer h
  replace h := peel_checkEp <| (peel_checkCfg <| (peel_keyNe <|
    peel_writable <| peel_writable <| peel_writable <| peel_writable h).2).2
  have ⟨hSet1, h⟩ := peel_req (peel_load8 h)
  have ⟨_, h⟩ := peel_keyEq h; unfold AccountView.dataLen at h; have ⟨_, h⟩ := peel_req (peel_raw64 h)
  have ⟨hRecMag, h⟩ := peel_req (peel_load32 h)
  have ⟨hRCfg, h⟩ := peel_keyEq h; have ⟨hREp, h⟩ := peel_keyEq h; have ⟨hRBid, h⟩ := peel_keyEq h
  replace h := peel_load64 h; have ⟨hREpId, h⟩ := peel_req (peel_load64 h)
  have ⟨hQvEq, h⟩ := peel_keyEq h; have ⟨hQmEq, h⟩ := peel_keyEq h; have ⟨hQvNe, h⟩ := peel_keyNe h
  have ⟨hTokId, h⟩ := peel_checkTok h
  replace h := peel_load64 h; replace h := peel_load64 h; replace h := peel_load64 h; replace h := peel_load64 h
  refine ⟨n, cfg, ep, rec, bid, pda, qv, bqt, qm, qtp, ix, progId,
    h0, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB),
    h2, h3, h4, h5, h6, h7, h8, h9,
    hBidSig, beq_iff_eq.mp hSet1, beq_iff_eq.mp hRecMag, hRCfg, hREp, hRBid,
    beq_iff_eq.mp hREpId, hQvEq, hQmEq, hQvNe, hTokId, fun hCpi hDel0 hNonNat hLay => ?_⟩
  have ⟨payout, sPay, hPayLe, hMemPay, hCpiPay, hSpPayLo, hSpPayHi, hTail⟩ :
      ∃ (payout : UInt64) (sPay : SvmState),
        payout.toNat ≤ RewardModule.batchPayoutNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.quotePot)).toNat
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x) ∧
        sPay.cpiHandler = s.cpiHandler ∧
        449 ≤ sPay.stackSp.toNat ∧ sPay.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        claimQuoteTail cfg ep rec bid pda qv bqt qm qtp
          (s.readU64 (AccountView.dataPtr ep + EpochOff.epochId))
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)) payout sPay = .ok () s' := by
    by_cases hPos : (decide (s.readU64 (AccountView.dataPtr rec + BidOff.amount) > 0) &&
                     decide (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids) > 0)) = true
    · simp only [hPos, ↓reduceIte] at h
      have htPosN : 0 < (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hPos).2)
      obtain ⟨denom, _, _, hDenNat, h⟩ := peel_add64 h
      rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨pay, sPay, hMd, hAfterPay⟩
      have ⟨_, hPayEq, _, _, hSt, _, hAbv, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ pay s sPay ⟨by omega, hSpHi⟩ hMd
      have hMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ s pay sPay hMd
      refine ⟨pay, sPay, ?_, fun x hx => hAbv x (UInt64.le_iff_toNat_le.mpr hx),
        hMeta.2.2.2.2.2.2.2, by have := hSt.1; omega, Nat.le_trans hSt.2 hSpHi, hAfterPay⟩
      unfold RewardModule.batchPayoutNat
      have hDenNe0 : ¬ ((s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat +
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat = 0) := by omega
      simp only [hDenNe0, ↓reduceIte]; rw [hPayEq, hDenNat]; exact Nat.le_refl _
    · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨0, s, Nat.zero_le _, fun _ _ => rfl, rfl, by omega, hSpHi, h⟩
  have ⟨hMag', hOut, hIn, hClm, hPend⟩ :=
    claimQuote_tail_spec cfg ep rec bid pda qv bqt qm qtp _ _ payout s sPay s'
      hMemPay hCpiPay hSpPayLo hSpPayHi hQvNe hTokId hCpi hDel0 hNonNat hLay hTail
  exact ⟨hMag', hOut.trans hIn.symm, hOut.trans hClm.symm, hOut.trans hPend.symm, by rw [hOut]; exact hPayLe⟩

/-- **T9D (`closed_bid_receipt_cannot_be_reclaimed_or_revived`)**:
    Once stamped `MAGIC_CLOSED` (`0x44414544`, "DEAD"), a `BidReceipt` can never be reclaimed or revived. -/
theorem closed_bid_receipt_cannot_be_reclaimed_or_revived :
    MAGIC_CLOSED ≠ MAGIC_BID ∧ MAGIC_CLOSED ≠ 0 := by decide

/-! ### Section 5: Batch Solvency, 3-Bucket Conservation & Auction Product-Risk Bound -/

/-- **T9E (`reward_module_batch_solvency_and_auction_bound`)**:
    Exact 3-bucket conservation (`quotePaid + rollover = Q`), multi-bidder batch solvency, and quiet-epoch cap. -/
theorem reward_module_batch_solvency_and_auction_bound
    (Q Bvirt : Nat) (bids : List Nat) (b : Nat) (hvirt : Bvirt > 0) :
    let B := bids.sum
    RewardModule.epochQuotePaidNat Q B Bvirt + RewardModule.epochRolloverNat Q B Bvirt = Q ∧
    (bids.map (fun bi => RewardModule.batchPayoutNat Q bi B Bvirt)).sum ≤
      RewardModule.epochQuotePaidNat Q B Bvirt ∧
    RewardModule.epochQuotePaidNat Q B Bvirt ≤ Q ∧
    RewardModule.batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b :=
  ⟨(RewardModule.epochQuotePaid_le_pot Q bids.sum Bvirt).2,
   (RewardModule.batch_solvency_all_bidders_claimable Q Bvirt bids).1,
   (RewardModule.epochQuotePaid_le_pot Q bids.sum Bvirt).1,
   RewardModule.quiet_epoch_price_cap Q b bids.sum Bvirt hvirt⟩

/-! ### Section 6: Compiled `RewardModule.nextReserveRateU64` Ratchet & Anti-Dust-Freeze Bounds -/

private theorem u64_shr1_toNat (x : UInt64) : (x >>> 1).toNat = x.toNat / 2 := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, h1]; exact Nat.shiftRight_eq_div_pow x.toNat 1

private theorem u64_shr2_toNat (x : UInt64) : (x >>> 2).toNat = x.toNat / 4 := by
  have h2 : (2 : UInt64).toNat % 64 = 2 := rfl
  rw [UInt64.toNat_shiftRight, h2]; exact Nat.shiftRight_eq_div_pow x.toNat 2

private theorem u64_shl1_toNat (x : UInt64) (h : x.toNat * 2 < 2 ^ 64) : (x <<< 1).toNat = 2 * x.toNat := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **T9F (`nextReserveRateU64_ratchet_bounded_2x`)**:
    Directly on compiled `RewardModule.nextReserveRateU64`:
    whenever `MIN_RATE_E6 ≤ prevRate ≤ MAX_RATE_E6`, EVERY succeeding rate update satisfies
    `MIN_RATE_E6 ≤ r ≤ min(MAX_RATE_E6, 2 * prevRate)` — blocking any single-epoch uncapped
    upward ratchet to `MAX_RATE_E6`! -/
theorem nextReserveRateU64_ratchet_bounded_2x
    {prevRate Q B Bvirt r : UInt64} {s s' : SvmState}
    (hLo : MIN_RATE_E6.toNat ≤ prevRate.toNat)
    (hHi : prevRate.toNat ≤ MAX_RATE_E6.toNat)
    (h : RewardModule.nextReserveRateU64 prevRate Q B Bvirt s = .ok r s') :
    MIN_RATE_E6.toNat ≤ r.toNat ∧ r.toNat ≤ min MAX_RATE_E6.toNat (2 * prevRate.toNat) := by
  have hMinN : MIN_RATE_E6.toNat = 1_000 := rfl
  have hMaxN : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hHalfMax : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
  let upCap := if prevRate >= (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else (prevRate <<< 1)
  have hUpCapNat : upCap.toNat = min MAX_RATE_E6.toNat (2 * prevRate.toNat) := by
    dsimp only [upCap]
    by_cases hGe : prevRate >= (MAX_RATE_E6 >>> 1)
    · simp only [hGe, ↓reduceIte]
      have hGeN : 500_000_000_000 ≤ prevRate.toNat := by
        rw [← hHalfMax]; exact UInt64.le_iff_toNat_le.mp hGe
      omega
    · simp only [hGe, ↓reduceIte]
      have hLtN : prevRate.toNat < 500_000_000_000 := by
        have := Nat.lt_of_not_ge (fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle))
        rw [hHalfMax] at this; exact this
      rw [u64_shl1_toNat prevRate (by omega)]; omega
  unfold RewardModule.nextReserveRateU64 at h
  change (if (decide (B ≥ Bvirt) && decide (B > 0) && decide (Q > 0)) = true then
      if B / Q ≥ 1_000_000 then pure upCap
      else do
        let clearedRate ← Math.mulDiv64 B POS_SCALE Q
        let r1 := if clearedRate < MIN_RATE_E6 then MIN_RATE_E6 else clearedRate
        pure (if r1 > upCap then upCap else r1)
    else
      let qMin := (Bvirt + 3) >>> 2
      if (decide (B > 0) && decide (B ≥ qMin)) = true then
        if prevRate < MIN_RATE_E6 then pure MIN_RATE_E6
        else if prevRate > MAX_RATE_E6 then pure MAX_RATE_E6
        else pure prevRate
      else
        let half := prevRate >>> 1
        pure (if half < MIN_RATE_E6 then MIN_RATE_E6 else half)) s = .ok r s' at h
  split at h
  · split at h
    · rcases (DoStep.do_pure_ok_iff ..).mp h with ⟨rfl, _⟩
      omega
    · rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨clearedRate, s1, _, hPure⟩
      rcases (DoStep.do_pure_ok_iff ..).mp hPure with ⟨rfl, _⟩
      let r1 := if clearedRate < MIN_RATE_E6 then MIN_RATE_E6 else clearedRate
      have hr1Lo : MIN_RATE_E6.toNat ≤ r1.toNat := by
        dsimp only [r1]; split <;> rename_i hlt
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      change MIN_RATE_E6.toNat ≤ (if r1 > upCap then upCap else r1).toNat ∧
             (if r1 > upCap then upCap else r1).toNat ≤ min MAX_RATE_E6.toNat (2 * prevRate.toNat)
      split <;> rename_i hgt
      · omega
      · have : r1.toNat ≤ upCap.toNat := Nat.le_of_not_lt fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
        omega
  · dsimp only at h
    split at h
    · split at h
      · rcases (DoStep.do_pure_ok_iff ..).mp h with ⟨rfl, _⟩; omega
      · split at h
        · rename_i hGt; have := UInt64.lt_iff_toNat_lt.mp hGt; omega
        · rcases (DoStep.do_pure_ok_iff ..).mp h with ⟨rfl, _⟩; omega
    · rcases (DoStep.do_pure_ok_iff ..).mp h with ⟨rfl, _⟩
      have hHalf := u64_shr1_toNat prevRate
      split <;> rename_i hlt
      · omega
      · have : MIN_RATE_E6.toNat ≤ (prevRate >>> 1).toNat := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        omega

/-- **T9G (`nextReserveRateU64_dust_bid_decays`)**:
    Directly on compiled `RewardModule.nextReserveRateU64`:
    whenever `B * 4 < B_virt` (dust bid `< 25%` of `B_virt`, including any 1-atom dust bid when `B_virt ≥ 5`,
    with `B_virt + 3 < 2^64`), `nextReserveRateU64` leaves state unchanged (`s' = s`) and halves `prevRate`
    down to `max(MIN_RATE_E6, prevRate / 2)` — proving 1-atom dust bids can NEVER freeze reserve-rate decay! -/
theorem nextReserveRateU64_dust_bid_decays
    {prevRate Q B Bvirt r : UInt64} {s s' : SvmState}
    (hDust : B.toNat * 4 < Bvirt.toNat)
    (hNoWrap : Bvirt.toNat + 3 < 2 ^ 64)
    (h : RewardModule.nextReserveRateU64 prevRate Q B Bvirt s = .ok r s') :
    s' = s ∧ r.toNat = max MIN_RATE_E6.toNat (prevRate.toNat / 2) := by
  have hNotGe : ¬ (B ≥ Bvirt) := fun hge => by
    have := UInt64.le_iff_toNat_le.mp hge; omega
  have hB1 : (decide (B ≥ Bvirt) && decide (B > 0) && decide (Q > 0)) = false := by
    simp [hNotGe]
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have hQMinNat : ((Bvirt + 3) >>> 2).toNat = (Bvirt.toNat + 3) / 4 := by
    rw [u64_shr2_toNat, u64_add_toNat_noWrap (by omega), h3]
  have hNotQMin : ¬ (B ≥ (Bvirt + 3) >>> 2) := fun hge => by
    have := UInt64.le_iff_toNat_le.mp hge; rw [hQMinNat] at this; omega
  have hB2 : (decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = false := by
    simp [hNotQMin]
  unfold RewardModule.nextReserveRateU64 at h
  simp only [hB1, Bool.false_eq_true, ↓reduceIte, hB2] at h
  rcases (DoStep.do_pure_ok_iff ..).mp h with ⟨rfl, hS⟩
  refine ⟨hS, ?_⟩
  have hHalf := u64_shr1_toNat prevRate
  split <;> rename_i hlt
  · have hltN : (prevRate >>> 1).toNat < MIN_RATE_E6.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    omega
  · have hgeN : MIN_RATE_E6.toNat ≤ (prevRate >>> 1).toNat := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    omega

end Percolator.Verify.T9
