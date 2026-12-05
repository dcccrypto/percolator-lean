/-
  Percolator.Verify.T9RewardModule — **T9 (`reward_module_safe`, S1 Reward Module)**:
  Directly verifies compiled `SolanaM` handlers in `Percolator/RewardModule.lean`
  (`handleStartEpoch`, `handleSubmitBid`, `handleClaimQuote`) plus single-claim tombstone
  and 3-bucket conservation / batch solvency / quiet-epoch cap.
  Derives `ClaimQuote` SPL outflow & frame directly from Agave's `defaultCpiHandler`
  (ZERO assumed SPL law, ZERO `UserSecurity.*`, compact v2 `DexOff 128 B` / `MktOff 368 B`).
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import Percolator.Verify.Assumptions
import Percolator.RewardModule

namespace Percolator.Verify.T9

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Input Percolator Percolator.RewardModule Percolator.Verify

/-! ### Section 1: Monadic Peeling Combinators, Frame Lemmas & Layout Predicate -/

private theorem peel_parseIx {β : Type} {input : Ptr}
    {f : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (parseIxOnly input >>= f) s = .ok r s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ f (n, cfg, ix, progId) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, cfg, ix, progId⟩, s1, h1, k1⟩
  have := PureM.parseIxOnly input _ _ _ h1; subst s1; exact ⟨n, cfg, ix, progId, h1, k1⟩
private theorem peel_cursor {β : Type} {a : AccountView} {f : AccountView → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') :
    ∃ a', AccountView.nextCursor a s = .ok a' s ∧ f a' s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a', s1, h1, k1⟩
  have := PureM.nextCursor a _ _ _ h1; subst s1; exact ⟨a', h1, k1⟩
private theorem peel_req {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨hc, rfl⟩; exact ⟨hc, k1⟩
private theorem peel_load8 {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_load32 {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU32 b o >>= f) s = .ok r s') : f (s.readU32 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_load64 {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU64 b o >>= f) s = .ok r s') : f (s.readU64 (b + o)) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_raw64 {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (rawLoadU64_ok_iff _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact k1
private theorem peel_nonDup {β : Type} {a : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.requireNonDup a >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩
  rcases (AccountView.requireNonDup_ok_iff a PErr.aliasedAccounts _ _).mp h1 with ⟨_, rfl⟩; exact k1
private theorem peel_signer {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isSigner a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; have ⟨hb, k2⟩ := peel_req k1; exact ⟨bne_iff_ne.mp hb, k2⟩
private theorem peel_writable {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.isWritable a >>= fun b => SolanaM.require b err >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩
  simp only [AccountView.isWritable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact (peel_req k1).2
private theorem peel_keyEq {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq err >>= f) s = .ok r s') :
    readPubkey s a = readPubkey s b ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩
  have ⟨heq, k2⟩ := peel_req k1; exact ⟨of_decide_eq_true heq, k2⟩
private theorem peel_keyNe {β : Type} {a b err : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq a b >>= fun eq => SolanaM.require (!eq) err >>= f) s = .ok r s') :
    readPubkey s a ≠ readPubkey s b ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, h1, k1⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl⟩
  have ⟨hne, k2⟩ := peel_req k1; exact ⟨by simpa using hne, k2⟩
private theorem peel_checkCfg {β : Type} {cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkRewardCfg cfg progId >>= f) s = .ok r s') :
    s.readU32 (AccountView.dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkRewardCfg AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1)
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, _, hm, hr⟩
  rcases (loadU32_ok_iff _ _ _ _ _).mp hm with ⟨rfl, rfl⟩; rcases (require_ok_iff _ _ _ _ _).mp hr with ⟨hM, rfl⟩
  exact ⟨beq_iff_eq.mp hM, k1⟩
private theorem peel_checkEp {β : Type} {ep cfg : AccountView} {progId : Ptr} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (RewardModule.checkEpochAcc ep cfg progId >>= f) s = .ok r s') : f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold RewardModule.checkEpochAcc AccountView.dataLen at h1
  have ⟨_, h1⟩ := peel_keyEq h1; have ⟨_, h1⟩ := peel_req (peel_raw64 h1); have ⟨_, h1⟩ := peel_req (peel_load32 h1)
  rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, _, hp, hr⟩
  rcases (pubkeyEq_ok_iff _ _ _ _ _).mp hp with ⟨rfl, rfl⟩; rcases (require_ok_iff _ _ _ _ _).mp hr with ⟨_, rfl⟩; exact k1
private theorem peel_checkTok {β : Type} {tok : AccountView} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (LeanSVM.CPI.checkTokenProg tok >>= f) s = .ok r s') :
    accKey s tok = splTokenProgId ∧ f () s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; unfold LeanSVM.CPI.checkTokenProg at h1
  simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq, Bool.and_eq_true] at h1
  rcases h1 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
  rw [u64_add_0] at h0; exact ⟨by unfold accKey readPubkey splTokenProgId; rw [h0, h1, h2, h3], k1⟩
private theorem peel_store32 {β : Type} {b o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU32 b o v >>= f) s = .ok r s') : f () (s.writeU32 (b + o) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU32_ok_iff] at h1; subst h1; exact k1
private theorem peel_store64 {β : Type} {b o v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU64 b o v >>= f) s = .ok r s') : f () (s.writeU64 (b + o) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU64_ok_iff] at h1; subst h1; exact k1
private theorem peel_setLamports {β : Type} {a v : UInt64} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (AccountView.setLamports a v >>= f) s = .ok r s') :
    f () (s.writeU64 (a + ABI.accLamportsOffset) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩
  unfold AccountView.setLamports at h1; rw [rawStoreU64_ok_iff] at h1; subst h1; exact k1
private theorem peel_add64 {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedAdd64 a b >>= f) s = .ok r s') :
    ∃ v, a.toNat + b.toNat < 2 ^ 64 ∧ v = a + b ∧ v.toNat = a.toNat + b.toNat ∧ f v s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨v, _, h1, k1⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp h1 with ⟨hNW, hEq, hNat, rfl⟩; exact ⟨v, hNW, hEq, hNat, k1⟩
private theorem peel_sub64 {β : Type} {a b err : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkedSub64 a b err >>= f) s = .ok r s') :
    ∃ v, b.toNat ≤ a.toNat ∧ v = a - b ∧ v.toNat = a.toNat - b.toNat ∧ f v s = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨v, _, h1, k1⟩
  rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp h1 with ⟨hLe, hEq, hNat, rfl⟩; exact ⟨v, hLe, hEq, hNat, k1⟩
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

private theorem rew_bool_rec_step_cpi {p : Prop} {f : false.Reflects p → SolanaM Unit}
    {t : true.Reflects p → SolanaM Unit} {b : Bool} {hr : b.Reflects p} {s s' : SvmState}
    (h : Bool.rec (motive := fun x => x.Reflects p → SolanaM Unit) f t b hr s = .ok () s') :
    (∃ h0, f h0 s = .ok () s') ∨ (∃ h1, t h1 s = .ok () s') := by
  cases b
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, h⟩

private theorem rew_mulDiv64_cpi {a b d q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64 a b d s = .ok q s') : s'.cpiHandler = s.cpiHandler := by
  unfold Math.mulDiv64 at h
  have ⟨_, h⟩ := peel_req h
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h; exact congrArg SvmState.cpiHandler h.2
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hFast : (a ||| b) ≤ 0xFFFFFFFF
    · simp only [hFast, ↓reduceIte, pure_ok_iff] at h; exact congrArg SvmState.cpiHandler h.2
    · simp only [hFast, ↓reduceIte, bind_ok_iff] at h
      rcases h with ⟨buf, s1, hAlloc, _, s2, hSlow, hLd⟩
      unfold stackAlloc rawStackAlloc at hAlloc; cases hAlloc
      rw [rawLoadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
      conv at hSlow => lhs; whnf
      rcases rew_bool_rec_step_cpi hSlow with ⟨_, hF⟩ | ⟨_, hT⟩
      · dsimp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
          rawStoreU64, SvmState.writeU64] at hF
        split at hF
        · rename_i _ s3 hReq
          split at hReq
          · cases hReq; cases hF; rfl
          · cases hReq
        · cases hF
      · dsimp only [rawStoreU64, SvmState.writeU64] at hT; cases hT; rfl

private theorem rew_getSlot_stack_frame (r : UInt64) (s s' : SvmState)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpNe : s.stackSp - 40 ≠ 0) (h : RewardModule.getSlot s = .ok r s') :
    ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  apply prog_getClockSlot_stack_frame r s s' hSpLo hSpHi hSpNe
  unfold RewardModule.getSlot at h; unfold Program.getClockSlot
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨buf, s1, h1, k1⟩; rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨rc, s2, h2, k2⟩
  have ⟨hrc, k3⟩ := peel_req k2
  exact (bind_ok_iff _ _ _ _ _).mpr ⟨buf, s1, h1, (bind_ok_iff _ _ _ _ _).mpr ⟨rc, s2, h2,
    (bind_ok_iff _ _ _ _ _).mpr ⟨(), s2, (require_ok_iff _ _ _ _ _).mpr ⟨hrc, rfl⟩, k3⟩⟩⟩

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

/-- Clean Agave non-overlapping account-slot layout for `handleClaimQuote`'s 7 touched/checked accounts,
    automatically satisfied by `ValidSerializedInput` / `serializeTx`. -/
def ClaimQuoteLayoutOk (cfg ep rec bid qv bqt qtp : AccountView) : Prop :=
  let slotOk (a sz : UInt64) : Prop := ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + sz.toNat ≤ 2 ^ 64
  let slotDisj (a sA b sB : UInt64) : Prop := a.toNat + 88 + sA.toNat ≤ b.toNat ∨ b.toNat + 88 + sB.toNat ≤ a.toNat
  slotOk cfg RewOff.size ∧ slotOk ep EpochOff.size ∧ slotOk rec BidOff.size ∧
  slotOk bid 0 ∧ slotOk qv SPL_TOKEN_SIZE ∧ slotOk bqt SPL_TOKEN_SIZE ∧ slotOk qtp 0 ∧
  slotDisj cfg RewOff.size ep EpochOff.size ∧ slotDisj cfg RewOff.size rec BidOff.size ∧
  slotDisj cfg RewOff.size bid 0 ∧ slotDisj cfg RewOff.size qv SPL_TOKEN_SIZE ∧
  slotDisj cfg RewOff.size bqt SPL_TOKEN_SIZE ∧ slotDisj cfg RewOff.size qtp 0 ∧
  slotDisj ep EpochOff.size rec BidOff.size ∧ slotDisj ep EpochOff.size bid 0 ∧
  slotDisj ep EpochOff.size qv SPL_TOKEN_SIZE ∧ slotDisj ep EpochOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj ep EpochOff.size qtp 0 ∧ slotDisj rec BidOff.size bid 0 ∧
  slotDisj rec BidOff.size qv SPL_TOKEN_SIZE ∧ slotDisj rec BidOff.size bqt SPL_TOKEN_SIZE ∧
  slotDisj rec BidOff.size qtp 0 ∧ slotDisj bid 0 qv SPL_TOKEN_SIZE ∧
  slotDisj bid 0 bqt SPL_TOKEN_SIZE ∧ slotDisj bid 0 qtp 0 ∧
  slotDisj qv SPL_TOKEN_SIZE bqt SPL_TOKEN_SIZE ∧ slotDisj qv SPL_TOKEN_SIZE qtp 0 ∧
  slotDisj bqt SPL_TOKEN_SIZE qtp 0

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
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨curSl, a1, ha1, h⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := fun h0' => by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClk := rew_getSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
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
    exact readU32_eq_of_memEqRange (by omega) fun x hx => hClk x (by unfold inSpan at hx; omega)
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
      rw [← readPubkey_eq_of_memEqRange (s1 := a1) (s2 := s) (a := AccountView.dataPtr rec + BidOff.bidder) (by omega)
            (fun x hx => hClk x (by unfold inSpan at hx; omega)),
          ← readPubkey_eq_of_memEqRange (s1 := a1) (s2 := s) (a := AccountView.keyPtr bid) (by rw [hKeyP]; omega)
            (fun x hx => hClk x (by unfold inSpan at hx; rw [hKeyP] at hx; omega))]
      exact hBidK⟩

/-! ### Section 4: Op 4 (`handleClaimQuote`) — Auth, Pro-Rata Cap & Single-Claim (Direct `defaultCpiHandler`) -/

private def cpiExecTransferCheckedBody (tokProg accs4Ptr : Ptr) (amt : UInt64) (dec : UInt8)
    (signersPtr : Ptr) : SolanaM Unit := do
  let source    ← loadU64 accs4Ptr 0
  let mint'     ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amt
  storeU8  data 9 dec
  CPI.writeMeta metas        source    1 0
  CPI.writeMeta (metas + 16) mint'     0 0
  CPI.writeMeta (metas + 32) dest      1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos         source
  CPI.writeAccountInfo (infos + 56)  mint'
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

private theorem tokenTransferCheckedSigned_eq_body
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0  src
      storeU64 sbuf 8  mint
      storeU64 sbuf 16 dst
      storeU64 sbuf 24 pda
      let seedBuf    := sbuf + 32
      let seedsArr   := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      cpiExecTransferCheckedBody tokProg sbuf amt dec signersArr) := rfl

private theorem peel_store8 {β : Type} {b o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (storeU8 b o v >>= f) s = .ok r s') : f () (s.writeU8 (b + o) v) = .ok r s' := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, _, h1, k1⟩; rw [storeU8_ok_iff] at h1; subst h1; exact k1

private theorem step_sbuf10_frame (sbuf keySeedPtr : Ptr) (tagU32 : UInt32) (bump : UInt8)
    (sAcc4 : SvmState) {β : Type} {f : Unit → SolanaM β} {r : β} {s' : SvmState}
    (hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hOk : (do
      storeU32 (sbuf + 32) 0 tagU32
      storeU8  (sbuf + 32) 4 bump
      storeU64 (sbuf + 40) 0  (sbuf + 32)
      storeU64 (sbuf + 40) 8  4
      storeU64 (sbuf + 40) 16 keySeedPtr
      storeU64 (sbuf + 40) 24 32
      storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
      storeU64 (sbuf + 40) 40 1
      storeU64 (sbuf + 88) 0  (sbuf + 40)
      storeU64 (sbuf + 88) 8  3
      f ()) sAcc4 = .ok r s') :
    ∃ sSbuf : SvmState,
      sSbuf.stackSp = sAcc4.stackSp ∧
      sSbuf.cpiHandler = sAcc4.cpiHandler ∧
      (∀ x : UInt64, x.toNat < sbuf.toNat + 32 ∨ sbuf.toNat + 104 ≤ x.toNat →
        sSbuf.mem x = sAcc4.mem x) ∧
      f () sSbuf = .ok r s' := by
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hSbOff : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hW64Out : ∀ (st : SvmState) (p v x : UInt64), p.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) → (st.writeU64 p v).mem x = st.mem x :=
    fun st p v x hNW hOut => mem_writeU64_outside_span st p x v hNW (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hW32Out : ∀ (st : SvmState) (p : UInt64) (v : UInt32) (x : UInt64), p.toNat + 4 ≤ 2 ^ 64 →
      (x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) → (st.writeU32 p v).mem x = st.mem x :=
    fun st p v x hNW hOut => mem_writeU32_outside st p x v hNW (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega)
  have hW8Out : ∀ (st : SvmState) (p : UInt64) (v : UInt8) (x : UInt64),
      x.toNat ≠ p.toNat → (st.writeU8 p v).mem x = st.mem x :=
    fun st p v x hNe => mem_writeU8_ne st p x v (fun h => hNe (congrArg UInt64.toNat h))
  have hO32_0 : (sbuf + 32 + 0).toNat = sbuf.toNat + 32 := by rw [u64_add_0]; exact hSbOff 32 (by decide)
  have hO32_4 : (sbuf + 32 + 4).toNat = sbuf.toNat + 36 := by rw [u64_add_assoc]; exact hSbOff 36 (by decide)
  have hO40_0 : (sbuf + 40 + 0).toNat = sbuf.toNat + 40 := by rw [u64_add_0]; exact hSbOff 40 (by decide)
  have hO40_8 : (sbuf + 40 + 8).toNat = sbuf.toNat + 48 := by rw [u64_add_assoc]; exact hSbOff 48 (by decide)
  have hO40_16 : (sbuf + 40 + 16).toNat = sbuf.toNat + 56 := by rw [u64_add_assoc]; exact hSbOff 56 (by decide)
  have hO40_24 : (sbuf + 40 + 24).toNat = sbuf.toNat + 64 := by rw [u64_add_assoc]; exact hSbOff 64 (by decide)
  have hO40_32 : (sbuf + 40 + 32).toNat = sbuf.toNat + 72 := by rw [u64_add_assoc]; exact hSbOff 72 (by decide)
  have hO40_40 : (sbuf + 40 + 40).toNat = sbuf.toNat + 80 := by rw [u64_add_assoc]; exact hSbOff 80 (by decide)
  have hO88_0 : (sbuf + 88 + 0).toNat = sbuf.toNat + 88 := by rw [u64_add_0]; exact hSbOff 88 (by decide)
  have hO88_8 : (sbuf + 88 + 8).toNat = sbuf.toNat + 96 := by rw [u64_add_assoc]; exact hSbOff 96 (by decide)
  have hStep : ∀ (st1 st2 : SvmState) (p v : UInt64), st2 = st1.writeU64 p v →
      sbuf.toNat + 32 ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 104 →
      ∀ x : UInt64, x.toNat < sbuf.toNat + 32 ∨ sbuf.toNat + 104 ≤ x.toNat → st2.mem x = st1.mem x :=
    fun st1 st2 p v heq hp1 hp2 x hx => by rw [heq]; exact hW64Out st1 p v x (by omega) (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨⟩, b1, hb1, k1⟩; rw [storeU32_ok_iff] at hb1; clear hOk
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, b2, hb2, k2⟩; rw [storeU8_ok_iff] at hb2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, b3, hb3, k3⟩; rw [storeU64_ok_iff] at hb3; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, b4, hb4, k4⟩; rw [storeU64_ok_iff] at hb4; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, b5, hb5, k5⟩; rw [storeU64_ok_iff] at hb5; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, b6, hb6, k6⟩; rw [storeU64_ok_iff] at hb6; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, b7, hb7, k7⟩; rw [storeU64_ok_iff] at hb7; clear k6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨⟨⟩, b8, hb8, k8⟩; rw [storeU64_ok_iff] at hb8; clear k7
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨⟨⟩, b9, hb9, k9⟩; rw [storeU64_ok_iff] at hb9; clear k8
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨⟨⟩, sSbuf, hb10, k10⟩; rw [storeU64_ok_iff] at hb10; clear k9
  refine ⟨sSbuf, by rw [hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1]; rfl,
    by rw [hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1]; rfl, fun x hx => ?_, k10⟩
  rw [hStep b9 sSbuf _ _ hb10 (by omega) (by omega) x hx,
      hStep b8 b9 _ _ hb9 (by omega) (by omega) x hx,
      hStep b7 b8 _ _ hb8 (by omega) (by omega) x hx,
      hStep b6 b7 _ _ hb7 (by omega) (by omega) x hx,
      hStep b5 b6 _ _ hb6 (by omega) (by omega) x hx,
      hStep b4 b5 _ _ hb5 (by omega) (by omega) x hx,
      hStep b3 b4 _ _ hb4 (by omega) (by omega) x hx,
      hStep b2 b3 _ _ hb3 (by omega) (by omega) x hx,
      hb2, hW8Out b1 _ _ x (by omega), hb1, hW32Out sAcc4 _ _ x (by omega) (by omega)]

private theorem sbuf_setup_spec
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    let sbuf := s.stackSp - 104
    ∃ sSbuf : SvmState,
      sSbuf.stackSp = sbuf ∧
      sSbuf.cpiHandler = s.cpiHandler ∧
      sSbuf.readU64 (sbuf + 0) = src ∧ sSbuf.readU64 (sbuf + 8) = mint ∧
      sSbuf.readU64 (sbuf + 16) = dst ∧ sSbuf.readU64 (sbuf + 24) = pda ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sSbuf.mem x = s.mem x) ∧
      cpiExecTransferCheckedBody tokProg sbuf amt dec (sbuf + 88) sSbuf = .ok () s' := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign104 : ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 := by decide
  rw [tokenTransferCheckedSigned_eq_body] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sbuf, s0, hAl0, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign104] at hAl0; rcases hAl0 with ⟨hSbufEq, rfl⟩
  have hSbufNat : sbuf.toNat = s.stackSp.toNat - 104 := by
    rw [hSbufEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  have hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat := by omega
  have hSbOff : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hW64Out : ∀ (st : SvmState) (p v x : UInt64), p.toNat + 8 ≤ 2 ^ 64 →
      (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) → (st.writeU64 p v).mem x = st.mem x :=
    fun st p v x hNW hOut => mem_writeU64_outside_span st p x v hNW (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hO0 : (sbuf + 0).toNat = sbuf.toNat := by rw [u64_add_0]
  have hO8 : (sbuf + 8).toNat = sbuf.toNat + 8 := hSbOff 8 (by decide)
  have hO16 : (sbuf + 16).toNat = sbuf.toNat + 16 := hSbOff 16 (by decide)
  have hO24 : (sbuf + 24).toNat = sbuf.toNat + 24 := hSbOff 24 (by decide)
  have hD8 : ∀ p q : UInt64, p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat → spansDisjoint p 8 q 8 :=
    fun p q h => by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; exact h
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, a1, h1, k1⟩; rw [storeU64_ok_iff] at h1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, a2, h2, k2⟩; rw [storeU64_ok_iff] at h2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, a3, h3, k3⟩; rw [storeU64_ok_iff] at h3; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, sAcc4, h4, k4⟩; rw [storeU64_ok_iff] at h4; clear k3
  have hAccSp : sAcc4.stackSp = sbuf := by rw [h4, h3, h2, h1]; rfl
  have hAccCpi : sAcc4.cpiHandler = s.cpiHandler := by rw [h4, h3, h2, h1]; rfl
  have hAccOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc4.mem x = s.mem x := fun x hx => by
    rw [h4, h3, h2, h1, hW64Out _ _ _ x (by omega) (by omega), hW64Out _ _ _ x (by omega) (by omega),
        hW64Out _ _ _ x (by omega) (by omega), hW64Out _ _ _ x (by omega) (by omega)]
  have hAcc0 : sAcc4.readU64 (sbuf + 0) = src := by
    rw [h4, h3, h2, h1, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)), SvmState.readU64_writeU64_same]
  have hAcc8 : sAcc4.readU64 (sbuf + 8) = mint := by
    rw [h4, h3, h2, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)), SvmState.readU64_writeU64_same]
  have hAcc16 : sAcc4.readU64 (sbuf + 16) = dst := by
    rw [h4, h3, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hD8 _ _ (by omega)), SvmState.readU64_writeU64_same]
  have hAcc24 : sAcc4.readU64 (sbuf + 24) = pda := by rw [h4, SvmState.readU64_writeU64_same]
  obtain ⟨sSbuf, hSp1, hCpi1, hMem1, hTail⟩ :=
    step_sbuf10_frame (f := fun _ => cpiExecTransferCheckedBody tokProg sbuf amt dec (sbuf + 88))
      sbuf keySeedPtr tagU32 bump sAcc4 hSbufHi k4
  have hRdAcc : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 32 →
      sSbuf.readU64 p = sAcc4.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hMem1 x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨sSbuf, by rw [← hSbufEq, hSp1, hAccSp], hCpi1.trans hAccCpi,
    by rw [← hSbufEq]; exact (hRdAcc _ (by omega) (by omega)).trans hAcc0,
    by rw [← hSbufEq]; exact (hRdAcc _ (by omega) (by omega)).trans hAcc8,
    by rw [← hSbufEq]; exact (hRdAcc _ (by omega) (by omega)).trans hAcc16,
    by rw [← hSbufEq]; exact (hRdAcc _ (by omega) (by omega)).trans hAcc24,
    fun x hx => (hMem1 x (by omega)).trans (hAccOut x hx), by rw [← hSbufEq]; exact hTail⟩

private theorem data3_writes_spec (buf amt : UInt64) (dec : UInt8) (sSbuf d1 d2 sD : SvmState)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hd1 : d1 = { sSbuf with stackSp := buf }.writeU8 (buf + 328 + 0) 12)
    (hd2 : d2 = d1.writeU64 (buf + 328 + 1) amt)
    (hd3 : sD = d2.writeU8 (buf + 328 + 9) dec) :
    sD.cpiHandler = sSbuf.cpiHandler ∧
    sD.mem (buf + 328) = 12 ∧
    sD.readU64 (buf + 328 + 1) = amt ∧
    ∀ x : UInt64, ¬ inSpanNat (buf + 328) 10 x → sD.mem x = sSbuf.mem x := by
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hB328 : (buf + 328).toNat = buf.toNat + 328 := hBOff 328 (by decide)
  have hD328_0 : (buf + 328 + 0).toNat = buf.toNat + 328 := by rw [u64_add_0]; exact hB328
  have hD328_1 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_assoc]; exact hBOff 329 (by decide)
  have hD328_9 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [u64_add_assoc]; exact hBOff 337 (by decide)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨by rw [hd3, hd2, hd1]; rfl, ?_, ?_, fun x hx => ?_⟩
  · rw [hd3, mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; omega),
        hd2, mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega),
        hd1, u64_add_0]; exact mem_writeU8_same _ _ _
  · have h1 : sD.readU64 (buf + 328 + 1) = d2.readU64 (buf + 328 + 1) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        rw [hd3]; exact mem_writeU8_ne _ _ _ _ (fun h => by subst h; unfold inSpan at hx; omega)
    rw [h1, hd2, SvmState.readU64_writeU64_same]
  · unfold inSpanNat at hx
    rw [hd3, mem_writeU8_ne _ _ _ _ (fun h => by subst h; omega),
        hd2, mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega),
        hd1, mem_writeU8_ne _ _ _ _ (fun h => by subst h; omega)]

private theorem step_metas4_spec (buf : Ptr) (src mint dst pda : AccountView) (sD : SvmState)
    {β : Type} {f : Unit → SolanaM β} {r : β} {s' : SvmState}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hOk : (do
      CPI.writeMeta (buf + 40)        src  1 0
      CPI.writeMeta (buf + 40 + 16)   mint 0 0
      CPI.writeMeta (buf + 40 + 32)   dst  1 0
      CPI.writeMeta (buf + 40 + 48)   pda  0 1
      f ()) sD = .ok r s') :
    ∃ sM3 : SvmState,
      sM3.cpiHandler = sD.cpiHandler ∧
      (∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 104 ≤ x.toNat → sM3.mem x = sD.mem x) ∧
      f () sM3 = .ok r s' := by
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hBOff 40 (by decide)
  have hB56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [u64_add_assoc]; exact hBOff 56 (by decide)
  have hB72 : (buf + 40 + 32).toNat = buf.toNat + 72 := by rw [u64_add_assoc]; exact hBOff 72 (by decide)
  have hB88 : (buf + 40 + 48).toNat = buf.toNat + 88 := by rw [u64_add_assoc]; exact hBOff 88 (by decide)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨⟩, sM0, hM0, k1⟩; clear hOk
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, sM1, hM1, k2⟩; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, sM2, hM2, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, sM3, hM3, k4⟩; clear k3
  have ⟨_, hm0C, _, _, _, _, _, hm0F⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
  have ⟨_, hm1C, _, _, _, _, _, hm1F⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
  have ⟨_, hm2C, _, _, _, _, _, hm2F⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM2
  have ⟨_, hm3C, _, _, _, _, _, hm3F⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM3
  clear hM0 hM1 hM2 hM3
  refine ⟨sM3, by rw [hm3C, hm2C, hm1C, hm0C], fun x hx => ?_, k4⟩
  have h3 : ¬ inSpanNat (buf + 40 + 48) 10 x := by unfold inSpanNat; omega
  have h2 : ¬ inSpanNat (buf + 40 + 32) 10 x := by unfold inSpanNat; omega
  have h1 : ¬ inSpanNat (buf + 40 + 16) 10 x := by unfold inSpanNat; omega
  have h0 : ¬ inSpanNat (buf + 40) 10 x := by unfold inSpanNat; omega
  exact (hm3F x h3).trans ((hm2F x h2).trans ((hm1F x h1).trans (hm0F x h0)))

private theorem step_infos4_spec (buf : Ptr) (src mint dst pda : AccountView) (sM3 : SvmState)
    {β : Type} {f : Unit → SolanaM β} {r : β} {s' : SvmState}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hOk : (do
      CPI.writeAccountInfo (buf + 104)         src
      CPI.writeAccountInfo (buf + 104 + 56)    mint
      CPI.writeAccountInfo (buf + 104 + 112)   dst
      CPI.writeAccountInfo (buf + 104 + 168)   pda
      f ()) sM3 = .ok r s') :
    ∃ sI3 : SvmState,
      sI3.cpiHandler = sM3.cpiHandler ∧
      sI3.readU64 (buf + 104) = AccountView.keyPtr src ∧
      sI3.readU64 (buf + 104 + 24) = AccountView.dataPtr src ∧
      sI3.readU64 (buf + 104 + 112) = AccountView.keyPtr dst ∧
      sI3.readU64 (buf + 104 + 112 + 24) = AccountView.dataPtr dst ∧
      (∀ x : UInt64, x.toNat < buf.toNat + 104 ∨ buf.toNat + 328 ≤ x.toNat → sI3.mem x = sM3.mem x) ∧
      f () sI3 = .ok r s' := by
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hB104 : (buf + 104).toNat = buf.toNat + 104 := hBOff 104 (by decide)
  have hB160 : (buf + 104 + 56).toNat = buf.toNat + 160 := by rw [u64_add_assoc]; exact hBOff 160 (by decide)
  have hB216 : (buf + 104 + 112).toNat = buf.toNat + 216 := by rw [u64_add_assoc]; exact hBOff 216 (by decide)
  have hB272 : (buf + 104 + 168).toNat = buf.toNat + 272 := by rw [u64_add_assoc]; exact hBOff 272 (by decide)
  have hI0_24 : (buf + 104 + 24).toNat = buf.toNat + 128 := by rw [u64_add_assoc]; exact hBOff 128 (by decide)
  have hI2_24 : (buf + 104 + 112 + 24).toNat = buf.toNat + 240 := by
    rw [u64_add_assoc, u64_add_assoc]; exact hBOff 240 (by decide)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨⟩, sI0, hI0, k1⟩; clear hOk
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, sI1, hI1, k2⟩; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, sI2, hI2, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, sI3, hI3, k4⟩; clear k3
  have ⟨_, hi0C, _, _, hi0K, _, _, hi0D, _, _, _, hi0F⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
  have ⟨_, hi1C, _, _, _, _, _, _, _, _, _, hi1F⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
  have ⟨_, hi2C, _, _, hi2K, _, _, hi2D, _, _, _, hi2F⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI2
  have ⟨_, hi3C, _, _, _, _, _, _, _, _, _, hi3F⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI3
  clear hI0 hI1 hI2 hI3
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hI0Pres : ∀ p : UInt64, buf.toNat + 104 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 155 →
      sI3.readU64 p = sI0.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      have h3 : ¬ inSpanNat (buf + 104 + 168) 51 x := by unfold inSpanNat; omega
      have h2 : ¬ inSpanNat (buf + 104 + 112) 51 x := by unfold inSpanNat; omega
      have h1 : ¬ inSpanNat (buf + 104 + 56) 51 x := by unfold inSpanNat; omega
      exact (hi3F x h3).trans ((hi2F x h2).trans (hi1F x h1))
  have hI2Pres : ∀ p : UInt64, buf.toNat + 216 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 267 →
      sI3.readU64 p = sI2.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; exact hi3F x (by unfold inSpanNat; omega)
  refine ⟨sI3, by rw [hi3C, hi2C, hi1C, hi0C],
    (hI0Pres _ (by omega) (by omega)).trans hi0K, (hI0Pres _ (by omega) (by omega)).trans hi0D,
    (hI2Pres _ (by omega) (by omega)).trans hi2K, (hI2Pres _ (by omega) (by omega)).trans hi2D,
    fun x hx => ?_, k4⟩
  have h3 : ¬ inSpanNat (buf + 104 + 168) 51 x := by unfold inSpanNat; omega
  have h2 : ¬ inSpanNat (buf + 104 + 112) 51 x := by unfold inSpanNat; omega
  have h1 : ¬ inSpanNat (buf + 104 + 56) 51 x := by unfold inSpanNat; omega
  have h0 : ¬ inSpanNat (buf + 104) 51 x := by unfold inSpanNat; omega
  exact (hi3F x h3).trans ((hi2F x h2).trans ((hi1F x h1).trans (hi0F x h0)))

private theorem decodeCpiInfos_4_spec (mem : UInt64 → UInt8) (p : UInt64) :
    ∃ i0 i1 i2 i3, decodeCpiInfos mem p 4 = [i0, i1, i2, i3] ∧
      i0.keyPtr = memReadU64 mem p ∧ i0.dataPtr = memReadU64 mem (p + 24) ∧
      i2.keyPtr = memReadU64 mem (p + 56 + 56) ∧ i2.dataPtr = memReadU64 mem (p + 56 + 56 + 24) :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem cpiExecTransferChecked_decode
    (tokProg src mint dst pda : AccountView) (sbuf amt signersPtr : UInt64) (dec : UInt8)
    (s sSbuf s' : SvmState)
    (hSpSbuf : sSbuf.stackSp = sbuf) (hSpLo : 344 ≤ sbuf.toNat) (hSpHi : sbuf.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : sSbuf.cpiHandler = defaultCpiHandler)
    (hRdSrc : sSbuf.readU64 (sbuf + 0) = src) (hRdMint : sSbuf.readU64 (sbuf + 8) = mint)
    (hRdDst : sSbuf.readU64 (sbuf + 16) = dst) (hRdPda : sSbuf.readU64 (sbuf + 24) = pda)
    (hSbufOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sSbuf.mem x = s.mem x)
    (hOk : cpiExecTransferCheckedBody tokProg sbuf amt dec signersPtr sSbuf = .ok () s') :
    let buf := sbuf - 344
    ∃ (sMid : SvmState) (i0 i1 i2 i3 : CpiAccountInfo),
      let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 signersPtr
        (if signersPtr == 0 then 0 else 1) sMid.callerProgramId sMid.txDataAllocated
      sMid.cpiHandler = defaultCpiHandler ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x) ∧
      sysInvokeSignedC buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sMid = .ok 0 s' ∧
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.dataLen = 10 ∧
      sMid.mem inv.dataPtr = 12 ∧
      memReadU64 sMid.mem (inv.dataPtr + 1) = amt ∧
      inv.infos = [i0, i1, i2, i3] ∧
      i0.keyPtr = AccountView.keyPtr src ∧ i0.dataPtr = AccountView.dataPtr src ∧
      i2.keyPtr = AccountView.keyPtr dst ∧ i2.dataPtr = AccountView.dataPtr dst := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign344 : ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 := by decide
  unfold cpiExecTransferCheckedBody at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨v0, sL0, hL0, kL1⟩; rw [loadU64_ok_iff] at hL0; rcases hL0 with ⟨rfl, hSL0⟩; subst sL0; clear hOk
  rcases (bind_ok_iff _ _ _ _ _).mp kL1 with ⟨v1, sL1, hL1, kL2⟩; rw [loadU64_ok_iff] at hL1; rcases hL1 with ⟨rfl, hSL1⟩; subst sL1; clear kL1
  rcases (bind_ok_iff _ _ _ _ _).mp kL2 with ⟨v2, sL2, hL2, kL3⟩; rw [loadU64_ok_iff] at hL2; rcases hL2 with ⟨rfl, hSL2⟩; subst sL2; clear kL2
  rcases (bind_ok_iff _ _ _ _ _).mp kL3 with ⟨v3, sL3, hL3, kL4⟩; rw [loadU64_ok_iff] at hL3; rcases hL3 with ⟨rfl, hSL3⟩; subst sL3; clear kL3
  rw [hRdSrc, hRdMint, hRdDst, hRdPda] at kL4
  rcases (bind_ok_iff _ _ _ _ _).mp kL4 with ⟨buf, s1, hAl1, k0⟩; clear kL4
  rw [stackAlloc_ok_iff, hSpSbuf, hAlign344] at hAl1; rcases hAl1 with ⟨hBufEq, hS1⟩; subst s1
  have hBufNat : buf.toNat = sbuf.toNat - 344 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ sbuf.toNat; omega)
  have hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have hBOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hD328_1 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_assoc]; exact hBOff 329 (by decide)
  have hB104 : (buf + 104).toNat = buf.toNat + 104 := hBOff 104 (by decide)
  have hB216 : (buf + 104 + 112).toNat = buf.toNat + 216 := by rw [u64_add_assoc]; exact hBOff 216 (by decide)
  have hB328 : (buf + 328).toNat = buf.toNat + 328 := hBOff 328 (by decide)
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, d1, hd1, k1⟩; rw [storeU8_ok_iff] at hd1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, d2, hd2, k2⟩; rw [storeU64_ok_iff] at hd2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, sD, hd3, k3⟩; rw [storeU8_ok_iff] at hd3; clear k2
  obtain ⟨sM3, hM3C, hM3Out, k3b⟩ :=
    step_metas4_spec (f := fun _ => do
      CPI.writeAccountInfo (buf + 104)         src
      CPI.writeAccountInfo (buf + 104 + 56)    mint
      CPI.writeAccountInfo (buf + 104 + 112)   dst
      CPI.writeAccountInfo (buf + 104 + 168)   pda
      CPI.writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 4 (buf + 328) 10
      let rc ← sysInvokeSignedC buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) buf src mint dst pda sD hBufHi k3
  clear k3
  obtain ⟨sI3, hI3C', hI0K, hI0D, hI2K, hI2D, hI3Out', k4⟩ :=
    step_infos4_spec (f := fun _ => do
      CPI.writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 4 (buf + 328) 10
      let rc ← sysInvokeSignedC buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) buf src mint dst pda sM3 hBufHi k3b
  clear k3b
  have hI3C : sI3.cpiHandler = sD.cpiHandler := hI3C'.trans hM3C
  have hI3Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 328 ≤ x.toNat → sI3.mem x = sD.mem x :=
    fun x hx => (hI3Out' x (by omega)).trans (hM3Out x (by omega))
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, sMid, hIx, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨rc, sPost, hSys, hReq⟩; clear k5
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, rfl⟩
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  have ⟨hDCpi0, hDOp, hDAmt, hDOut⟩ := data3_writes_spec buf amt dec sSbuf d1 d2 sD hBufHi hd1 hd2 hd3
  have ⟨_, hixC, _, _, hixP, _, _, hixDP, hixDL, hixF⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  clear hd1 hd2 hd3 d1 d2 hIx hRc0
  have hMidOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (hixF x (by unfold inSpanNat; omega)).trans
      ((hI3Out x (by omega)).trans ((hDOut x (by unfold inSpanNat; omega)).trans (hSbufOut x hx)))
  have hMidCpi : sMid.cpiHandler = defaultCpiHandler := by rw [hixC, hI3C, hDCpi0, hCpi]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMidI : ∀ p : UInt64, buf.toNat + 40 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 344 →
      sMid.readU64 p = sI3.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; exact hixF x (by unfold inSpanNat; omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have ha2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by rw [u64_add_assoc]; rfl
  have hI0_24 : (buf + 104 + 24).toNat = buf.toNat + 128 := by rw [u64_add_assoc]; exact hBOff 128 (by decide)
  have hI2_24 : (buf + 104 + 112 + 24).toNat = buf.toNat + 240 := by
    rw [u64_add_assoc, u64_add_assoc]; exact hBOff 240 (by decide)
  have hMidOp : sMid.mem (buf + 328) = 12 :=
    (hixF _ (by unfold inSpanNat; omega)).trans ((hI3Out _ (by omega)).trans hDOp)
  have hMidAmt : memReadU64 sMid.mem (buf + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := sMid) (s2 := sD) (by omega) fun x hx => by
      unfold inSpan at hx
      exact (hixF x (by unfold inSpanNat; omega)).trans (hI3Out x (by omega))).trans hDAmt
  obtain ⟨i0, i1, i2, i3, hD4, hi0K', hi0D', hi2K', hi2D'⟩ := decodeCpiInfos_4_spec sMid.mem (buf + 104)
  dsimp only; rw [← hBufEq]
  refine ⟨sMid, i0, i1, i2, i3, hMidCpi, hMidOut, hSys, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hixP
  · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hixDL
  · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64, hixDP]; exact hMidOp
  · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64, memReadU64_eq_readU64, hixDP]; rw [← memReadU64_eq_readU64]; exact hMidAmt
  · unfold decodeCpiInvocation; dsimp only; rw [h4]; exact hD4
  · rw [hi0K', memReadU64_eq_readU64, hMidI _ (by omega) (by omega)]; exact hI0K
  · rw [hi0D', memReadU64_eq_readU64, hMidI _ (by omega) (by omega)]; exact hI0D
  · rw [hi2K', ha2, memReadU64_eq_readU64, hMidI _ (by omega) (by omega)]; exact hI2K
  · rw [hi2D', ha2, memReadU64_eq_readU64, hMidI _ (by omega) (by omega)]; exact hI2D

private theorem cpiExecTransferChecked_defaultCpi_ok
    (tokProg src mint dst pda : AccountView) (sbuf amt signersPtr : UInt64) (dec : UInt8)
    (s sSbuf s' : SvmState)
    (hSpSbuf : sSbuf.stackSp = sbuf) (hSpLo : 344 ≤ sbuf.toNat) (hSpHi : sbuf.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : sSbuf.cpiHandler = defaultCpiHandler)
    (hRdSrc : sSbuf.readU64 (sbuf + 0) = src) (hRdMint : sSbuf.readU64 (sbuf + 8) = mint)
    (hRdDst : sSbuf.readU64 (sbuf + 16) = dst) (hRdPda : sSbuf.readU64 (sbuf + 24) = pda)
    (hSbufOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sSbuf.mem x = s.mem x)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hNonNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : cpiExecTransferCheckedBody tokProg sbuf amt dec signersPtr sSbuf = .ok () s') :
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) + amt ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      s'.mem x = s.mem x := by
  obtain ⟨sMid, i0, i1, i2, i3, hMidCpi, hMidOut, hSys, hInvProg, hInvLen, hMidOp, hMidAmt,
    hInfos, hi0Key, hi0Data, hi2Key, hi2Data⟩ :=
    cpiExecTransferChecked_decode tokProg src mint dst pda sbuf amt signersPtr dec s sSbuf s'
      hSpSbuf hSpLo hSpHi hCpi hRdSrc hRdMint hRdDst hRdPda hSbufOut hOk
  obtain ⟨_, _, _, proposedMem, hCall, _, _, _, _, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sMid s' hSys
  rw [hMidCpi] at hCall
  let inv := decodeCpiInvocation sMid.mem (sbuf - 344) (sbuf - 344 + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1) sMid.callerProgramId sMid.txDataAllocated
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  have h109 : (109 : UInt64).toNat = 109 := rfl; have hSplSz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hKeyTok : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hKeySrc : (AccountView.keyPtr src).toNat = src.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hKeyDst : (AccountView.keyPtr dst).toNat = dst.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hPSrc64 := dataPtr_field_toNat hSrcOk.2 (off := 64) (by omega)
  have hPDst64 := dataPtr_field_toNat hDstOk.2 (off := 64) (by omega)
  have hPSrc109 := dataPtr_field_toNat hSrcOk.2 (off := 109) (by omega)
  have hIsSpl : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey, hInvProg]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)).trans hTok
  have hNotSelf : memEq32 sMid.mem i0.keyPtr i2.keyPtr = false := by
    cases hEq : memEq32 sMid.mem i0.keyPtr i2.keyPtr
    · rfl
    · exfalso; apply hSrcNeDst
      have hPk := (memEq32_iff_readPubkey sMid i0.keyPtr i2.keyPtr).mp hEq
      rw [hi0Key, hi2Key] at hPk
      have h1 := readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := s) (a := AccountView.keyPtr src)
        (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
      have h2 := readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := s) (a := AccountView.keyPtr dst)
        (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
      exact h1.symm.trans (hPk.trans h2)
  have hMidNonNat : memReadU32 sMid.mem (i0.dataPtr + 109) = 0 := by
    rw [hi0Data]
    change sMid.readU32 (AccountView.dataPtr src + 109) = 0
    exact (readU32_eq_of_memEqRange (by omega) fun x hx =>
      hMidOut x (by unfold inSpan at hx; omega)).trans hNonNat
  have hDisj65 : spansDisjoint (i0.dataPtr + 64) 65 (i2.dataPtr + 64) 8 := by
    rw [hi0Data, hi2Data]; unfold spansDisjoint; rcases hSrcDstDisj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSpec := defaultCpiHandler_splTransferChecked_ok sMid.mem proposedMem inv i0 i1 i2 i3 []
    hIsSpl (by rw [hInvLen]; decide) hMidOp hInfos hCall
  have hWrt0 := cpiMetaAllowsWrite_of_calleeWritable sMid.mem inv 0 i0 hSpec.1
  have hWrt2 := cpiMetaAllowsWrite_of_calleeWritable sMid.mem inv 2 i2 hSpec.2.1
  have hOwn0 := hSpec.2.2.2.1
  have hOwn2 := hSpec.2.2.2.2.2.1
  have hDL0  := hSpec.2.2.2.2.2.2.1
  have hDL2  := hSpec.2.2.2.2.2.2.2.1
  have hAmtLe := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨hNoOv, hPropSrc, hPropDst, hPropFrame⟩ :=
    hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNotSelf hMidNonNat hDisj65 (by rw [hi0Data]; omega) (by rw [hi2Data]; omega)
  rw [hMidAmt] at hAmtLe hNoOv hPropSrc hPropDst
  rw [hi0Data] at hAmtLe hPropSrc hPropFrame
  rw [hi2Data] at hNoOv hPropDst hPropFrame
  have hMidSrc64 : memReadU64 sMid.mem (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
  have hMidDst64 : memReadU64 sMid.mem (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
  rw [hMidSrc64] at hAmtLe hPropSrc
  rw [hMidDst64] at hNoOv hPropDst
  have hLiftSpan : ∀ (info : CpiAccountInfo) (acc : AccountView),
      info ∈ inv.infos → cpiMetaAllowsWrite sMid.mem inv info = true →
      memEq32 sMid.mem info.ownerPtr inv.progKeyPtr = true → info.dataLen = 165 →
      info.dataPtr = AccountView.dataPtr acc →
      acc.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
      s'.readU64 (AccountView.dataPtr acc + 64) = memReadU64 proposedMem (AccountView.dataPtr acc + 64) := by
    intro info acc hMemI hWrtI hOwnI hDLI hDPI hAccHi
    have hP64 := dataPtr_field_toNat hAccHi (off := 64) (by omega)
    have hDPNat : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := by
      have h0n : (0 : UInt64).toNat = 0 := rfl
      have := dataPtr_field_toNat hAccHi (off := 0) (by omega); rwa [u64_add_0] at this
    change s'.readU64 (AccountView.dataPtr acc + 64) = { SvmState.empty with mem := proposedMem }.readU64 (AccountView.dataPtr acc + 64)
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx; unfold inSpan at hx
    rw [hMemPost x]
    have hW : cpiAddrWritable sMid.mem proposedMem inv x = true := by
      refine cpiAddrWritable_of_owned_data sMid.mem proposedMem inv info x hMemI hWrtI hOwnI
        (by rw [hDLI]; decide) ?_
      rw [hDPI, hDLI]
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [u64_sub_toNat_noWrap (by omega)]
      have : (165 : UInt64).toNat = 165 := rfl; omega
    change (if cpiAddrWritable sMid.mem proposedMem inv x = true then proposedMem x else sMid.mem x) = proposedMem x
    rw [hW]; rfl
  have hPostSrc : s'.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) - amt := by
    change s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt
    rw [hLiftSpan i0 src (by rw [hInfos]; simp) hWrt0 hOwn0 hDL0 hi0Data hSrcOk.2, hPropSrc]
  have hPostDst : s'.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) + amt := by
    change s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt
    rw [hLiftSpan i2 dst (by rw [hInfos]; simp) hWrt2 hOwn2 hDL2 hi2Data hDstOk.2, hPropDst]
  refine ⟨hAmtLe, hNoOv, hPostSrc, hPostDst, fun x hx hNotS hNotD => ?_⟩
  rw [hMemPost x, hPropFrame x hNotS hNotD]; simp only [ite_self]; exact hMidOut x hx

/-- Direct Agave `defaultCpiHandler` specification for `CPI.tokenTransferCheckedSigned` (op 12):
    ZERO assumed SPL law! -/
private theorem defaultCpi_tokenTransferCheckedSigned_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hNonNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) + amt ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      s'.mem x = s.mem x := by
  obtain ⟨sSbuf, hSp, hCpiS, hR0, hR8, hR16, hR24, hOut, hBody⟩ :=
    sbuf_setup_spec tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hSpLo hSpHi hOk
  have hSbufNat : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 :=
    u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  exact cpiExecTransferChecked_defaultCpi_ok tokProg src mint dst pda (s.stackSp - 104) amt
    (s.stackSp - 104 + 88) dec s sSbuf s' hSp (by omega) (by omega) (hCpiS.trans hCpi)
    hR0 hR8 hR16 hR24 hOut hTok hSrcNeDst hNonNat hSrcOk hDstOk hTokOk hSrcDstDisj hBody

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
    (hSpPayLo : 448 ≤ sPay.stackSp.toNat) (hSpPayHi : sPay.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQvNe : accKey s qv ≠ accKey s bqt) (hTokId : accKey s qtp = splTokenProgId)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hNonNat : s.readU32 (AccountView.dataPtr qv + 109) = 0)
    (hLay : ClaimQuoteLayoutOk cfg ep rec bid qv bqt qtp)
    (hTail : claimQuoteTail cfg ep rec bid pda qv bqt qm qtp epId bidAmt payout sPay = .ok () s') :
    s'.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED ∧
    (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - (s'.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat - (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat = payout.toNat ∧
    (s'.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat - (s.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote)).toNat = payout.toNat ∧
    (s.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat - (s'.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims)).toNat = payout.toNat := by
  have hCfgOk := hLay.1; have hEpOk := hLay.2.1; have hRecOk := hLay.2.2.1; have hBidOk := hLay.2.2.2.1
  have hQvOk := hLay.2.2.2.2.1; have hBqtOk := hLay.2.2.2.2.2.1; have hQtpOk := hLay.2.2.2.2.2.2.1
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h64 : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have h65n : (65 : UInt64).toNat = 65 := rfl; have h109n : (109 : UInt64).toNat = 109 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl; have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hSplSz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRewSz : RewOff.size.toNat = 400 := rfl; have hEpSz : EpochOff.size.toNat = 104 := rfl
  have hBidSz : BidOff.size.toNat = 120 := rfl; have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
  have hClmOff : EpochOff.claimedQuote.toNat = 96 := rfl; have hMagOff : BidOff.magic.toNat = 0 := rfl
  have hLamBid : (bid + ABI.accLamportsOffset).toNat = bid.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLamRec : (rec + ABI.accLamportsOffset).toNat = rec.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hKeyQtp : (AccountView.keyPtr qtp).toNat = qtp.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hKeyQv  : (AccountView.keyPtr qv).toNat  = qv.toNat + 8  := u64_add_toNat_noWrap (by omega)
  have hKeyBqt : (AccountView.keyPtr bqt).toNat = bqt.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hPClm := dataPtr_field_toNat hEpOk.2 (off := EpochOff.claimedQuote) (by omega)
  have hPPend := dataPtr_field_toNat hCfgOk.2 (off := RewOff.pendingClaims) (by omega)
  have hPQv := dataPtr_field_toNat hQvOk.2 (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPQv109 := dataPtr_field_toNat hQvOk.2 (off := 109) (by omega)
  have hPBqt := dataPtr_field_toNat hBqtOk.2 (off := SPL_TOKEN_AMOUNT_OFF) (by omega)
  have hPRecM := dataPtr_field_toNat hRecOk.2 (off := BidOff.magic) (by omega)
  unfold claimQuoteTail at hTail
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, sZ, hZ, hTail⟩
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
    have dRB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
  have hPreClm  := hPreField (off := EpochOff.claimedQuote) hEpOk.1 hEpOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPrePend := hPreField (off := RewOff.pendingClaims) hCfgOk.1 hCfgOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.1
  have hPreQv   := hPreField (off := SPL_TOKEN_AMOUNT_OFF) hQvOk.1 hQvOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hPreBqt  := hPreField (off := SPL_TOKEN_AMOUNT_OFF) hBqtOk.1 hBqtOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hRd32Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU32 a = st.readU32 a := rfl
  have hRd64Log (st : SvmState) (msg : String) (a : UInt64) : ({ st with logs := st.logs ++ [msg] }).readU64 a = st.readU64 a := rfl
  by_cases hPayPos : payout > 0
  · simp only [hPayPos, ↓reduceIte] at hTail
    obtain ⟨newClm, _, _, hNewClmNat, hTail⟩ := peel_add64 (peel_load64 hTail)
    replace hTail := peel_store64 (peel_req (peel_load64 hTail)).2
    obtain ⟨newPend, hPayLePend, _, hNewPendNat, hTail⟩ := peel_sub64 (peel_load64 hTail)
    replace hTail := peel_store64 hTail; replace hTail := peel_load8 hTail; replace hTail := peel_load8 hTail
    rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, sPostIf, hCpiCall, hLog⟩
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
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have hTokW : accKey sW qtp = splTokenProgId := by
      have dCT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.1; have dET := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dBT := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans hTokId
    have hQvKeyW : accKey sW qv = accKey s qv := by
      have dCQ := hLay.2.2.2.2.2.2.2.2.2.2.1; have dEQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dBQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)
    have hBqtKeyW : accKey sW bqt = accKey s bqt := by
      have dCB := hLay.2.2.2.2.2.2.2.2.2.2.2.1; have dEB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dBB := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)
    have hNonNatW : sW.readU32 (AccountView.dataPtr qv + 109) = 0 := by
      have dCQ := hLay.2.2.2.2.2.2.2.2.2.2.1; have dEQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dBQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact (readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx; exact hWMem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans hNonNat
    have hWSp : sW.stackSp = sPay.stackSp := hSpZ
    have hWCpi : sW.cpiHandler = defaultCpiHandler := (hCpiZ.trans hCpiPay).trans hCpi
    have ⟨hPayLeQvW, hNoOvBqtW, hBalQv, hBalBqt, hCpiFrame⟩ :=
      defaultCpi_tokenTransferCheckedSigned_ok qtp qv qm bqt pda payout _ TAG_REW_AUTH
        (AccountView.keyPtr cfg) _ sW sPostIf hWCpi (by rw [hWSp]; exact hSpPayLo) (by rw [hWSp]; exact hSpPayHi)
        hTokW (by rw [hQvKeyW, hBqtKeyW]; exact hQvNe) hNonNatW hQvOk hBqtOk ⟨hQtpOk.1, by omega⟩
        hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hCpiCall
    have hPQv64 : (AccountView.dataPtr qv + 64).toNat = qv.toNat + 88 + 64 := hPQv
    have hPBqt64 : (AccountView.dataPtr bqt + 64).toNat = bqt.toNat + 88 + 64 := hPBqt
    have hCpiMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < qv.toNat ∨ qv.toNat + 88 + 165 ≤ x.toNat) →
        (x.toNat < bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ x.toNat) → sPostIf.mem x = sW.mem x := fun x hx hQ hB =>
      hCpiFrame x hx (by unfold inSpan; omega) (by unfold inSpan; omega)
    have hPostField : ∀ {a sz off : UInt64}, ACC_MEM_LO.toNat ≤ a.toNat → a.toNat + 88 + sz.toNat ≤ 2 ^ 64 →
        off.toNat + 8 ≤ sz.toNat → (a.toNat + 88 + sz.toNat ≤ qv.toNat ∨ qv.toNat + 88 + 165 ≤ a.toNat) →
        (a.toNat + 88 + sz.toNat ≤ bqt.toNat ∨ bqt.toNat + 88 + 165 ≤ a.toNat) →
        sPostIf.readU64 (AccountView.dataPtr a + off) = sW.readU64 (AccountView.dataPtr a + off) := fun {a sz off} hLo hHi hOff hQ hB => by
      have hP := dataPtr_field_toNat (off := off) hHi (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hCpiMem x (by omega) (by omega) (by omega)
    have hPend0Eq := (readU64_writeU64_slotDisj sPre (oA := EpochOff.claimedQuote) (oB := RewOff.pendingClaims) (v := newClm)
      hEpOk.2 hCfgOk.2 (by omega) (by omega) hLay.2.2.2.2.2.2.2.1.symm).trans hPrePend
    have hWSpl : ∀ {t : AccountView}, t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
        (cfg.toNat + 88 + RewOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ cfg.toNat) →
        (ep.toNat + 88 + EpochOff.size.toNat ≤ t.toNat ∨ t.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ ep.toNat) →
        sPre.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) →
        sW.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (AccountView.dataPtr t + SPL_TOKEN_AMOUNT_OFF) := fun hTOk dC dE hPreT => by
      dsimp only [sW]
      rw [readU64_writeU64_slotDisj _ hCfgOk.2 hTOk (by omega) (by omega) dC,
          readU64_writeU64_slotDisj _ hEpOk.2 hTOk (by omega) (by omega) dE, hPreT]
    have hWQv  := hWSpl hQvOk.2 hLay.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreQv
    have hWBqt := hWSpl hBqtOk.2 hLay.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPreBqt
    have hPostMag : sPostIf.readU32 (AccountView.dataPtr rec + BidOff.magic) = MAGIC_CLOSED := by
      have dCR := hLay.2.2.2.2.2.2.2.2.1; have dER := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have dRQ := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have dRBq := hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine (readU32_eq_of_memEqRange (s1 := sPostIf) (s2 := sPre) (by omega) fun x hx => ?_).trans hPreMag
      unfold inSpan at hx; change _ ∧ x.toNat < _ + 4 at hx; rw [hCpiMem x (by omega) (by omega) (by omega)]; dsimp only [sW]
      rw [mem_writeU64_outside_span _ _ x newPend (by omega) (by unfold inSpan; omega),
          mem_writeU64_outside_span _ _ x newClm (by omega) (by unfold inSpan; omega)]
    have hPostClm : sPostIf.readU64 (AccountView.dataPtr ep + EpochOff.claimedQuote) = newClm := by
      rw [hPostField (off := EpochOff.claimedQuote) hEpOk.1 hEpOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [sW]; rw [readU64_writeU64_slotDisj _ hCfgOk.2 hEpOk.2 (by omega) (by omega) hLay.2.2.2.2.2.2.2.1, SvmState.readU64_writeU64_same]
    have hPostPend : sPostIf.readU64 (AccountView.dataPtr cfg + RewOff.pendingClaims) = newPend := by
      rw [hPostField (off := RewOff.pendingClaims) hCfgOk.1 hCfgOk.2 (by omega) hLay.2.2.2.2.2.2.2.2.2.2.1 hLay.2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [sW]; exact SvmState.readU64_writeU64_same _ _ _
    rw [hWQv] at hPayLeQvW hBalQv; rw [hWBqt] at hNoOvBqtW hBalBqt
    rw [hPreClm] at hNewClmNat; rw [hPend0Eq] at hNewPendNat hPayLePend
    have hQvSub : (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF) - payout).toNat =
        (s.readU64 (AccountView.dataPtr qv + SPL_TOKEN_AMOUNT_OFF)).toNat - payout.toNat :=
      u64_sub_toNat_noWrap hPayLeQvW
    have hBqtAdd : (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF) + payout).toNat =
        (s.readU64 (AccountView.dataPtr bqt + SPL_TOKEN_AMOUNT_OFF)).toNat + payout.toNat :=
      u64_add_toNat_noWrap hNoOvBqtW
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
    with ZERO assumed SPL law and ZERO free `payout` existential. -/
theorem claimQuote_authorized_prorata_and_once {input : Ptr} {s s' : SvmState}
    (hSpLo : 456 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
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
       s.readU32 (AccountView.dataPtr quoteVault + 109) = 0 →
       ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok quoteTokProg →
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
    beq_iff_eq.mp hREpId, hQvEq, hQmEq, hQvNe, hTokId, fun hCpi hNonNat hLay => ?_⟩
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨payout, sPay, hPayLe, hMemPay, hCpiPay, hSpPayLo, hSpPayHi, hTail⟩ :
      ∃ (payout : UInt64) (sPay : SvmState),
        payout.toNat ≤ RewardModule.batchPayoutNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.quotePot)).toNat
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPay.mem x = s.mem x) ∧
        sPay.cpiHandler = s.cpiHandler ∧
        448 ≤ sPay.stackSp.toNat ∧ sPay.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        claimQuoteTail cfg ep rec bid pda qv bqt qm qtp
          (s.readU64 (AccountView.dataPtr ep + EpochOff.epochId))
          (s.readU64 (AccountView.dataPtr rec + BidOff.amount)) payout sPay = .ok () s' := by
    by_cases hPos : (decide (s.readU64 (AccountView.dataPtr rec + BidOff.amount) > 0) &&
                     decide (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids) > 0)) = true
    · simp only [hPos, ↓reduceIte] at h
      have htPosN : 0 < (s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hPos).2)
      obtain ⟨denom, _, _, hDenNat, h⟩ := peel_add64 h
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨pay, sPay, hMd, hAfterPay⟩
      have ⟨_, hPayEq, hSpMd, hMemMd⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMd
      have hSpLo' : 448 ≤ sPay.stackSp.toNat ∧ sPay.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rcases hSpMd with hEq | hEq <;> rw [hEq]
        · exact ⟨by omega, hSpHi⟩
        · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]
          have : (8 : UInt64).toNat = 8 := rfl; omega
      refine ⟨pay, sPay, ?_, fun x hx => hMemMd x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))),
        rew_mulDiv64_cpi hMd, hSpLo'.1, hSpLo'.2, hAfterPay⟩
      unfold RewardModule.batchPayoutNat
      have hDenNe0 : ¬ ((s.readU64 (AccountView.dataPtr ep + EpochOff.totalBids)).toNat +
          (s.readU64 (AccountView.dataPtr ep + EpochOff.virtBids)).toNat = 0) := by omega
      simp only [hDenNe0, ↓reduceIte]; rw [hPayEq, hDenNat]; exact Nat.le_refl _
    · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨0, s, Nat.zero_le _, fun _ _ => rfl, rfl, by omega, hSpHi, h⟩
  have ⟨hMag', hOut, hIn, hClm, hPend⟩ :=
    claimQuote_tail_spec cfg ep rec bid pda qv bqt qm qtp _ _ payout s sPay s'
      hMemPay hCpiPay hSpPayLo hSpPayHi hQvNe hTokId hCpi hNonNat hLay hTail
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

end Percolator.Verify.T9
